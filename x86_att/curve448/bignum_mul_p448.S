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

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mul_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mul_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mul_p448)
        .text
        .balign 64

#define z %rdi
#define x %rsi

// Copied in

#define y %rcx

// A zero register

#define zero %rbp
#define zeroe %ebp

// mulpadd(high,low,m) adds %rdx * m to a register-pair (high,low)
// maintaining consistent double-carrying with adcx and adox,
// using %rax and %rbx as temporaries.

#define mulpadd(high,low,m)             \
        mulxq   m, %rax, %rbx ;            \
        adcxq   %rax, low ;               \
        adoxq   %rbx, high

// mulpade(high,low,m) adds %rdx * m to a register-pair (high,low)
// maintaining consistent double-carrying with adcx and adox,
// using %rax as a temporary, assuming high created from scratch
// and that zero has value zero.

#define mulpade(high,low,m)             \
        mulxq   m, %rax, high ;           \
        adcxq   %rax, low ;               \
        adoxq   zero, high

S2N_BN_SYMBOL(bignum_mul_p448):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        movq    %r8, %rdx
#endif

// Save more registers to play with and make temporary space on stack,
// which holds the low half of the product and the output pointer z

        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(64)
        movq    z, 56(%rsp)

// Copy y into a safe register to start with

        movq    %rdx, y

// A 7x7 schoolbook product by rows with MULX, the low half going to the
// stack in %rsp[0..6] and the high half staying in the rotating register
// window %r8,...,%r15. The first row is a plain add-with-carry chain.

        xorl    zeroe, zeroe
        movq    (y), %rdx
        mulxq   (x), %r8, %r9
        movq    %r8, (%rsp)
        mulxq   8(x), %rbx, %r10
        addq    %rbx, %r9
        mulxq   16(x), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   24(x), %rbx, %r12
        adcq    %rbx, %r11
        mulxq   32(x), %rbx, %r13
        adcq    %rbx, %r12
        mulxq   40(x), %rbx, %r14
        adcq    %rbx, %r13
        mulxq   48(x), %rbx, %r15
        adcq    %rbx, %r14
        adcq    zero, %r15

// Row 1

        xorl    zeroe, zeroe
        movq    8(y), %rdx
        mulpadd(%r10,%r9,(x))
        movq    %r9, 8(%rsp)
        mulpadd(%r11,%r10,8(x))
        mulpadd(%r12,%r11,16(x))
        mulpadd(%r13,%r12,24(x))
        mulpadd(%r14,%r13,32(x))
        mulpadd(%r15,%r14,40(x))
        mulpade(%r8,%r15,48(x))
        adcq    zero, %r8

// Row 2

        xorl    zeroe, zeroe
        movq    16(y), %rdx
        mulpadd(%r11,%r10,(x))
        movq    %r10, 16(%rsp)
        mulpadd(%r12,%r11,8(x))
        mulpadd(%r13,%r12,16(x))
        mulpadd(%r14,%r13,24(x))
        mulpadd(%r15,%r14,32(x))
        mulpadd(%r8,%r15,40(x))
        mulpade(%r9,%r8,48(x))
        adcq    zero, %r9

// Row 3

        xorl    zeroe, zeroe
        movq    24(y), %rdx
        mulpadd(%r12,%r11,(x))
        movq    %r11, 24(%rsp)
        mulpadd(%r13,%r12,8(x))
        mulpadd(%r14,%r13,16(x))
        mulpadd(%r15,%r14,24(x))
        mulpadd(%r8,%r15,32(x))
        mulpadd(%r9,%r8,40(x))
        mulpade(%r10,%r9,48(x))
        adcq    zero, %r10

// Row 4

        xorl    zeroe, zeroe
        movq    32(y), %rdx
        mulpadd(%r13,%r12,(x))
        movq    %r12, 32(%rsp)
        mulpadd(%r14,%r13,8(x))
        mulpadd(%r15,%r14,16(x))
        mulpadd(%r8,%r15,24(x))
        mulpadd(%r9,%r8,32(x))
        mulpadd(%r10,%r9,40(x))
        mulpade(%r11,%r10,48(x))
        adcq    zero, %r11

// Row 5

        xorl    zeroe, zeroe
        movq    40(y), %rdx
        mulpadd(%r14,%r13,(x))
        movq    %r13, 40(%rsp)
        mulpadd(%r15,%r14,8(x))
        mulpadd(%r8,%r15,16(x))
        mulpadd(%r9,%r8,24(x))
        mulpadd(%r10,%r9,32(x))
        mulpadd(%r11,%r10,40(x))
        mulpade(%r12,%r11,48(x))
        adcq    zero, %r12

// Row 6

        xorl    zeroe, zeroe
        movq    48(y), %rdx
        mulpadd(%r15,%r14,(x))
        movq    %r14, 48(%rsp)
        mulpadd(%r8,%r15,8(x))
        mulpadd(%r9,%r8,16(x))
        mulpadd(%r10,%r9,24(x))
        mulpadd(%r11,%r10,32(x))
        mulpadd(%r12,%r11,40(x))
        mulpade(%r13,%r12,48(x))
        adcq    zero, %r13

// Now the product is 2^448 * H + L with the low half L in %rsp[0..6] and
// the high half H = [%r13;%r12;%r11;%r10;%r9;%r8;%r15]. Write theta = 2^224, so
// that 2^448 == theta + 1 (mod p_448), and H = C + theta * D where C and
// D are both < 2^224. Then since theta^2 == theta + 1 (mod p_448),
//
//   2^448 * H == H + theta * C + theta^2 * D
//             == H + theta * D + (D + theta * C)  (mod p_448)
//
// where rot(H) = D + theta * C is H rotated right by 224 bits. So we
// form S = L + (H + theta * D) + rot(H), which is < 4 * 2^448.
//
// First get rot(H) in [%rdi;%rsi;%rdx;%rcx;%rbx;%rax;%r14] using SHRD.

        movq    %r10, %r14
        shrdq   $32, %r11, %r14
        movq    %r11, %rax
        shrdq   $32, %r12, %rax
        movq    %r12, %rbx
        shrdq   $32, %r13, %rbx
        movq    %r13, %rcx
        shrdq   $32, %r15, %rcx
        movq    %r15, %rdx
        shrdq   $32, %r8, %rdx
        movq    %r8, %rsi
        shrdq   $32, %r9, %rsi
        movq    %r9, %rdi
        shrdq   $32, %r10, %rdi

// H + theta * D = H + (H with its low 224 bits cleared), in the
// 8 words [%rbp;%r13;%r12;%r11;%r10;%r9;%r8;%r15]

        movq    $0xffffffff00000000, %rbp
        andq    %r10, %rbp
        addq    %rbp, %r10
        movl    $0, %ebp
        adcq    %r11, %r11
        adcq    %r12, %r12
        adcq    %r13, %r13
        adcq    %rbp, %rbp

// Add L

        addq    (%rsp), %r15
        adcq    8(%rsp), %r8
        adcq    16(%rsp), %r9
        adcq    24(%rsp), %r10
        adcq    32(%rsp), %r11
        adcq    40(%rsp), %r12
        adcq    48(%rsp), %r13
        adcq    $0, %rbp

// Add rot(H)

        addq    %r14, %r15
        adcq    %rax, %r8
        adcq    %rbx, %r9
        adcq    %rcx, %r10
        adcq    %rdx, %r11
        adcq    %rsi, %r12
        adcq    %rdi, %r13
        adcq    $0, %rbp

// Now S = 2^448 * c + [%r13;%r12;%r11;%r10;%r9;%r8;%r15] with c = %rbp <= 3.
// Add (c + 1) * (theta + 1) to the low 448 bits. If this carries out,
// the result is the new low 448 bits, otherwise we subtract (theta + 1)
// again. In both cases the result is S mod p_448.

        leaq    1(%rbp), %r14
        movq    %r14, %rax
        shlq    $32, %rax
        addq    %r14, %r15
        adcq    $0, %r8
        adcq    $0, %r9
        adcq    %rax, %r10
        adcq    $0, %r11
        adcq    $0, %r12
        adcq    $0, %r13

        sbbq    %r14, %r14
        addq    $1, %r14
        movq    %r14, %rax
        shlq    $32, %rax
        subq    %r14, %r15
        sbbq    $0, %r8
        sbbq    $0, %r9
        sbbq    %rax, %r10
        sbbq    $0, %r11
        sbbq    $0, %r12
        sbbq    $0, %r13

// Write back the result

        movq    56(%rsp), z
        movq    %r15, (z)
        movq    %r8, 8(z)
        movq    %r9, 16(z)
        movq    %r10, 24(z)
        movq    %r11, 32(z)
        movq    %r12, 40(z)
        movq    %r13, 48(z)

// Restore registers and return

        CFI_INC_RSP(64)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)

#if WINDOWS_ABI
        CFI_POP(%rsi)
        CFI_POP(%rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_mul_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
