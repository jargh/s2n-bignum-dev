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

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_sqr_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_sqr_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_sqr_p448)
        .text
        .balign 64

#define z %rdi
#define x %rsi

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

S2N_BN_SYMBOL(bignum_sqr_p448):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
#endif

// Save more registers to play with and make temporary space on stack,
// which holds the low half of the square and the output pointer z

        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(64)
        movq    z, 56(%rsp)

// The cross products x[i] * x[j] with i < j in three chains of seven
// products each, switching the multiplier mid-chain to keep them aligned,
// in the rotating register window %r8,...,%r15, with the finished low
// positions going to the stack in %rsp[1..6]. The first chain is
// x[0] * x[1..6] + x[3] * x[4], a single ADCX carry chain.

        xorl    zeroe, zeroe
        movq    (x), %rdx
        mulxq   8(x), %r9, %rax
        mulxq   16(x), %r10, %rbx
        adcxq   %rax, %r10
        mulxq   24(x), %r11, %rax
        adcxq   %rbx, %r11
        mulxq   32(x), %r12, %rbx
        adcxq   %rax, %r12
        mulxq   40(x), %r13, %rax
        adcxq   %rbx, %r13
        mulxq   48(x), %r14, %rbx
        adcxq   %rax, %r14
        movq    24(x), %rdx
        mulxq   32(x), %r15, %r8
        adcxq   %rbx, %r15
        adcxq   zero, %r8
        movq    %r9, 8(%rsp)
        movq    %r10, 16(%rsp)

// Second chain: x[1] * x[2..6] + x[5] * x[3..4]

        xorl    zeroe, zeroe
        movq    8(x), %rdx
        mulpadd(%r12,%r11,16(x))
        movq    %r11, 24(%rsp)
        mulpadd(%r13,%r12,24(x))
        movq    %r12, 32(%rsp)
        mulpadd(%r14,%r13,32(x))
        mulpadd(%r15,%r14,40(x))
        mulpadd(%r8,%r15,48(x))
        movq    40(x), %rdx
        mulpade(%r9,%r8,24(x))
        mulpade(%r10,%r9,32(x))
        adcxq   zero, %r10

// Third chain: x[2] * x[3..6] + x[6] * x[3..5]

        xorl    zeroe, zeroe
        movq    16(x), %rdx
        mulpadd(%r14,%r13,24(x))
        movq    %r13, 40(%rsp)
        mulpadd(%r15,%r14,32(x))
        movq    %r14, 48(%rsp)
        mulpadd(%r8,%r15,40(x))
        mulpadd(%r9,%r8,48(x))
        movq    48(x), %rdx
        mulpadd(%r10,%r9,24(x))
        mulpade(%r11,%r10,32(x))
        mulpade(%r12,%r11,40(x))
        adcxq   zero, %r12

// Double the cross products (ADCX chain) and add the squares (ADOX chain)

        xorl    zeroe, zeroe
        movq    (x), %rdx
        mulxq   %rdx, %rax, %rcx
        movq    %rax, (%rsp)
        movq    8(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rcx, %rax
        movq    %rax, 8(%rsp)

        movq    8(x), %rdx
        mulxq   %rdx, %rdx, %rcx
        movq    16(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rdx, %rax
        movq    %rax, 16(%rsp)
        movq    24(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rcx, %rax
        movq    %rax, 24(%rsp)

        movq    16(x), %rdx
        mulxq   %rdx, %rdx, %rcx
        movq    32(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rdx, %rax
        movq    %rax, 32(%rsp)
        movq    40(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rcx, %rax
        movq    %rax, 40(%rsp)

        movq    24(x), %rdx
        mulxq   %rdx, %rdx, %rcx
        movq    48(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rdx, %rax
        movq    %rax, 48(%rsp)
        adcxq   %r15, %r15
        adoxq   %rcx, %r15

        movq    32(x), %rdx
        mulxq   %rdx, %rdx, %rcx
        adcxq   %r8, %r8
        adoxq   %rdx, %r8
        adcxq   %r9, %r9
        adoxq   %rcx, %r9

        movq    40(x), %rdx
        mulxq   %rdx, %rdx, %rcx
        adcxq   %r10, %r10
        adoxq   %rdx, %r10
        adcxq   %r11, %r11
        adoxq   %rcx, %r11

        movq    48(x), %rdx
        mulxq   %rdx, %rdx, %r13
        adcxq   %r12, %r12
        adoxq   %rdx, %r12
        adcxq   zero, %r13
        adoxq   zero, %r13

// Now the square is 2^448 * H + L with the low half L in %rsp[0..6] and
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

S2N_BN_SIZE_DIRECTIVE(bignum_sqr_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
