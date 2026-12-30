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

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_sqr_p448_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_sqr_p448_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_sqr_p448_alt)
        .text
        .balign 64

#define z %rdi
#define x %rsi

// Stack layout: the low 7 words of the square at %rsp[0..6], the output
// pointer at %rsp[7] and the words 1..13 of the sum of the squares
// x[i]^2 * 2^(128*i) at %rsp[8..20]

#define zsave  56(%rsp)
#define sq(k)  56+8*(k)(%rsp)

// Square x[i] into the two stack words sq(2*i) and sq(2*i+1)

#define sqrstore(i)                             \
        movq    8*(i)(x), %rax ;                 \
        mulq    %rax;                            \
        movq    %rax, sq(2*(i)) ;                 \
        movq    %rdx, sq(2*(i)+1)

// Start a row of cross products: (%rbx,l) = x[j] * x[i]

#define rowstart(l,i,j)                         \
        movq    8*(j)(x), %rax ;                 \
        mulq     8*(i)(x);            \
        movq    %rax, l ;                         \
        movq    %rdx, %rbx

// Continue the first row: (%rbx,l) = x[j] * x[i] + %rbx

#define rowmove(l,i,j)                          \
        movq    8*(j)(x), %rax ;                 \
        mulq     8*(i)(x);            \
        addq    %rbx, %rax ;                       \
        adcq    $0, %rdx ;                         \
        movq    %rax, l ;                         \
        movq    %rdx, %rbx

// Start a later row: (%rbx,l) = x[j] * x[i] + l

#define rowfirst(l,i,j)                         \
        movq    8*(j)(x), %rax ;                 \
        mulq     8*(i)(x);            \
        addq    %rax, l ;                         \
        adcq    $0, %rdx ;                         \
        movq    %rdx, %rbx

// Continue a later row: (%rbx,l) = x[j] * x[i] + %rbx + l

#define rowadd(l,i,j)                           \
        movq    8*(j)(x), %rax ;                 \
        mulq     8*(i)(x);            \
        addq    %rbx, %rax ;                       \
        adcq    $0, %rdx ;                         \
        addq    %rax, l ;                         \
        adcq    $0, %rdx ;                         \
        movq    %rdx, %rbx

// Finish a later row: (h,l) = x[j] * x[i] + %rbx + l

#define rowlast(h,l,i,j)                        \
        movq    8*(j)(x), %rax ;                 \
        mulq     8*(i)(x);            \
        addq    %rbx, %rax ;                       \
        adcq    $0, %rdx ;                         \
        addq    %rax, l ;                         \
        adcq    $0, %rdx ;                         \
        movq    %rdx, h

S2N_BN_SYMBOL(bignum_sqr_p448_alt):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
#endif

// Save more registers to play with and make temporary space on stack

        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(168)
        movq    z, zsave

// The squares x[i]^2 first, word 0 going directly to %rsp[0]

        movq    (x), %rax
        mulq    %rax
        movq    %rax, (%rsp)
        movq    %rdx, sq(1)
        sqrstore(1)
        sqrstore(2)
        sqrstore(3)
        sqrstore(4)
        sqrstore(5)
        sqrstore(6)

// The cross products x[i] * x[j] with i < j by rows, each row being a
// single carry chain through the carry word %rbx. The finished positions
// 1..6 go to the stack and positions 7..12 stay in [%rbp;%r15;%r14;%r13;%r12;%r11].
// Row 0: positions 1..7 in [%r11;%r10;%r9;%r8;%rdi;%rcx;%rbp]

        rowstart(%rbp,0,1)
        rowmove(%rcx,0,2)
        rowmove(%rdi,0,3)
        rowmove(%r8,0,4)
        rowmove(%r9,0,5)
        movq    48(x), %rax
        mulq     (x)
        addq    %rbx, %rax
        adcq    $0, %rdx
        movq    %rax, %r10
        movq    %rdx, %r11
        movq    %rbp, 8(%rsp)
        movq    %rcx, 16(%rsp)

// Row 1: positions 3..8

        rowfirst(%rdi,1,2)
        rowadd(%r8,1,3)
        rowadd(%r9,1,4)
        rowadd(%r10,1,5)
        rowlast(%r12,%r11,1,6)
        movq    %rdi, 24(%rsp)
        movq    %r8, 32(%rsp)

// Row 2: positions 5..9

        rowfirst(%r9,2,3)
        rowadd(%r10,2,4)
        rowadd(%r11,2,5)
        rowlast(%r13,%r12,2,6)
        movq    %r9, 40(%rsp)
        movq    %r10, 48(%rsp)

// Row 3: positions 7..10

        rowfirst(%r11,3,4)
        rowadd(%r12,3,5)
        rowlast(%r14,%r13,3,6)

// Row 4: positions 9..11

        rowfirst(%r13,4,5)
        rowlast(%r15,%r14,4,6)

// Row 5: positions 11..12

        movq    48(x), %rax
        mulq     40(x)
        addq    %rax, %r15
        adcq    $0, %rdx
        movq    %rdx, %rbp

// Double the cross products, the top position 13 going to %rcx

        movl    $0, %ecx
        movq    8(%rsp), %rax
        addq    %rax, %rax
        movq    %rax, 8(%rsp)
        movq    16(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 16(%rsp)
        movq    24(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 24(%rsp)
        movq    32(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 32(%rsp)
        movq    40(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 40(%rsp)
        movq    48(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 48(%rsp)
        adcq    %r11, %r11
        adcq    %r12, %r12
        adcq    %r13, %r13
        adcq    %r14, %r14
        adcq    %r15, %r15
        adcq    %rbp, %rbp
        adcq    %rcx, %rcx

// Add the squares

        movq    8(%rsp), %rax
        addq    sq(1), %rax
        movq    %rax, 8(%rsp)
        movq    16(%rsp), %rax
        adcq    sq(2), %rax
        movq    %rax, 16(%rsp)
        movq    24(%rsp), %rax
        adcq    sq(3), %rax
        movq    %rax, 24(%rsp)
        movq    32(%rsp), %rax
        adcq    sq(4), %rax
        movq    %rax, 32(%rsp)
        movq    40(%rsp), %rax
        adcq    sq(5), %rax
        movq    %rax, 40(%rsp)
        movq    48(%rsp), %rax
        adcq    sq(6), %rax
        movq    %rax, 48(%rsp)
        adcq    sq(7), %r11
        adcq    sq(8), %r12
        adcq    sq(9), %r13
        adcq    sq(10), %r14
        adcq    sq(11), %r15
        adcq    sq(12), %rbp
        adcq    sq(13), %rcx

// Now the square is 2^448 * H + L with the low half L in %rsp[0..6] and
// the high half H = [%rcx;%rbp;%r15;%r14;%r13;%r12;%r11]. Write theta = 2^224, so
// that 2^448 == theta + 1 (mod p_448), and H = C + theta * D where C and
// D are both < 2^224. Then since theta^2 == theta + 1 (mod p_448),
//
//   2^448 * H == H + theta * C + theta^2 * D
//             == H + theta * D + (D + theta * C)  (mod p_448)
//
// where rot(H) = D + theta * C is H rotated right by 224 bits. So we
// form S = L + (H + theta * D) + rot(H), which is < 4 * 2^448.
//
// First get rot(H) in [%rdx;%rax;%r10;%r9;%r8;%rdi;%rbx] using SHRD.

        movq    %r14, %rbx
        shrdq   $32, %r15, %rbx
        movq    %r15, %rdi
        shrdq   $32, %rbp, %rdi
        movq    %rbp, %r8
        shrdq   $32, %rcx, %r8
        movq    %rcx, %r9
        shrdq   $32, %r11, %r9
        movq    %r11, %r10
        shrdq   $32, %r12, %r10
        movq    %r12, %rax
        shrdq   $32, %r13, %rax
        movq    %r13, %rdx
        shrdq   $32, %r14, %rdx

// H + theta * D = H + (H with its low 224 bits cleared), in the
// 8 words [%rsi;%rcx;%rbp;%r15;%r14;%r13;%r12;%r11]

        movq    $0xffffffff00000000, %rsi
        andq    %r14, %rsi
        addq    %rsi, %r14
        movl    $0, %esi
        adcq    %r15, %r15
        adcq    %rbp, %rbp
        adcq    %rcx, %rcx
        adcq    %rsi, %rsi

// Add L

        addq    (%rsp), %r11
        adcq    8(%rsp), %r12
        adcq    16(%rsp), %r13
        adcq    24(%rsp), %r14
        adcq    32(%rsp), %r15
        adcq    40(%rsp), %rbp
        adcq    48(%rsp), %rcx
        adcq    $0, %rsi

// Add rot(H)

        addq    %rbx, %r11
        adcq    %rdi, %r12
        adcq    %r8, %r13
        adcq    %r9, %r14
        adcq    %r10, %r15
        adcq    %rax, %rbp
        adcq    %rdx, %rcx
        adcq    $0, %rsi

// Now S = 2^448 * c + [%rcx;%rbp;%r15;%r14;%r13;%r12;%r11] with c = %rsi <= 3.
// Add (c + 1) * (theta + 1) to the low 448 bits. If this carries out,
// the result is the new low 448 bits, otherwise we subtract (theta + 1)
// again. In both cases the result is S mod p_448.

        leaq    1(%rsi), %rbx
        movq    %rbx, %rdi
        shlq    $32, %rdi
        addq    %rbx, %r11
        adcq    $0, %r12
        adcq    $0, %r13
        adcq    %rdi, %r14
        adcq    $0, %r15
        adcq    $0, %rbp
        adcq    $0, %rcx

        sbbq    %rbx, %rbx
        addq    $1, %rbx
        movq    %rbx, %rdi
        shlq    $32, %rdi
        subq    %rbx, %r11
        sbbq    $0, %r12
        sbbq    $0, %r13
        sbbq    %rdi, %r14
        sbbq    $0, %r15
        sbbq    $0, %rbp
        sbbq    $0, %rcx

// Write back the result

        movq    zsave, %rbx
        movq    %r11, (%rbx)
        movq    %r12, 8(%rbx)
        movq    %r13, 16(%rbx)
        movq    %r14, 24(%rbx)
        movq    %r15, 32(%rbx)
        movq    %rbp, 40(%rbx)
        movq    %rcx, 48(%rbx)

// Restore registers and return

        CFI_INC_RSP(168)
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

S2N_BN_SIZE_DIRECTIVE(bignum_sqr_p448_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
