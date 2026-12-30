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

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mul_p448_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mul_p448_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mul_p448_alt)
        .text
        .balign 64

#define z %rdi
#define x %rsi

// This is moved from %rdx to free it for muls

#define y %rcx

// Macro for the key "multiply and add to (c,h,l)" step

#define combadd(c,h,l,numa,numb)                \
        movq    numa, %rax ;                      \
        mulq     numb;                 \
        addq    %rax, l ;                         \
        adcq    %rdx, h ;                         \
        adcq    $0, c

// A short form where we don't expect a top carry

#define combads(h,l,numa,numb)                  \
        movq    numa, %rax ;                      \
        mulq     numb;                 \
        addq    %rax, l ;                         \
        adcq    %rdx, h

S2N_BN_SYMBOL(bignum_mul_p448_alt):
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

// A 7x7 product by columns with MUL and a rotating 3-word window. The
// columns 0..6 go to the stack in %rsp[0..6] and the columns 7..13 stay in
// the registers [%rdi;%rbp;%rbx;%r15;%r14;%r13;%r12].
// Column 0

        movq    (x), %rax
        mulq     (y)
        movq    %rax, (%rsp)
        movq    %rdx, %rbp

// Column 1

        xorl    %edi, %edi
        xorl    %r8d, %r8d
        combadd(%r8,%rdi,%rbp,(x),8(y))
        combadd(%r8,%rdi,%rbp,8(x),(y))
        movq    %rbp, 8(%rsp)

// Column 2

        xorl    %r9d, %r9d
        combadd(%r9,%r8,%rdi,(x),16(y))
        combadd(%r9,%r8,%rdi,8(x),8(y))
        combadd(%r9,%r8,%rdi,16(x),(y))
        movq    %rdi, 16(%rsp)

// Column 3

        xorl    %r10d, %r10d
        combadd(%r10,%r9,%r8,(x),24(y))
        combadd(%r10,%r9,%r8,8(x),16(y))
        combadd(%r10,%r9,%r8,16(x),8(y))
        combadd(%r10,%r9,%r8,24(x),(y))
        movq    %r8, 24(%rsp)

// Column 4

        xorl    %r11d, %r11d
        combadd(%r11,%r10,%r9,(x),32(y))
        combadd(%r11,%r10,%r9,8(x),24(y))
        combadd(%r11,%r10,%r9,16(x),16(y))
        combadd(%r11,%r10,%r9,24(x),8(y))
        combadd(%r11,%r10,%r9,32(x),(y))
        movq    %r9, 32(%rsp)

// Column 5

        xorl    %r12d, %r12d
        combadd(%r12,%r11,%r10,(x),40(y))
        combadd(%r12,%r11,%r10,8(x),32(y))
        combadd(%r12,%r11,%r10,16(x),24(y))
        combadd(%r12,%r11,%r10,24(x),16(y))
        combadd(%r12,%r11,%r10,32(x),8(y))
        combadd(%r12,%r11,%r10,40(x),(y))
        movq    %r10, 40(%rsp)

// Column 6

        xorl    %r13d, %r13d
        combadd(%r13,%r12,%r11,(x),48(y))
        combadd(%r13,%r12,%r11,8(x),40(y))
        combadd(%r13,%r12,%r11,16(x),32(y))
        combadd(%r13,%r12,%r11,24(x),24(y))
        combadd(%r13,%r12,%r11,32(x),16(y))
        combadd(%r13,%r12,%r11,40(x),8(y))
        combadd(%r13,%r12,%r11,48(x),(y))
        movq    %r11, 48(%rsp)

// Column 7

        xorl    %r14d, %r14d
        combadd(%r14,%r13,%r12,8(x),48(y))
        combadd(%r14,%r13,%r12,16(x),40(y))
        combadd(%r14,%r13,%r12,24(x),32(y))
        combadd(%r14,%r13,%r12,32(x),24(y))
        combadd(%r14,%r13,%r12,40(x),16(y))
        combadd(%r14,%r13,%r12,48(x),8(y))

// Column 8

        xorl    %r15d, %r15d
        combadd(%r15,%r14,%r13,16(x),48(y))
        combadd(%r15,%r14,%r13,24(x),40(y))
        combadd(%r15,%r14,%r13,32(x),32(y))
        combadd(%r15,%r14,%r13,40(x),24(y))
        combadd(%r15,%r14,%r13,48(x),16(y))

// Column 9

        xorl    %ebx, %ebx
        combadd(%rbx,%r15,%r14,24(x),48(y))
        combadd(%rbx,%r15,%r14,32(x),40(y))
        combadd(%rbx,%r15,%r14,40(x),32(y))
        combadd(%rbx,%r15,%r14,48(x),24(y))

// Column 10

        xorl    %ebp, %ebp
        combadd(%rbp,%rbx,%r15,32(x),48(y))
        combadd(%rbp,%rbx,%r15,40(x),40(y))
        combadd(%rbp,%rbx,%r15,48(x),32(y))

// Column 11

        xorl    %edi, %edi
        combadd(%rdi,%rbp,%rbx,40(x),48(y))
        combadd(%rdi,%rbp,%rbx,48(x),40(y))

// Columns 12 and 13

        combads(%rdi,%rbp,48(x),48(y))

// Now the product is 2^448 * H + L with the low half L in %rsp[0..6] and
// the high half H = [%rdi;%rbp;%rbx;%r15;%r14;%r13;%r12]. Write theta = 2^224, so
// that 2^448 == theta + 1 (mod p_448), and H = C + theta * D where C and
// D are both < 2^224. Then since theta^2 == theta + 1 (mod p_448),
//
//   2^448 * H == H + theta * C + theta^2 * D
//             == H + theta * D + (D + theta * C)  (mod p_448)
//
// where rot(H) = D + theta * C is H rotated right by 224 bits. So we
// form S = L + (H + theta * D) + rot(H), which is < 4 * 2^448.
//
// First get rot(H) in [%rsi;%rdx;%rax;%r11;%r10;%r9;%r8] using SHRD.

        movq    %r15, %r8
        shrdq   $32, %rbx, %r8
        movq    %rbx, %r9
        shrdq   $32, %rbp, %r9
        movq    %rbp, %r10
        shrdq   $32, %rdi, %r10
        movq    %rdi, %r11
        shrdq   $32, %r12, %r11
        movq    %r12, %rax
        shrdq   $32, %r13, %rax
        movq    %r13, %rdx
        shrdq   $32, %r14, %rdx
        movq    %r14, %rsi
        shrdq   $32, %r15, %rsi

// H + theta * D = H + (H with its low 224 bits cleared), in the
// 8 words [%rcx;%rdi;%rbp;%rbx;%r15;%r14;%r13;%r12]

        movq    $0xffffffff00000000, %rcx
        andq    %r15, %rcx
        addq    %rcx, %r15
        movl    $0, %ecx
        adcq    %rbx, %rbx
        adcq    %rbp, %rbp
        adcq    %rdi, %rdi
        adcq    %rcx, %rcx

// Add L

        addq    (%rsp), %r12
        adcq    8(%rsp), %r13
        adcq    16(%rsp), %r14
        adcq    24(%rsp), %r15
        adcq    32(%rsp), %rbx
        adcq    40(%rsp), %rbp
        adcq    48(%rsp), %rdi
        adcq    $0, %rcx

// Add rot(H)

        addq    %r8, %r12
        adcq    %r9, %r13
        adcq    %r10, %r14
        adcq    %r11, %r15
        adcq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    %rsi, %rdi
        adcq    $0, %rcx

// Now S = 2^448 * c + [%rdi;%rbp;%rbx;%r15;%r14;%r13;%r12] with c = %rcx <= 3.
// Add (c + 1) * (theta + 1) to the low 448 bits. If this carries out,
// the result is the new low 448 bits, otherwise we subtract (theta + 1)
// again. In both cases the result is S mod p_448.

        leaq    1(%rcx), %r8
        movq    %r8, %r9
        shlq    $32, %r9
        addq    %r8, %r12
        adcq    $0, %r13
        adcq    $0, %r14
        adcq    %r9, %r15
        adcq    $0, %rbx
        adcq    $0, %rbp
        adcq    $0, %rdi

        sbbq    %r8, %r8
        addq    $1, %r8
        movq    %r8, %r9
        shlq    $32, %r9
        subq    %r8, %r12
        sbbq    $0, %r13
        sbbq    $0, %r14
        sbbq    %r9, %r15
        sbbq    $0, %rbx
        sbbq    $0, %rbp
        sbbq    $0, %rdi

// Write back the result

        movq    56(%rsp), %r8
        movq    %r12, (%r8)
        movq    %r13, 8(%r8)
        movq    %r14, 16(%r8)
        movq    %r15, 24(%r8)
        movq    %rbx, 32(%r8)
        movq    %rbp, 40(%r8)
        movq    %rdi, 48(%r8)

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

S2N_BN_SIZE_DIRECTIVE(bignum_mul_p448_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
