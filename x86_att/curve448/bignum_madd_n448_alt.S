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

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_madd_n448_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_madd_n448_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_madd_n448_alt)
        .text
        .balign 64

#define z %rdi
#define x %rsi
#define c %rcx

// This is moved from %rdx to free it for muls

#define y %rbx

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
        movq    numa, %rax ;                      \
        mulq     numb;                 \
        addq    %rax, l ;                         \
        adcq    %rdx, h ;                         \
        adcq    $0, c

// A variant also adding the addend digit numc, which can't overflow the
// 128-bit product since (2^64 - 1)^2 + (2^64 - 1) < 2^128

#define combaddc(c,h,l,numa,numb,numc)          \
        movq    numa, %rax ;                      \
        mulq     numb;                 \
        addq    numc, %rax ;                      \
        adcq    $0, %rdx ;                         \
        addq    %rax, l ;                         \
        adcq    %rdx, h ;                         \
        adcq    $0, c

// A short form where we don't expect a top carry

#define combads(h,l,numa,numb)                  \
        movq    numa, %rax ;                      \
        mulq     numb;                 \
        addq    %rax, l ;                         \
        adcq    %rdx, h

// One step of reduction, folding the top digit h = m6 of the 7-digit state
// [m6;m5;m4;m3;m2;m1;m0] into the 7 digits below it, which are the rest of
// the state and the next digit w, using 2^448 == 4 * c (mod n_448). Thus
// [m5;m4;m3;m2;m1;m0;w] + h * 4 * c is formed in [m5;m4;m3;m2;m1;m0;f],
// and if that carries out of 448 bits, 4 * c is added back to the bottom
// 5 digits (since the result without the carry is then < 2^290 it can't
// carry further). This uses %rax, %rbx, %rcx, %rdx and %rbp as temporaries.

#define reduce(m6,m5,m4,m3,m2,m1,m0,f,w)        \
        movq    $K0, %rax ;                       \
        mulq    m6;                             \
        movq    %rax, f ;                         \
        movq    %rdx, %rbx ;                       \
        movq    $K1, %rax ;                       \
        mulq    m6;                             \
        addq    %rax, %rbx ;                       \
        adcq    $0, %rdx ;                         \
        movq    %rdx, %rbp ;                       \
        movq    $K2, %rax ;                       \
        mulq    m6;                             \
        addq    %rax, %rbp ;                       \
        adcq    $0, %rdx ;                         \
        movq    %rdx, %rcx ;                       \
        movq    $K3, %rax ;                       \
        mulq    m6;                             \
        addq    %rax, %rcx ;                       \
        adcq    $0, %rdx ;                         \
        addq    w, f ;                           \
        adcq    %rbx, m0 ;                        \
        adcq    %rbp, m1 ;                        \
        adcq    %rcx, m2 ;                        \
        adcq    %rdx, m3 ;                        \
        adcq    $0, m4 ;                          \
        adcq    $0, m5 ;                          \
        sbbq    %rax, %rax ;                       \
        movq    $K0, %rbx ;                       \
        andq    %rax, %rbx ;                       \
        movq    $K1, %rbp ;                       \
        andq    %rax, %rbp ;                       \
        movq    $K2, %rcx ;                       \
        andq    %rax, %rcx ;                       \
        movq    $K3, %rdx ;                       \
        andq    %rdx, %rax ;                       \
        addq    %rbx, f ;                         \
        adcq    %rbp, m0 ;                        \
        adcq    %rcx, m1 ;                        \
        adcq    %rax, m2 ;                        \
        adcq    $0, m3

S2N_BN_SYMBOL(bignum_madd_n448_alt):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        movq    %r8, %rdx
        movq    %r9, %rcx
#endif

// Save more registers to play with and make temporary space on stack,
// which holds the low half of the product

        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(56)

// Copy y into a safe register to start with

        movq    %rdx, y

// A 7x7 multiply-add x * y + c by columns with MUL and a rotating 3-word
// window, adding the digits of c with the first product in each of the
// columns 0..6. The columns 0..6 go to the stack in %rsp[0..6] and the
// columns 7..13 stay in the registers [%r13;%r12;%r11;%r10;%r9;%r8;%r15].

// Column 0

        movq    (x), %rax
        mulq     (y)
        addq    (c), %rax
        adcq    $0, %rdx
        movq    %rax, (%rsp)
        movq    %rdx, %r9

// Column 1

        xorl    %r10d, %r10d
        xorl    %r11d, %r11d
        combaddc(%r11,%r10,%r9,(x),8(y),8(c))
        combadd(%r11,%r10,%r9,8(x),(y))
        movq    %r9, 8(%rsp)

// Column 2

        xorl    %r12d, %r12d
        combaddc(%r12,%r11,%r10,(x),16(y),16(c))
        combadd(%r12,%r11,%r10,8(x),8(y))
        combadd(%r12,%r11,%r10,16(x),(y))
        movq    %r10, 16(%rsp)

// Column 3

        xorl    %r13d, %r13d
        combaddc(%r13,%r12,%r11,(x),24(y),24(c))
        combadd(%r13,%r12,%r11,8(x),16(y))
        combadd(%r13,%r12,%r11,16(x),8(y))
        combadd(%r13,%r12,%r11,24(x),(y))
        movq    %r11, 24(%rsp)

// Column 4

        xorl    %r14d, %r14d
        combaddc(%r14,%r13,%r12,(x),32(y),32(c))
        combadd(%r14,%r13,%r12,8(x),24(y))
        combadd(%r14,%r13,%r12,16(x),16(y))
        combadd(%r14,%r13,%r12,24(x),8(y))
        combadd(%r14,%r13,%r12,32(x),(y))
        movq    %r12, 32(%rsp)

// Column 5

        xorl    %r15d, %r15d
        combaddc(%r15,%r14,%r13,(x),40(y),40(c))
        combadd(%r15,%r14,%r13,8(x),32(y))
        combadd(%r15,%r14,%r13,16(x),24(y))
        combadd(%r15,%r14,%r13,24(x),16(y))
        combadd(%r15,%r14,%r13,32(x),8(y))
        combadd(%r15,%r14,%r13,40(x),(y))
        movq    %r13, 40(%rsp)

// Column 6

        xorl    %r8d, %r8d
        combaddc(%r8,%r15,%r14,(x),48(y),48(c))
        combadd(%r8,%r15,%r14,8(x),40(y))
        combadd(%r8,%r15,%r14,16(x),32(y))
        combadd(%r8,%r15,%r14,24(x),24(y))
        combadd(%r8,%r15,%r14,32(x),16(y))
        combadd(%r8,%r15,%r14,40(x),8(y))
        combadd(%r8,%r15,%r14,48(x),(y))
        movq    %r14, 48(%rsp)

// Column 7

        xorl    %r9d, %r9d
        combadd(%r9,%r8,%r15,8(x),48(y))
        combadd(%r9,%r8,%r15,16(x),40(y))
        combadd(%r9,%r8,%r15,24(x),32(y))
        combadd(%r9,%r8,%r15,32(x),24(y))
        combadd(%r9,%r8,%r15,40(x),16(y))
        combadd(%r9,%r8,%r15,48(x),8(y))

// Column 8

        xorl    %r10d, %r10d
        combadd(%r10,%r9,%r8,16(x),48(y))
        combadd(%r10,%r9,%r8,24(x),40(y))
        combadd(%r10,%r9,%r8,32(x),32(y))
        combadd(%r10,%r9,%r8,40(x),24(y))
        combadd(%r10,%r9,%r8,48(x),16(y))

// Column 9

        xorl    %r11d, %r11d
        combadd(%r11,%r10,%r9,24(x),48(y))
        combadd(%r11,%r10,%r9,32(x),40(y))
        combadd(%r11,%r10,%r9,40(x),32(y))
        combadd(%r11,%r10,%r9,48(x),24(y))

// Column 10

        xorl    %r12d, %r12d
        combadd(%r12,%r11,%r10,32(x),48(y))
        combadd(%r12,%r11,%r10,40(x),40(y))
        combadd(%r12,%r11,%r10,48(x),32(y))

// Column 11

        xorl    %r13d, %r13d
        combadd(%r13,%r12,%r11,40(x),48(y))
        combadd(%r13,%r12,%r11,48(x),40(y))

// Column 12 and 13

        combads(%r13,%r12,48(x),48(y))


// Now x * y + c = 2^448 * h + l with the low half l in %rsp[0..6] and the
// high half h = [%r13;%r12;%r11;%r10;%r9;%r8;%r15]. Fold in the digits of l from
// the top down, keeping a 7-digit state congruent modulo n_448.

        reduce(%r13,%r12,%r11,%r10,%r9,%r8,%r15,%r14,48(%rsp))
        reduce(%r12,%r11,%r10,%r9,%r8,%r15,%r14,%r13,40(%rsp))
        reduce(%r11,%r10,%r9,%r8,%r15,%r14,%r13,%r12,32(%rsp))
        reduce(%r10,%r9,%r8,%r15,%r14,%r13,%r12,%r11,24(%rsp))
        reduce(%r9,%r8,%r15,%r14,%r13,%r12,%r11,%r10,16(%rsp))
        reduce(%r8,%r15,%r14,%r13,%r12,%r11,%r10,%r9,8(%rsp))
        reduce(%r15,%r14,%r13,%r12,%r11,%r10,%r9,%r8,(%rsp))

// Final reduction of the state r = [%r14;%r13;%r12;%r11;%r10;%r9;%r8] modulo
// n_448, which is arbitrary but < 2^448, and writeback. Get the quotient
// q = floor(r / 2^446) <= 3 in %rcx and form [%r15;%rsi;%rbp;%rbx] = q * c.

        movq    %r14, %rcx
        shrq    $62, %rcx
        movq    $C0, %rax
        mulq    %rcx
        movq    %rax, %rbx
        movq    %rdx, %rbp
        movq    $C1, %rax
        mulq    %rcx
        addq    %rax, %rbp
        adcq    $0, %rdx
        movq    %rdx, %rsi
        movq    $C2, %rax
        mulq    %rcx
        addq    %rax, %rsi
        adcq    $0, %rdx
        movq    %rdx, %r15
        movq    $C3, %rax
        mulq    %rcx
        addq    %rax, %r15

// Add (r mod 2^446), giving [%r14;%r13;%r12;%r15;%rsi;%rbp;%rbx] = v where
// v = r - q * n_448 < 2^446 + 3 * c, so r mod n_448 is v or v - n_448.

        shlq    $2, %r14
        shrq    $2, %r14
        addq    %r8, %rbx
        adcq    %r9, %rbp
        adcq    %r10, %rsi
        adcq    %r11, %r15
        adcq    $0, %r12
        adcq    $0, %r13
        adcq    $0, %r14

// Form [%rdx;%rcx;%rax;%r11;%r10;%r9;%r8] = v + (2^448 - n_448) mod 2^448 where
// 2^448 - n_448 = 3 * 2^446 + c, with CF set exactly if v >= n_448, in
// which case it is v - n_448.

        movq    $C0, %r8
        addq    %rbx, %r8
        movq    $C1, %r9
        adcq    %rbp, %r9
        movq    $C2, %r10
        adcq    %rsi, %r10
        movq    $C3, %r11
        adcq    %r15, %r11
        movq    %r12, %rax
        adcq    $0, %rax
        movq    %r13, %rcx
        adcq    $0, %rcx
        movq    $0xc000000000000000, %rdx
        adcq    %r14, %rdx

// Select the right one and write back

        cmovcq  %r8, %rbx
        cmovcq  %r9, %rbp
        cmovcq  %r10, %rsi
        cmovcq  %r11, %r15
        cmovcq  %rax, %r12
        cmovcq  %rcx, %r13
        cmovcq  %rdx, %r14

        movq    %rbx, (z)
        movq    %rbp, 8(z)
        movq    %rsi, 16(z)
        movq    %r15, 24(z)
        movq    %r12, 32(z)
        movq    %r13, 40(z)
        movq    %r14, 48(z)

// Restore registers and return

        CFI_INC_RSP(56)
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

S2N_BN_SIZE_DIRECTIVE(bignum_madd_n448_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
