// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Multiply-add modulo the order of the edwards448 basepoint
// Inputs x[7], y[7], c[7]; output z[7]
//
//    extern void bignum_madd_n448(uint64_t z[static 7], const uint64_t x[static 7],
//                                 const uint64_t y[static 7],
//                                 const uint64_t c[static 7]);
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


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_madd_n448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_madd_n448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_madd_n448)
        .text
        .balign 64

#define z %rdi
#define x %rsi

// Copied in from %rdx once c is loaded

#define y %rcx

// A zero register

#define zero %rbp
#define zeroe %ebp

// The four digits of c = 2^446 - n_448 < 2^224

#define C0 0xdc873d6d54a7bb0d
#define C1 0xde933d8d723a70aa
#define C2 0x3bb124b65129c96f
#define C3 0x8335dc16

// The four digits of 4 * c = 2^448 mod n_448 < 2^226, which are also
// stored on the stack at k0,...,k3 for use as multiplier operands

#define K0 0x721cf5b5529eec34
#define K1 0x7a4cf635c8e9c2ab
#define K2 0xeec492d944a725bf
#define K3 0x20cd77058

#define k0  56(%rsp)
#define k1  64(%rsp)
#define k2  72(%rsp)
#define k3  80(%rsp)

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

// One step of reduction, folding the top digit h = m6 of the 7-digit state
// [m6;m5;m4;m3;m2;m1;m0] into the 7 digits below it, which are the rest of
// the state and the next digit w, using 2^448 == 4 * c (mod n_448). Thus
// [m5;m4;m3;m2;m1;m0;w] + h * 4 * c is formed in [m5;m4;m3;m2;m1;m0;f],
// and if that carries out of 448 bits, 4 * c is added back to the bottom
// 5 digits (since the result without the carry is then < 2^290 it can't
// carry further). This uses %rax, %rbx, %rcx, %rdx, %rbp and %rsi as temporaries.

#define reduce(m6,m5,m4,m3,m2,m1,m0,f,w)        \
        movq    m6, %rdx ;                        \
        mulxq   k0, f, %rbx ;                     \
        mulxq   k1, %rax, %rbp ;                   \
        addq    %rax, %rbx ;                       \
        mulxq   k2, %rax, %rcx ;                   \
        adcq    %rax, %rbp ;                       \
        mulxq   k3, %rax, %rsi ;                   \
        adcq    %rax, %rcx ;                       \
        adcq    $0, %rsi ;                         \
        addq    w, f ;                           \
        adcq    %rbx, m0 ;                        \
        adcq    %rbp, m1 ;                        \
        adcq    %rcx, m2 ;                        \
        adcq    %rsi, m3 ;                        \
        adcq    $0, m4 ;                          \
        adcq    $0, m5 ;                          \
        sbbq    %rax, %rax ;                       \
        movq    k0, %rbx ;                        \
        andq    %rax, %rbx ;                       \
        movq    k1, %rbp ;                        \
        andq    %rax, %rbp ;                       \
        movq    k2, %rcx ;                        \
        andq    %rax, %rcx ;                       \
        andq    k3, %rax ;                        \
        addq    %rbx, f ;                         \
        adcq    %rbp, m0 ;                        \
        adcq    %rcx, m1 ;                        \
        adcq    %rax, m2 ;                        \
        adcq    $0, m3

S2N_BN_SYMBOL(bignum_madd_n448):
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
// which holds the low half of the product and the digits of 4 * c

        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(88)

        movq    $K0, %rax
        movq    %rax, k0
        movq    $K1, %rax
        movq    %rax, k1
        movq    $K2, %rax
        movq    %rax, k2
        movq    $K3, %rax
        movq    %rax, k3

// Start the accumulation with c, then move y into a safe register

        movq    (%rcx), %r8
        movq    8(%rcx), %r9
        movq    16(%rcx), %r10
        movq    24(%rcx), %r11
        movq    32(%rcx), %r12
        movq    40(%rcx), %r13
        movq    48(%rcx), %r14
        movq    %rdx, y

// A 7x7 schoolbook multiply-add x * y + c by rows with MULX, the low half
// going to the stack in %rsp[0..6] and the high half staying in the
// rotating register window %r8,...,%r15.

// Row 0

        xorl    zeroe, zeroe
        movq    (y), %rdx
        mulpadd(%r9,%r8,(x))
        mulpadd(%r10,%r9,8(x))
        mulpadd(%r11,%r10,16(x))
        mulpadd(%r12,%r11,24(x))
        mulpadd(%r13,%r12,32(x))
        mulpadd(%r14,%r13,40(x))
        mulpade(%r15,%r14,48(x))
        adcq    zero, %r15
        movq    %r8, (%rsp)

// Row 1

        xorl    zeroe, zeroe
        movq    8(y), %rdx
        mulpadd(%r10,%r9,(x))
        mulpadd(%r11,%r10,8(x))
        mulpadd(%r12,%r11,16(x))
        mulpadd(%r13,%r12,24(x))
        mulpadd(%r14,%r13,32(x))
        mulpadd(%r15,%r14,40(x))
        mulpade(%r8,%r15,48(x))
        adcq    zero, %r8
        movq    %r9, 8(%rsp)

// Row 2

        xorl    zeroe, zeroe
        movq    16(y), %rdx
        mulpadd(%r11,%r10,(x))
        mulpadd(%r12,%r11,8(x))
        mulpadd(%r13,%r12,16(x))
        mulpadd(%r14,%r13,24(x))
        mulpadd(%r15,%r14,32(x))
        mulpadd(%r8,%r15,40(x))
        mulpade(%r9,%r8,48(x))
        adcq    zero, %r9
        movq    %r10, 16(%rsp)

// Row 3

        xorl    zeroe, zeroe
        movq    24(y), %rdx
        mulpadd(%r12,%r11,(x))
        mulpadd(%r13,%r12,8(x))
        mulpadd(%r14,%r13,16(x))
        mulpadd(%r15,%r14,24(x))
        mulpadd(%r8,%r15,32(x))
        mulpadd(%r9,%r8,40(x))
        mulpade(%r10,%r9,48(x))
        adcq    zero, %r10
        movq    %r11, 24(%rsp)

// Row 4

        xorl    zeroe, zeroe
        movq    32(y), %rdx
        mulpadd(%r13,%r12,(x))
        mulpadd(%r14,%r13,8(x))
        mulpadd(%r15,%r14,16(x))
        mulpadd(%r8,%r15,24(x))
        mulpadd(%r9,%r8,32(x))
        mulpadd(%r10,%r9,40(x))
        mulpade(%r11,%r10,48(x))
        adcq    zero, %r11
        movq    %r12, 32(%rsp)

// Row 5

        xorl    zeroe, zeroe
        movq    40(y), %rdx
        mulpadd(%r14,%r13,(x))
        mulpadd(%r15,%r14,8(x))
        mulpadd(%r8,%r15,16(x))
        mulpadd(%r9,%r8,24(x))
        mulpadd(%r10,%r9,32(x))
        mulpadd(%r11,%r10,40(x))
        mulpade(%r12,%r11,48(x))
        adcq    zero, %r12
        movq    %r13, 40(%rsp)

// Row 6

        xorl    zeroe, zeroe
        movq    48(y), %rdx
        mulpadd(%r15,%r14,(x))
        mulpadd(%r8,%r15,8(x))
        mulpadd(%r9,%r8,16(x))
        mulpadd(%r10,%r9,24(x))
        mulpadd(%r11,%r10,32(x))
        mulpadd(%r12,%r11,40(x))
        mulpade(%r13,%r12,48(x))
        adcq    zero, %r13
        movq    %r14, 48(%rsp)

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

        CFI_INC_RSP(88)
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

S2N_BN_SIZE_DIRECTIVE(bignum_madd_n448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
