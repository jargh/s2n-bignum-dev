// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Reduce modulo basepoint order, z := x mod n_448
// Input x[k]; output z[7]
//
//    extern void bignum_mod_n448(uint64_t z[static 7], uint64_t k,
//                                const uint64_t *x);
//
// Reduction is modulo the order of the edwards448 basepoint, which is
// n_448 = 2^446 - 13818066809895115352007386748515426880336692474882178609894547503885
//
// Standard x86-64 ABI: RDI = z, RSI = k, RDX = x
// Microsoft x64 ABI:   RCX = z, RDX = k, R8 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mod_n448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mod_n448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mod_n448)
        .text
        .balign 64

#define z %rdi
#define k %rsi
#define x %rcx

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

S2N_BN_SYMBOL(bignum_mod_n448):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        movq    %r8, %rdx
#endif

// Save extra registers and make room for z on the stack

        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(8)

// If the input is shorter than 7 digits then x < 2^384 < n_448 already,
// so go to a trivial "copy" path

        cmpq    $7, k
        jc      Lbignum_mod_n448_shortinput

// Otherwise load the top 7 digits (top-down) and reduce k by 7. This
// [%r14;%r13;%r12;%r11;%r10;%r9;%r8] is the initial state. The state is only
// kept congruent to the corresponding part of x modulo n_448, and is
// fully reduced at the end.

        subq    $7, k
        movq    48(%rdx,k,8), %r14
        movq    40(%rdx,k,8), %r13
        movq    32(%rdx,k,8), %r12
        movq    24(%rdx,k,8), %r11
        movq    16(%rdx,k,8), %r10
        movq    8(%rdx,k,8), %r9
        movq    (%rdx,k,8), %r8

// Move x into another register to leave %rdx free for multiplies,
// and save z on the stack

        movq    %rdx, x
        movq    z, (%rsp)

// Now do k-7 iterations of folding in the next digit

        testq   k, k
        jz      Lbignum_mod_n448_final

Lbignum_mod_n448_loop:

// The new value is 2^64 * r + w where r = [%r14;...;%r8] is the state and w
// the next digit. Since 2^448 == 4 * c (mod n_448) we fold the top digit
// h = %r14 back, forming [%r13;...;%r8;w] + h * 4 * c. First get the product
// [%rdx;%rdi;%rbp;%rbx] = h * 4 * c, with the lowest digit in %r15.

        movq    $K0, %rax
        mulq    %r14
        movq    %rax, %r15
        movq    %rdx, %rbx
        movq    $K1, %rax
        mulq    %r14
        addq    %rax, %rbx
        adcq    $0, %rdx
        movq    %rdx, %rbp
        movq    $K2, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    $0, %rdx
        movq    %rdx, %rdi
        movq    $K3, %rax
        mulq    %r14
        addq    %rax, %rdi
        adcq    $0, %rdx

// Add it to [%r13;%r12;%r11;%r10;%r9;%r8;w], giving [%r13;...;%r8;%r15] + 2^448 * CF

        addq    -8(x,k,8), %r15
        adcq    %rbx, %r8
        adcq    %rbp, %r9
        adcq    %rdi, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        adcq    $0, %r13

// If there was a carry, fold it back by adding 4 * c. In that case the
// sum without the carry is < 2^290, so this cannot carry out of 5 digits.

        sbbq    %rax, %rax
        movq    $K0, %rbx
        andq    %rax, %rbx
        movq    $K1, %rbp
        andq    %rax, %rbp
        movq    $K2, %rdi
        andq    %rax, %rdi
        movq    $K3, %rdx
        andq    %rdx, %rax
        addq    %rbx, %r15
        adcq    %rbp, %r8
        adcq    %rdi, %r9
        adcq    %rax, %r10
        adcq    $0, %r11

// Now shuffle registers up and loop

        movq    %r13, %r14
        movq    %r12, %r13
        movq    %r11, %r12
        movq    %r10, %r11
        movq    %r9, %r10
        movq    %r8, %r9
        movq    %r15, %r8

        decq    k
        jnz     Lbignum_mod_n448_loop

// Final reduction of the state r = [%r14;%r13;%r12;%r11;%r10;%r9;%r8] modulo
// n_448, which is arbitrary but < 2^448, and writeback.

Lbignum_mod_n448_final:

        movq    (%rsp), z

// Get the quotient q = floor(r / 2^446) <= 3 in %rcx and form
// [%r15;%rsi;%rbp;%rbx] = q * c < 2^226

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

        jmp     Lbignum_mod_n448_end

// Short input: copy it, padding with zeros

Lbignum_mod_n448_shortinput:

        xorq    %r8, %r8
        xorq    %r9, %r9
        xorq    %r10, %r10
        xorq    %r11, %r11
        xorq    %r12, %r12
        xorq    %r13, %r13
        xorq    %r14, %r14

        testq   k, k
        jz      Lbignum_mod_n448_writeback
        movq    (%rdx), %r8
        decq    k
        jz      Lbignum_mod_n448_writeback
        movq    8(%rdx), %r9
        decq    k
        jz      Lbignum_mod_n448_writeback
        movq    16(%rdx), %r10
        decq    k
        jz      Lbignum_mod_n448_writeback
        movq    24(%rdx), %r11
        decq    k
        jz      Lbignum_mod_n448_writeback
        movq    32(%rdx), %r12
        decq    k
        jz      Lbignum_mod_n448_writeback
        movq    40(%rdx), %r13

Lbignum_mod_n448_writeback:

        movq    %r8, (z)
        movq    %r9, 8(z)
        movq    %r10, 16(z)
        movq    %r11, 24(z)
        movq    %r12, 32(z)
        movq    %r13, 40(z)
        movq    %r14, 48(z)

// Restore registers and return

Lbignum_mod_n448_end:

        CFI_INC_RSP(8)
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

S2N_BN_SIZE_DIRECTIVE(bignum_mod_n448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
