// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Modular inverse modulo p_25519 = 2^255 - 19
// Input x[4]; output z[4]
//
// extern void bignum_inv_p25519(uint64_t z[static 4],const uint64_t x[static 4]);
//
// Assuming the 4-digit input x is coprime to p_25519, i.e. is not divisible
// by it, returns z < p_25519 such that x * z == 1 (mod p_25519). The input
// x does not need to be reduced modulo p_25519, but the output always is.
//
// This version uses the BMI2 instruction BZHI. The function
// bignum_inv_p25519_alt does the same without BMI2 or ADX.
//
// Standard x86-64 ABI: RDI = z, RSI = x
// Microsoft x64 ABI:   RCX = z, RDX = x
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_inv_p25519)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_inv_p25519)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_inv_p25519)
        .text
        .balign 32

// Size in bytes of a 64-bit word

#define N 8

// Pointer-offset pairs for temporaries on stack

#define f 0(%rsp)
#define g (4*N)(%rsp)
#define u (8*N)(%rsp)
#define v (12*N)(%rsp)
#define tmp  (16*N)(%rsp)
#define tmp2  (17*N)(%rsp)
#define i  (18*N)(%rsp)
#define d  (19*N)(%rsp)

#define mat (20*N)(%rsp)

// Backup for the input pointer

#define res  (24*N)(%rsp)

// Total size to reserve on the stack

#define NSPACE 26*N

// Syntactic variants to make x86_att version simpler to generate

#define F 0
#define G (4*N)
#define U (8*N)
#define V (12*N)
#define MAT (20*N)

#define ff  (%rsp)
#define gg  (4*N)(%rsp)

// The divstep59(din,fin,gin) macro has the same code as the s2n-bignum
// word_divstep59, but reads d, f and g from the memory operands din, fin
// and gin, accumulates the matrix at [%rsp+MAT], and returns the new d in
// %rsi and the final matrix as
//
// [ %r8   %r10]
// [ %r12  %r14]
//
// but negated (which doesn't matter): the matrix of the first batch is
// negated before it is stored. All other registers and the 32 bytes at
// [%rsp+MAT] are used as scratch.
//
// Assuming d and f are odd and |d| < 2^62, the 59 divsteps are done in
// batches of 17, 17, 17 and 8, each on the low bits of the current f and g
// packed into single registers with the update matrix of the batch so far.
// With n the number of divsteps in the batch and the field positions
// (a,b) = (36,55) for the 17-step batches, (a,b) = (18,28) for the last
// one, the packed values after i divsteps of a batch are
//
//   fuv = 2^6 * (f_i + 2^(a-i) * m00 + 2^(b-i) * m01)
//   grs = 2^7 * (g_i + 2^(a-i) * m10 + 2^(b-i) * m11) + e
//
// where f_0 and g_0 are the low n bits of f and g at the start of the batch,
// [m00 m01; m10 m11] * [f_0; g_0] = 2^i * [f_i; g_i], and e is 0 or 1. And
// throughout, the register for d holds c = (d - 1) / 2 instead, so d = 2c + 1.
//
// The low 8 bits of grs are thus 128 * (g_i mod 2) + e, and BZHI with grs
// as the index gives t = fuv if g_i is odd, and t = 0 if g_i is even, since
// fuv is a multiple of 2^6. With z = 0 if c >= 0 and z = -1 if c < 0, the
// swap condition (c >= 0 and g_i odd) is then just z < t (unsigned), and
//
//   fuv' = if swap then grs >> 1 else fuv
//   grs' = (grs >> 1) - (t XOR z)
//   c'   = if swap then -c else c + 1
//
// in all cases, the new e being 1 just when c < 0. Each divstep is
//
//   mov z, c; sar z, 63; mov h, grs; lea n, [c+1]; bzhi t, fuv, grs;
//   neg c; sar h, 1; cmp z, t; cmovc n, c; cmovc fuv, h; xor t, z; sub h, t
//
// with fuv in %r8, t in %rcx and z in %rdx, grs and h alternating between %r9
// and %r10 and c and n between %rsi and %r11; f and g are kept in %r12 and %r13.

#define divstep59(din,fin,gin)                                          \
        movq    din, %rsi ;                                               \
        movq    fin, %r12 ;                                               \
        movq    gin, %r13 ;                                               \
        sarq    $1, %rsi ;                                                 \
        movq    %r12, %r8 ;                                                \
        andq    $0x1ffff, %r8 ;                                            \
        shlq    $6, %r8 ;                                                  \
        movabsq $0x40000000000, %rax ;                                     \
        addq    %rax, %r8 ;                                                \
        movq    %r13, %r9 ;                                                \
        andq    $0x1ffff, %r9 ;                                            \
        shlq    $7, %r9 ;                                                  \
        movabsq $0x4000000000000000, %rax ;                                \
        addq    %rax, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movabsq $0x80000000000, %rbx ;                                     \
        addq    %r8, %rbx ;                                                \
        sarq    $44, %rbx ;                                                \
        movabsq $0x100000000000, %r9 ;                                     \
        addq    %r10, %r9 ;                                                \
        sarq    $45, %r9 ;                                                 \
        movl    $0x1000000, %eax ;                                         \
        addq    %r8, %rax ;                                                \
        shlq    $20, %rax ;                                                \
        sarq    $45, %rax ;                                                \
        movl    $0x2000000, %ebp ;                                         \
        addq    %r10, %rbp ;                                               \
        shlq    $19, %rbp ;                                                \
        sarq    $45, %rbp ;                                                \
        movq    %r12, %rcx ;                                               \
        imulq   %rax, %rcx ;                                               \
        movq    %r13, %rdx ;                                               \
        imulq   %rbx, %rdx ;                                               \
        addq    %rdx, %rcx ;                                               \
        imulq   %rbp, %r12 ;                                               \
        imulq   %r9, %r13 ;                                                \
        addq    %r12, %r13 ;                                               \
        sarq    $17, %r13 ;                                                \
        movq    %rcx, %r12 ;                                               \
        sarq    $17, %r12 ;                                                \
        negq    %rax;                                                    \
        negq    %rbx;                                                    \
        negq    %rbp;                                                    \
        negq    %r9;                                                     \
        movq    %rax,  MAT(%rsp) ;                               \
        movq    %rbx,  MAT+8(%rsp) ;                             \
        movq    %rbp,  MAT+16(%rsp) ;                            \
        movq    %r9,  MAT+24(%rsp) ;                             \
        movq    %r12, %r8 ;                                                \
        andq    $0x1ffff, %r8 ;                                            \
        shlq    $6, %r8 ;                                                  \
        movabsq $0x40000000000, %rax ;                                     \
        addq    %rax, %r8 ;                                                \
        movq    %r13, %r10 ;                                               \
        andq    $0x1ffff, %r10 ;                                           \
        shlq    $7, %r10 ;                                                 \
        movabsq $0x4000000000000000, %rax ;                                \
        addq    %rax, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movabsq $0x80000000000, %rbx ;                                     \
        addq    %r8, %rbx ;                                                \
        sarq    $44, %rbx ;                                                \
        movabsq $0x100000000000, %r10 ;                                    \
        addq    %r9, %r10 ;                                                \
        sarq    $45, %r10 ;                                                \
        movl    $0x1000000, %eax ;                                         \
        addq    %r8, %rax ;                                                \
        shlq    $20, %rax ;                                                \
        sarq    $45, %rax ;                                                \
        movl    $0x2000000, %ebp ;                                         \
        addq    %r9, %rbp ;                                                \
        shlq    $19, %rbp ;                                                \
        sarq    $45, %rbp ;                                                \
        movq    %r12, %rcx ;                                               \
        imulq   %rax, %rcx ;                                               \
        movq    %r13, %rdx ;                                               \
        imulq   %rbx, %rdx ;                                               \
        addq    %rdx, %rcx ;                                               \
        imulq   %rbp, %r12 ;                                               \
        imulq   %r10, %r13 ;                                               \
        addq    %r12, %r13 ;                                               \
        sarq    $17, %r13 ;                                                \
        movq    %rcx, %r12 ;                                               \
        sarq    $17, %r12 ;                                                \
        movq     MAT(%rsp), %rcx ;                               \
        imulq   %rax, %rcx ;                                               \
        movq     MAT+16(%rsp), %rdx ;                            \
        imulq   %rbx, %rdx ;                                               \
        addq    %rdx, %rcx ;                                               \
        imulq    MAT+8(%rsp), %rax ;                             \
        imulq    MAT+24(%rsp), %rbx ;                            \
        addq    %rbx, %rax ;                                               \
        movq     MAT(%rsp), %rbx ;                               \
        imulq   %rbp, %rbx ;                                               \
        movq     MAT+16(%rsp), %rdx ;                            \
        imulq   %r10, %rdx ;                                               \
        addq    %rdx, %rbx ;                                               \
        imulq    MAT+8(%rsp), %rbp ;                             \
        imulq    MAT+24(%rsp), %r10 ;                            \
        addq    %r10, %rbp ;                                               \
        movq    %rcx,  MAT(%rsp) ;                               \
        movq    %rax,  MAT+8(%rsp) ;                             \
        movq    %rbx,  MAT+16(%rsp) ;                            \
        movq    %rbp,  MAT+24(%rsp) ;                            \
        movq    %r12, %r8 ;                                                \
        andq    $0x1ffff, %r8 ;                                            \
        shlq    $6, %r8 ;                                                  \
        movabsq $0x40000000000, %rax ;                                     \
        addq    %rax, %r8 ;                                                \
        movq    %r13, %r9 ;                                                \
        andq    $0x1ffff, %r9 ;                                            \
        shlq    $7, %r9 ;                                                  \
        movabsq $0x4000000000000000, %rax ;                                \
        addq    %rax, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movabsq $0x80000000000, %rbx ;                                     \
        addq    %r8, %rbx ;                                                \
        sarq    $44, %rbx ;                                                \
        movabsq $0x100000000000, %r9 ;                                     \
        addq    %r10, %r9 ;                                                \
        sarq    $45, %r9 ;                                                 \
        movl    $0x1000000, %eax ;                                         \
        addq    %r8, %rax ;                                                \
        shlq    $20, %rax ;                                                \
        sarq    $45, %rax ;                                                \
        movl    $0x2000000, %ebp ;                                         \
        addq    %r10, %rbp ;                                               \
        shlq    $19, %rbp ;                                                \
        sarq    $45, %rbp ;                                                \
        movq    %r12, %rcx ;                                               \
        imulq   %rax, %rcx ;                                               \
        movq    %r13, %rdx ;                                               \
        imulq   %rbx, %rdx ;                                               \
        addq    %rdx, %rcx ;                                               \
        imulq   %rbp, %r12 ;                                               \
        imulq   %r9, %r13 ;                                                \
        addq    %r12, %r13 ;                                               \
        sarq    $17, %r13 ;                                                \
        movq    %rcx, %r12 ;                                               \
        sarq    $17, %r12 ;                                                \
        movq     MAT(%rsp), %rcx ;                               \
        imulq   %rax, %rcx ;                                               \
        movq     MAT+16(%rsp), %rdx ;                            \
        imulq   %rbx, %rdx ;                                               \
        addq    %rdx, %rcx ;                                               \
        imulq    MAT+8(%rsp), %rax ;                             \
        imulq    MAT+24(%rsp), %rbx ;                            \
        addq    %rbx, %rax ;                                               \
        movq     MAT(%rsp), %rbx ;                               \
        imulq   %rbp, %rbx ;                                               \
        movq     MAT+16(%rsp), %rdx ;                            \
        imulq   %r9, %rdx ;                                                \
        addq    %rdx, %rbx ;                                               \
        imulq    MAT+8(%rsp), %rbp ;                             \
        imulq    MAT+24(%rsp), %r9 ;                             \
        addq    %r9, %rbp ;                                                \
        movq    %rcx,  MAT(%rsp) ;                               \
        movq    %rax,  MAT+8(%rsp) ;                             \
        movq    %rbx,  MAT+16(%rsp) ;                            \
        movq    %rbp,  MAT+24(%rsp) ;                            \
        movq    %r12, %r8 ;                                                \
        andq    $0xff, %r8 ;                                               \
        shlq    $6, %r8 ;                                                  \
        movl    $0x1000000, %eax ;                                         \
        addq    %rax, %r8 ;                                                \
        movq    %r13, %r10 ;                                               \
        andq    $0xff, %r10 ;                                              \
        shlq    $7, %r10 ;                                                 \
        movabsq $0x800000000, %rax ;                                       \
        addq    %rax, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movq    %r11, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r10, %r9 ;                                                \
        leaq    1(%r11), %rsi ;                                           \
        bzhi    %r10, %r8, %rcx ;                                           \
        negq    %r11;                                                    \
        sarq    $1, %r9 ;                                                  \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %r11, %rsi ;                                               \
        cmovcq  %r9, %r8 ;                                                 \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r9 ;                                                \
        movq    %rsi, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %r9, %r10 ;                                                \
        leaq    1(%rsi), %r11 ;                                           \
        bzhi    %r9, %r8, %rcx ;                                            \
        negq    %rsi;                                                    \
        sarq    $1, %r10 ;                                                 \
        cmpq    %rcx, %rdx ;                                               \
        cmovcq  %rsi, %r11 ;                                               \
        cmovcq  %r10, %r8 ;                                                \
        xorq    %rdx, %rcx ;                                               \
        subq    %rcx, %r10 ;                                               \
        movl    $0x2000000, %ebx ;                                         \
        addq    %r8, %rbx ;                                                \
        sarq    $26, %rbx ;                                                \
        movl    $0x4000000, %r9d ;                                         \
        addq    %r10, %r9 ;                                                \
        sarq    $27, %r9 ;                                                 \
        movl    $0x8000, %eax ;                                            \
        addq    %r8, %rax ;                                                \
        shlq    $38, %rax ;                                                \
        sarq    $54, %rax ;                                                \
        movl    $0x10000, %ebp ;                                           \
        addq    %r10, %rbp ;                                               \
        shlq    $37, %rbp ;                                                \
        sarq    $54, %rbp ;                                                \
        movq     MAT(%rsp), %rcx ;                               \
        imulq   %rax, %rcx ;                                               \
        movq     MAT+16(%rsp), %rdx ;                            \
        imulq   %rbx, %rdx ;                                               \
        addq    %rdx, %rcx ;                                               \
        imulq    MAT+8(%rsp), %rax ;                             \
        imulq    MAT+24(%rsp), %rbx ;                            \
        addq    %rbx, %rax ;                                               \
        movq     MAT(%rsp), %rbx ;                               \
        imulq   %rbp, %rbx ;                                               \
        movq     MAT+16(%rsp), %rdx ;                            \
        imulq   %r9, %rdx ;                                                \
        addq    %rdx, %rbx ;                                               \
        imulq    MAT+8(%rsp), %rbp ;                             \
        imulq    MAT+24(%rsp), %r9 ;                             \
        addq    %r9, %rbp ;                                                \
        leaq    1(%r11,%r11,1), %rsi ;                                       \
        movq    %rcx, %r8 ;                                                \
        movq    %rax, %r10 ;                                               \
        movq    %rbx, %r12 ;                                               \
        movq    %rbp, %r14

S2N_BN_SYMBOL(bignum_inv_p25519):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
#endif

// Save registers and make room for temporaries

        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)

        CFI_DEC_RSP(NSPACE)

// Save the return pointer for the end so we can overwrite %rdi later

        movq    %rdi, res

// Copy the input and the prime into the main f and g variables.
// Make sure x is reduced so that g <= f as assumed in the bound proof.

        xorl    %eax, %eax
        leaq    -19(%rax), %rcx
        notq    %rax
        movq    %rcx, F(%rsp)
        movq    %rax, F+8(%rsp)
        movq    %rax, F+16(%rsp)
        btr     $63, %rax
        movq    %rax, F+24(%rsp)

        movq    (%rsi), %rdx
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %r8
        movq    0x18(%rsi), %r9
        movl    $0x1, %eax
        xorl    %r10d, %r10d
        bts     $0x3f, %r9
        adcq    %r10, %rax
        imulq   $19, %rax, %rax
        addq    %rax, %rdx
        adcq    %r10, %rcx
        adcq    %r10, %r8
        adcq    %r10, %r9
        movl    $0x13, %eax
        cmovbq  %r10, %rax
        subq    %rax, %rdx
        sbbq    %r10, %rcx
        sbbq    %r10, %r8
        sbbq    %r10, %r9
        btr     $0x3f, %r9
        movq    %rdx, G(%rsp)
        movq    %rcx, G+0x8(%rsp)
        movq    %r8, G+0x10(%rsp)
        movq    %r9, G+0x18(%rsp)

// Also maintain weakly reduced < 2*p_25519 vector [u,v] such that
// [f,g] == x * 2^{590-59*i} * [u,v] (mod p_25519)
// starting with [p_25519,x] == x * 2^{590-59*0} * [0,2^-590] (mod p_25519)

        xorl    %eax, %eax
        movq    %rax, U(%rsp)
        movq    %rax, U+8(%rsp)
        movq    %rax, U+16(%rsp)
        movq    %rax, U+24(%rsp)

        movq    $0xa0f99e2375022099, %rax
        movq    %rax, V(%rsp)
        movq    $0xa8c68f3f1d132595, %rax
        movq    %rax, V+8(%rsp)
        movq    $0x6c6c893805ac5242, %rax
        movq    %rax, V+16(%rsp)
        movq    $0x276508b241770615, %rax
        movq    %rax, V+24(%rsp)

// Start of main loop. We jump into the middle so that the divstep
// portion is common to the special tenth iteration after a uniform
// first 9.

        movq    $10, i
        movq    $1, d
        jmp     Lbignum_inv_p25519_midloop

Lbignum_inv_p25519_loop:

// Separate out the matrix into sign-magnitude pairs

        movq    %r8, %r9
        sarq    $63, %r9
        xorq    %r9, %r8
        subq    %r9, %r8

        movq    %r10, %r11
        sarq    $63, %r11
        xorq    %r11, %r10
        subq    %r11, %r10

        movq    %r12, %r13
        sarq    $63, %r13
        xorq    %r13, %r12
        subq    %r13, %r12

        movq    %r14, %r15
        sarq    $63, %r15
        xorq    %r15, %r14
        subq    %r15, %r14

// Adjust the initial values to allow for complement instead of negation
// This initial offset is the same for [f,g] and [u,v] compositions.
// Save it in temporary storage for the [u,v] part and do [f,g] first.

        movq    %r8, %rax
        andq    %r9, %rax
        movq    %r10, %rdi
        andq    %r11, %rdi
        addq    %rax, %rdi
        movq    %rdi, tmp

        movq    %r12, %rax
        andq    %r13, %rax
        movq    %r14, %rsi
        andq    %r15, %rsi
        addq    %rax, %rsi
        movq    %rsi, tmp2

// Now the computation of the updated f and g values. This maintains a
// 2-word carry between stages so we can conveniently insert the shift
// right by 59 before storing back, and not overwrite digits we need
// again of the old f and g values.
//
// Digit 0 of [f,g]

        xorl    %ebx, %ebx
        movq    F(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    G(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rdi
        adcq    %rdx, %rbx

        xorl    %ebp, %ebp
        movq    F(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    G(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp

// Digit 1 of [f,g]

        xorl    %ecx, %ecx
        movq    F+N(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    G+N(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        shrdq   $59, %rbx, %rdi
        movq    %rdi, F(%rsp)

        xorl    %edi, %edi
        movq    F+N(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        movq    G+N(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        shrdq   $59, %rbp, %rsi
        movq    %rsi, G(%rsp)

// Digit 2 of [f,g]

        xorl    %esi, %esi
        movq    F+2*N(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        movq    G+2*N(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        shrdq   $59, %rcx, %rbx
        movq    %rbx, F+N(%rsp)

        xorl    %ebx, %ebx
        movq    F+2*N(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    G+2*N(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        shrdq   $59, %rdi, %rbp
        movq    %rbp, G+N(%rsp)

// Digits 3 and 4 of [f,g]

        movq    F+3*N(%rsp), %rax
        xorq    %r9, %rax
        movq    %rax, %rbp
        sarq    $63, %rbp
        andq    %r8, %rbp
        negq    %rbp
        mulq    %r8
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    G+3*N(%rsp), %rax
        xorq    %r11, %rax
        movq    %rax, %rdx
        sarq    $63, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rbp
        mulq    %r10
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        shrdq   $59, %rsi, %rcx
        movq    %rcx, F+2*N(%rsp)
        shrdq   $59, %rbp, %rsi

        movq    F+3*N(%rsp), %rax
        movq    %rsi, F+3*N(%rsp)

        xorq    %r13, %rax
        movq    %rax, %rsi
        sarq    $63, %rsi
        andq    %r12, %rsi
        negq    %rsi
        mulq    %r12
        addq    %rax, %rbx
        adcq    %rdx, %rsi
        movq    G+3*N(%rsp), %rax
        xorq    %r15, %rax
        movq    %rax, %rdx
        sarq    $63, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rsi
        mulq    %r14
        addq    %rax, %rbx
        adcq    %rdx, %rsi
        shrdq   $59, %rbx, %rdi
        movq    %rdi, G+2*N(%rsp)
        shrdq   $59, %rsi, %rbx
        movq    %rbx, G+3*N(%rsp)

// Get the initial carries back from storage and do the [u,v] accumulation

        movq    tmp, %rbx
        movq    tmp2, %rbp

// Digit 0 of [u,v]

        xorl    %ecx, %ecx
        movq    U(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    V(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx

        xorl    %esi, %esi
        movq    U(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, U(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    V(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, V(%rsp)

// Digit 1 of [u,v]

        xorl    %ebx, %ebx
        movq    U+N(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    V+N(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rbx

        xorl    %ebp, %ebp
        movq    U+N(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rcx, U+N(%rsp)
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    V+N(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, V+N(%rsp)

// Digit 2 of [u,v]

        xorl    %ecx, %ecx
        movq    U+2*N(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    V+2*N(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx

        xorl    %esi, %esi
        movq    U+2*N(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, U+2*N(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    V+2*N(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, V+2*N(%rsp)

// Digits 3 and 4 of u (top is unsigned)

        movq    U+3*N(%rsp), %rax
        xorq    %r9, %rax
        movq    %r9, %rbx
        andq    %r8, %rbx
        negq    %rbx
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    V+3*N(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rbx
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rbx, %rdx

// Modular reduction of u

        movq    %rdx, %rbx
        shldq   $1, %rcx, %rdx
        sarq    $63, %rbx
        addq    %rbx, %rdx
        movl    $19, %eax
        imulq   %rdx
        movq    U(%rsp), %r8
        addq    %rax, %r8
        movq    %r8, U(%rsp)
        movq    U+N(%rsp), %r8
        adcq    %rdx, %r8
        movq    %r8, U+N(%rsp)
        movq    U+2*N(%rsp), %r8
        adcq    %rbx, %r8
        movq    %r8, U+2*N(%rsp)
        adcq    %rbx, %rcx
        shlq    $63, %rax
        addq    %rax, %rcx

// Preload for last use of old u digit 3

        movq    U+3*N(%rsp), %rax
        movq    %rcx, U+3*N(%rsp)

// Digits 3 and 4 of v (top is unsigned)

        xorq    %r13, %rax
        movq    %r13, %rcx
        andq    %r12, %rcx
        negq    %rcx
        mulq    %r12
        addq    %rax, %rsi
        adcq    %rdx, %rcx
        movq    V+3*N(%rsp), %rax
        xorq    %r15, %rax
        movq    %r15, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rcx
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rcx, %rdx

// Modular reduction of v

        movq    %rdx, %rcx
        shldq   $1, %rsi, %rdx
        sarq    $63, %rcx
        movl    $19, %eax
        addq    %rcx, %rdx
        imulq   %rdx
        movq    V(%rsp), %r8
        addq    %rax, %r8
        movq    %r8, V(%rsp)
        movq    V+N(%rsp), %r8
        adcq    %rdx, %r8
        movq    %r8, V+N(%rsp)
        movq    V+2*N(%rsp), %r8
        adcq    %rcx, %r8
        movq    %r8, V+2*N(%rsp)
        adcq    %rcx, %rsi
        shlq    $63, %rax
        addq    %rax, %rsi
        movq    %rsi, V+3*N(%rsp)

Lbignum_inv_p25519_midloop:

        divstep59(d,ff,gg)
        movq    %rsi, d

// Next iteration

        decq    i
        jnz     Lbignum_inv_p25519_loop

// The 10th and last iteration does not need anything except the
// u value and the sign of f; the latter can be obtained from the
// lowest word of f. So it's done differently from the main loop.
// Find the sign of the new f. For this we just need one digit
// since we know (for in-scope cases) that f is either +1 or -1.
// We don't explicitly shift right by 59 either, but looking at
// bit 63 (or any bit >= 60) of the unshifted result is enough
// to distinguish -1 from +1; this is then made into a mask.

        movq    F(%rsp), %rax
        movq    G(%rsp), %rcx
        imulq   %r8, %rax
        imulq   %r10, %rcx
        addq    %rcx, %rax
        sarq    $63, %rax

// Now separate out the matrix into sign-magnitude pairs
// and adjust each one based on the sign of f.
//
// Note that at this point we expect |f|=1 and we got its
// sign above, so then since [f,0] == x * [u,v] (mod p_25519)
// we want to flip the sign of u according to that of f.

        movq    %r8, %r9
        sarq    $63, %r9
        xorq    %r9, %r8
        subq    %r9, %r8
        xorq    %rax, %r9

        movq    %r10, %r11
        sarq    $63, %r11
        xorq    %r11, %r10
        subq    %r11, %r10
        xorq    %rax, %r11

        movq    %r12, %r13
        sarq    $63, %r13
        xorq    %r13, %r12
        subq    %r13, %r12
        xorq    %rax, %r13

        movq    %r14, %r15
        sarq    $63, %r15
        xorq    %r15, %r14
        subq    %r15, %r14
        xorq    %rax, %r15

// Adjust the initial value to allow for complement instead of negation

        movq    %r8, %rax
        andq    %r9, %rax
        movq    %r10, %r12
        andq    %r11, %r12
        addq    %rax, %r12

// Digit 0 of [u]

        xorl    %r13d, %r13d
        movq    U(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    V(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r12
        adcq    %rdx, %r13

// Digit 1 of [u]

        xorl    %r14d, %r14d
        movq    U+N(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r13
        adcq    %rdx, %r14
        movq    V+N(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r13
        adcq    %rdx, %r14

// Digit 2 of [u]

        xorl    %r15d, %r15d
        movq    U+2*N(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r14
        adcq    %rdx, %r15
        movq    V+2*N(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r14
        adcq    %rdx, %r15

// Digits 3 and 4 of u (top is unsigned)

        movq    U+3*N(%rsp), %rax
        xorq    %r9, %rax
        andq    %r8, %r9
        negq    %r9
        mulq    %r8
        addq    %rax, %r15
        adcq    %rdx, %r9
        movq    V+3*N(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %r9
        mulq    %r10
        addq    %rax, %r15
        adcq    %rdx, %r9

// Modular reduction of u, this time strictly 2^255-19.

        movq    %r9, %rax
        shldq   $1, %r15, %rax
        sarq    $63, %r9
        movl    $19, %ebx
        leaq    1(%rax,%r9,1), %rax
        imulq   %rbx
        xorl    %ebp, %ebp
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r9, %r14
        adcq    %r9, %r15
        shlq    $63, %rax
        addq    %rax, %r15
        cmovns  %rbp, %rbx
        subq    %rbx, %r12
        sbbq    %rbp, %r13
        sbbq    %rbp, %r14
        sbbq    %rbp, %r15
        btr     $0x3f, %r15

// Store it back to the final output

        movq    res, %rdi
        movq    %r12, (%rdi)
        movq    %r13, N(%rdi)
        movq    %r14, 2*N(%rdi)
        movq    %r15, 3*N(%rdi)

// Restore stack and registers

        CFI_INC_RSP(NSPACE)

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

S2N_BN_SIZE_DIRECTIVE(bignum_inv_p25519)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
