// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Modular inverse modulo p_448 = 2^448 - 2^224 - 1
// Input x[7]; output z[7]
//
// extern void bignum_inv_p448(uint64_t z[static 7],const uint64_t x[static 7]);
//
// If the 7-digit input x is coprime to p_448, i.e. is not divisible
// by it, returns z < p_448 such that x * z == 1 (mod p_448). Note that
// x does not need to be reduced modulo p_448, but the output always is.
// If the input is divisible (i.e. is 0 or p_448), then there can be no
// modular inverse and z = 0 is returned.
//
// This version uses the BMI2 instruction BZHI. The function
// bignum_inv_p448_alt does the same without BMI2 or ADX.
//
// Standard x86-64 ABI: RDI = z, RSI = x
// Microsoft x64 ABI:   RCX = z, RDX = x
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_inv_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_inv_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_inv_p448)
        .text
        .balign 32

// Size in bytes of a 64-bit word

#define N 8

// Pointer-offset pairs for temporaries on stack
// The u and v variables are 7 words each as expected, but the f and g
// variables are 8 words each -- they need to have at least one extra
// word for a sign word. The u and v variables also have an extra 8th
// word, used for the unreduced intermediate value in the update.

#define f 0(%rsp)
#define g (8*N)(%rsp)
#define u (16*N)(%rsp)
#define v (24*N)(%rsp)
#define tmp  (32*N)(%rsp)
#define tmp2  (33*N)(%rsp)
#define i  (34*N)(%rsp)
#define d  (35*N)(%rsp)

#define mat (36*N)(%rsp)

// Backup for the input pointer

#define res  (40*N)(%rsp)

// Total size to reserve on the stack

#define NSPACE 42*N

// Syntactic variants to make x86_att version simpler to generate

#define F 0
#define G (8*N)
#define U (16*N)
#define V (24*N)
#define MAT (36*N)

#define ff  (%rsp)
#define gg  (8*N)(%rsp)

// ---------------------------------------------------------------------------
// Core signed Montgomery reduction macro from P[7..0] to P[6..0]. The input
// is a signed 8-word t with |t| <= 2^508, the output a 7-word unsigned r'
// with 2^64 * r' == t (mod p_448). Since p_448 == -1 (mod 2^64) the
// Montgomery multiplier is just w = t mod 2^64, and we get
// r = (t + w * p_448) / 2^64 = (t div 2^64) + w * (2^384 - 2^160) with
// -2^444 <= r < 2^448 + 2^444. Hence h = r div 2^448 is in {-1,0,1}
// and the final r' = r - h * p_448 satisfies 0 <= r' < 2^448.
// ---------------------------------------------------------------------------

#define amontred(P)                                                     \
/* Load the top 7 words of t and sign-extend to 8 words using %rcx */    \
        movq    N+P, %r8 ;                                              \
        movq    2*N+P, %r9 ;                                            \
        movq    3*N+P, %r10 ;                                           \
        movq    4*N+P, %r11 ;                                           \
        movq    5*N+P, %r12 ;                                           \
        movq    6*N+P, %r13 ;                                           \
        movq    7*N+P, %r14 ;                                           \
        movq    %r14, %rcx ;                                               \
        sarq    $63, %rcx ;                                                \
/* Subtract w * 2^160 and add w * 2^384, where w = [P] */               \
        movq    P, %rbx ;                                               \
        movq    %rbx, %rax ;                                               \
        shlq    $32, %rax ;                                                \
        movq    %rbx, %rdx ;                                               \
        shrq    $32, %rdx ;                                                \
        subq    %rax, %r10 ;                                               \
        sbbq    %rdx, %r11 ;                                               \
        sbbq    $0, %r12 ;                                                 \
        sbbq    $0, %r13 ;                                                 \
        sbbq    $0, %r14 ;                                                 \
        sbbq    $0, %rcx ;                                                 \
        addq    %rbx, %r14 ;                                               \
        adcq    $0, %rcx ;                                                 \
/* Now [%rcx;%r14;...;%r8] = r and %rcx = h, so subtract h * p_448, */      \
/* i.e. add h * (2^224 + 1) sign-extended to 448 bits.          */      \
        movq    %rcx, %rdx ;                                               \
        sarq    $63, %rdx ;                                                \
        movq    %rcx, %rax ;                                               \
        shlq    $32, %rax ;                                                \
        addq    %rdx, %rax ;                                               \
        addq    %rcx, %r8 ;                                                \
        movq    %r8, P ;                                                \
        adcq    %rdx, %r9 ;                                                \
        movq    %r9, N+P ;                                              \
        adcq    %rdx, %r10 ;                                               \
        movq    %r10, 2*N+P ;                                           \
        adcq    %rax, %r11 ;                                               \
        movq    %r11, 3*N+P ;                                           \
        adcq    %rdx, %r12 ;                                               \
        movq    %r12, 4*N+P ;                                           \
        adcq    %rdx, %r13 ;                                               \
        movq    %r13, 5*N+P ;                                           \
        adcq    %rdx, %r14 ;                                               \
        movq    %r14, 6*N+P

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

S2N_BN_SYMBOL(bignum_inv_p448):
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

// Copy the constant p_448 into f including the 8th zero digit

        xorl    %ebp, %ebp
        leaq    -1(%rbp), %rax
        movq    %rax, F(%rsp)
        movq    %rax, F+N(%rsp)
        movq    %rax, F+2*N(%rsp)
        movq    $0xfffffffeffffffff, %rbx
        movq    %rbx, F+3*N(%rsp)
        movq    %rax, F+4*N(%rsp)
        movq    %rax, F+5*N(%rsp)
        movq    %rax, F+6*N(%rsp)
        movq    %rbp, F+7*N(%rsp)

// Copy input but to g, reduced mod p_448 so that g <= f as assumed
// in the divstep bound proof.

        movq    (%rsi), %r8
        subq    %rax, %r8
        movq    N(%rsi), %r9
        sbbq    %rax, %r9
        movq    2*N(%rsi), %r10
        sbbq    %rax, %r10
        movq    3*N(%rsi), %r11
        sbbq    %rbx, %r11
        movq    4*N(%rsi), %r12
        sbbq    %rax, %r12
        movq    5*N(%rsi), %r13
        sbbq    %rax, %r13
        movq    6*N(%rsi), %r14
        sbbq    %rax, %r14

        cmovcq  (%rsi), %r8
        cmovcq  N(%rsi), %r9
        cmovcq  2*N(%rsi), %r10
        cmovcq  3*N(%rsi), %r11
        cmovcq  4*N(%rsi), %r12
        cmovcq  5*N(%rsi), %r13
        cmovcq  6*N(%rsi), %r14

        movq    %r8, G(%rsp)
        movq    %r9, G+N(%rsp)
        movq    %r10, G+2*N(%rsp)
        movq    %r11, G+3*N(%rsp)
        movq    %r12, G+4*N(%rsp)
        movq    %r13, G+5*N(%rsp)
        movq    %r14, G+6*N(%rsp)
        movq    %rbp, G+7*N(%rsp)

// Also maintain reduced < 2^448 vector [u,v] such that
// [f,g] == x * 2^{5*i-90} * [u,v] (mod p_448)
// starting with [p_448,x] == x * 2^{5*0-90} * [0,2^90] (mod p_448)
// The weird-looking 5*i modifications come in because we are doing
// 64-bit word-sized Montgomery reductions at each stage, which is
// 5 bits more than the 59-bit requirement to keep things stable.
//
// Based on the standard divstep bound, for inputs <= 2^b we need at least
// n >= (9437 * b + 1) / 4096. Since b is 448, that means 1033 iterations.
// Since we package divstep in multiples of 59 bits, we do 18 blocks of 59
// making *1062* total.

        xorl    %eax, %eax
        movq    %rax, U(%rsp)
        movq    %rax, U+N(%rsp)
        movq    %rax, U+2*N(%rsp)
        movq    %rax, U+3*N(%rsp)
        movq    %rax, U+4*N(%rsp)
        movq    %rax, U+5*N(%rsp)
        movq    %rax, U+6*N(%rsp)

        movl    $0x4000000, %ecx
        movq    %rax, V(%rsp)
        movq    %rcx, V+N(%rsp)
        movq    %rax, V+2*N(%rsp)
        movq    %rax, V+3*N(%rsp)
        movq    %rax, V+4*N(%rsp)
        movq    %rax, V+5*N(%rsp)
        movq    %rax, V+6*N(%rsp)

// Start of main loop. We jump into the middle so that the divstep
// portion is common to the special eighteenth iteration after a uniform
// first 17.

        movq    $18, i
        movq    $1, d
        jmp     Lbignum_inv_p448_midloop

Lbignum_inv_p448_loop:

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

// Digit 3 of [f,g]

        xorl    %ebp, %ebp
        movq    F+3*N(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    G+3*N(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        shrdq   $59, %rsi, %rcx
        movq    %rcx, F+2*N(%rsp)

        xorl    %ecx, %ecx
        movq    F+3*N(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    G+3*N(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        shrdq   $59, %rbx, %rdi
        movq    %rdi, G+2*N(%rsp)

// Digit 4 of [f,g]

        xorl    %edi, %edi
        movq    F+4*N(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        movq    G+4*N(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        shrdq   $59, %rbp, %rsi
        movq    %rsi, F+3*N(%rsp)

        xorl    %esi, %esi
        movq    F+4*N(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        movq    G+4*N(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        shrdq   $59, %rcx, %rbx
        movq    %rbx, G+3*N(%rsp)

// Digit 5 of [f,g]

        xorl    %ebx, %ebx
        movq    F+5*N(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    G+5*N(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        shrdq   $59, %rdi, %rbp
        movq    %rbp, F+4*N(%rsp)

        xorl    %ebp, %ebp
        movq    F+5*N(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    G+5*N(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        shrdq   $59, %rsi, %rcx
        movq    %rcx, G+4*N(%rsp)

// Digits 6 and 7 of [f,g]

        movq    F+6*N(%rsp), %rax
        xorq    %r9, %rax
        movq    F+7*N(%rsp), %rcx
        xorq    %r9, %rcx
        andq    %r8, %rcx
        negq    %rcx
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    G+6*N(%rsp), %rax
        xorq    %r11, %rax
        movq    G+7*N(%rsp), %rdx
        xorq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rcx
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        shrdq   $59, %rbx, %rdi
        movq    %rdi, F+5*N(%rsp)
        shrdq   $59, %rcx, %rbx
        sarq    $59, %rcx

        movq    F+6*N(%rsp), %rax
        movq    %rbx, F+6*N(%rsp)

        movq    F+7*N(%rsp), %rbx
        movq    %rcx, F+7*N(%rsp)

        xorq    %r13, %rax
        xorq    %r13, %rbx
        andq    %r12, %rbx
        negq    %rbx
        mulq    %r12
        addq    %rax, %rbp
        adcq    %rdx, %rbx
        movq    G+6*N(%rsp), %rax
        xorq    %r15, %rax
        movq    G+7*N(%rsp), %rdx
        xorq    %r15, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rbx
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rbx
        shrdq   $59, %rbp, %rsi
        movq    %rsi, G+5*N(%rsp)
        shrdq   $59, %rbx, %rbp
        movq    %rbp, G+6*N(%rsp)
        sarq    $59, %rbx
        movq    %rbx, G+7*N(%rsp)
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

// Digit 3 of [u,v]

        xorl    %ebx, %ebx
        movq    U+3*N(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    V+3*N(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rbx

        xorl    %ebp, %ebp
        movq    U+3*N(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rcx, U+3*N(%rsp)
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    V+3*N(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, V+3*N(%rsp)

// Digit 4 of [u,v]

        xorl    %ecx, %ecx
        movq    U+4*N(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    V+4*N(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx

        xorl    %esi, %esi
        movq    U+4*N(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, U+4*N(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    V+4*N(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, V+4*N(%rsp)

// Digit 5 of [u,v]

        xorl    %ebx, %ebx
        movq    U+5*N(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    V+5*N(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rbx

        xorl    %ebp, %ebp
        movq    U+5*N(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rcx, U+5*N(%rsp)
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    V+5*N(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, V+5*N(%rsp)

// Digits 6 and 7 of u (top is unsigned)

        movq    U+6*N(%rsp), %rax
        xorq    %r9, %rax
        movq    %r9, %rcx
        andq    %r8, %rcx
        negq    %rcx
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    V+6*N(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rcx
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rcx, %rdx

// Preload for last use of old u digit 6

        movq    U+6*N(%rsp), %rax
        movq    %rbx, U+6*N(%rsp)
        movq    %rdx, U+7*N(%rsp)

// Digits 6 and 7 of v (top is unsigned)

        xorq    %r13, %rax
        movq    %r13, %rbx
        andq    %r12, %rbx
        negq    %rbx
        mulq    %r12
        addq    %rax, %rbp
        adcq    %rdx, %rbx
        movq    V+6*N(%rsp), %rax
        xorq    %r15, %rax
        movq    %r15, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rbx
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rbx, %rdx
        movq    %rbp, V+6*N(%rsp)
        movq    %rdx, V+7*N(%rsp)
// Montgomery reduction of u

        amontred(u)

// Montgomery reduction of v

        amontred(v)

Lbignum_inv_p448_midloop:

        divstep59(d,ff,gg)
        movq    %rsi, d

// Next iteration

        decq    i
        jnz     Lbignum_inv_p448_loop

// The 18th and last iteration does not need anything except the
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
// sign above, so then since [f,0] == x * [u,v] (mod p_448)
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
        movq    %r12, U(%rsp)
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
        movq    %r13, U+N(%rsp)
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
        movq    %r14, U+2*N(%rsp)
        adcq    %rdx, %r15

// Digit 3 of [u]

        xorl    %r14d, %r14d
        movq    U+3*N(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r15
        adcq    %rdx, %r14
        movq    V+3*N(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r15
        movq    %r15, U+3*N(%rsp)
        adcq    %rdx, %r14

// Digit 4 of [u]

        xorl    %r15d, %r15d
        movq    U+4*N(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r14
        adcq    %rdx, %r15
        movq    V+4*N(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r14
        movq    %r14, U+4*N(%rsp)
        adcq    %rdx, %r15

// Digit 5 of [u]

        xorl    %r14d, %r14d
        movq    U+5*N(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r15
        adcq    %rdx, %r14
        movq    V+5*N(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r15
        movq    %r15, U+5*N(%rsp)
        adcq    %rdx, %r14

// Digits 6 and 7 of u (top is unsigned)

        movq    U+6*N(%rsp), %rax
        xorq    %r9, %rax
        andq    %r8, %r9
        negq    %r9
        mulq    %r8
        addq    %rax, %r14
        adcq    %rdx, %r9
        movq    V+6*N(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %r9
        mulq    %r10
        addq    %rax, %r14
        movq    %r14, U+6*N(%rsp)
        adcq    %rdx, %r9
        movq    %r9, U+7*N(%rsp)
// Montgomery reduce u

        amontred(u)

// Perform final strict reduction mod p_448 and copy to output

        xorl    %ebp, %ebp
        leaq    -1(%rbp), %rax
        movq    $0xfffffffeffffffff, %rbx

        movq    U(%rsp), %r8
        subq    %rax, %r8
        movq    U+N(%rsp), %r9
        sbbq    %rax, %r9
        movq    U+2*N(%rsp), %r10
        sbbq    %rax, %r10
        movq    U+3*N(%rsp), %r11
        sbbq    %rbx, %r11
        movq    U+4*N(%rsp), %r12
        sbbq    %rax, %r12
        movq    U+5*N(%rsp), %r13
        sbbq    %rax, %r13
        movq    U+6*N(%rsp), %r14
        sbbq    %rax, %r14

        cmovcq  U(%rsp), %r8
        cmovcq  U+N(%rsp), %r9
        cmovcq  U+2*N(%rsp), %r10
        cmovcq  U+3*N(%rsp), %r11
        cmovcq  U+4*N(%rsp), %r12
        cmovcq  U+5*N(%rsp), %r13
        cmovcq  U+6*N(%rsp), %r14

        movq    res, %rdi
        movq    %r8, (%rdi)
        movq    %r9, N(%rdi)
        movq    %r10, 2*N(%rdi)
        movq    %r11, 3*N(%rdi)
        movq    %r12, 4*N(%rdi)
        movq    %r13, 5*N(%rdi)
        movq    %r14, 6*N(%rdi)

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

S2N_BN_SIZE_DIRECTIVE(bignum_inv_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
