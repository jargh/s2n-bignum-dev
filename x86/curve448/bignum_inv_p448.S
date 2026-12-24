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
#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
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

#define f rsp+0
#define g rsp+(8*N)
#define u rsp+(16*N)
#define v rsp+(24*N)
#define tmp QWORD PTR [rsp+(32*N)]
#define tmp2 QWORD PTR [rsp+(33*N)]
#define i QWORD PTR [rsp+(34*N)]
#define d QWORD PTR [rsp+(35*N)]

#define mat rsp+(36*N)

// Backup for the input pointer

#define res QWORD PTR [rsp+(40*N)]

// Total size to reserve on the stack

#define NSPACE 42*N

// Syntactic variants to make x86_att version simpler to generate

#define F 0
#define G (8*N)
#define U (16*N)
#define V (24*N)
#define MAT (36*N)

#define ff QWORD PTR [rsp]
#define gg QWORD PTR [rsp+(8*N)]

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
/* Load the top 7 words of t and sign-extend to 8 words using rcx */    \
        mov     r8, [P+N];                                              \
        mov     r9, [P+2*N];                                            \
        mov     r10, [P+3*N];                                           \
        mov     r11, [P+4*N];                                           \
        mov     r12, [P+5*N];                                           \
        mov     r13, [P+6*N];                                           \
        mov     r14, [P+7*N];                                           \
        mov     rcx, r14;                                               \
        sar     rcx, 63;                                                \
/* Subtract w * 2^160 and add w * 2^384, where w = [P] */               \
        mov     rbx, [P];                                               \
        mov     rax, rbx;                                               \
        shl     rax, 32;                                                \
        mov     rdx, rbx;                                               \
        shr     rdx, 32;                                                \
        sub     r10, rax;                                               \
        sbb     r11, rdx;                                               \
        sbb     r12, 0;                                                 \
        sbb     r13, 0;                                                 \
        sbb     r14, 0;                                                 \
        sbb     rcx, 0;                                                 \
        add     r14, rbx;                                               \
        adc     rcx, 0;                                                 \
/* Now [rcx;r14;...;r8] = r and rcx = h, so subtract h * p_448, */      \
/* i.e. add h * (2^224 + 1) sign-extended to 448 bits.          */      \
        mov     rdx, rcx;                                               \
        sar     rdx, 63;                                                \
        mov     rax, rcx;                                               \
        shl     rax, 32;                                                \
        add     rax, rdx;                                               \
        add     r8, rcx;                                                \
        mov     [P], r8;                                                \
        adc     r9, rdx;                                                \
        mov     [P+N], r9;                                              \
        adc     r10, rdx;                                               \
        mov     [P+2*N], r10;                                           \
        adc     r11, rax;                                               \
        mov     [P+3*N], r11;                                           \
        adc     r12, rdx;                                               \
        mov     [P+4*N], r12;                                           \
        adc     r13, rdx;                                               \
        mov     [P+5*N], r13;                                           \
        adc     r14, rdx;                                               \
        mov     [P+6*N], r14

// The divstep59(din,fin,gin) macro has the same code as the s2n-bignum
// word_divstep59, but reads d, f and g from the memory operands din, fin
// and gin, accumulates the matrix at [rsp+MAT], and returns the new d in
// rsi and the final matrix as
//
// [ r8   r10]
// [ r12  r14]
//
// but negated (which doesn't matter): the matrix of the first batch is
// negated before it is stored. All other registers and the 32 bytes at
// [rsp+MAT] are used as scratch.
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
// with fuv in r8, t in rcx and z in rdx, grs and h alternating between r9
// and r10 and c and n between rsi and r11; f and g are kept in r12 and r13.

#define divstep59(din,fin,gin)                                          \
        mov     rsi, din;                                               \
        mov     r12, fin;                                               \
        mov     r13, gin;                                               \
        sar     rsi, 1;                                                 \
        mov     r8, r12;                                                \
        and     r8, 0x1ffff;                                            \
        shl     r8, 6;                                                  \
        movabs  rax, 0x40000000000;                                     \
        add     r8, rax;                                                \
        mov     r9, r13;                                                \
        and     r9, 0x1ffff;                                            \
        shl     r9, 7;                                                  \
        movabs  rax, 0x4000000000000000;                                \
        add     r9, rax;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        movabs  rbx, 0x80000000000;                                     \
        add     rbx, r8;                                                \
        sar     rbx, 44;                                                \
        movabs  r9, 0x100000000000;                                     \
        add     r9, r10;                                                \
        sar     r9, 45;                                                 \
        mov     eax, 0x1000000;                                         \
        add     rax, r8;                                                \
        shl     rax, 20;                                                \
        sar     rax, 45;                                                \
        mov     ebp, 0x2000000;                                         \
        add     rbp, r10;                                               \
        shl     rbp, 19;                                                \
        sar     rbp, 45;                                                \
        mov     rcx, r12;                                               \
        imul    rcx, rax;                                               \
        mov     rdx, r13;                                               \
        imul    rdx, rbx;                                               \
        add     rcx, rdx;                                               \
        imul    r12, rbp;                                               \
        imul    r13, r9;                                                \
        add     r13, r12;                                               \
        sar     r13, 17;                                                \
        mov     r12, rcx;                                               \
        sar     r12, 17;                                                \
        neg     rax;                                                    \
        neg     rbx;                                                    \
        neg     rbp;                                                    \
        neg     r9;                                                     \
        mov     QWORD PTR [rsp+MAT], rax;                               \
        mov     QWORD PTR [rsp+MAT+8], rbx;                             \
        mov     QWORD PTR [rsp+MAT+16], rbp;                            \
        mov     QWORD PTR [rsp+MAT+24], r9;                             \
        mov     r8, r12;                                                \
        and     r8, 0x1ffff;                                            \
        shl     r8, 6;                                                  \
        movabs  rax, 0x40000000000;                                     \
        add     r8, rax;                                                \
        mov     r10, r13;                                               \
        and     r10, 0x1ffff;                                           \
        shl     r10, 7;                                                 \
        movabs  rax, 0x4000000000000000;                                \
        add     r10, rax;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        movabs  rbx, 0x80000000000;                                     \
        add     rbx, r8;                                                \
        sar     rbx, 44;                                                \
        movabs  r10, 0x100000000000;                                    \
        add     r10, r9;                                                \
        sar     r10, 45;                                                \
        mov     eax, 0x1000000;                                         \
        add     rax, r8;                                                \
        shl     rax, 20;                                                \
        sar     rax, 45;                                                \
        mov     ebp, 0x2000000;                                         \
        add     rbp, r9;                                                \
        shl     rbp, 19;                                                \
        sar     rbp, 45;                                                \
        mov     rcx, r12;                                               \
        imul    rcx, rax;                                               \
        mov     rdx, r13;                                               \
        imul    rdx, rbx;                                               \
        add     rcx, rdx;                                               \
        imul    r12, rbp;                                               \
        imul    r13, r10;                                               \
        add     r13, r12;                                               \
        sar     r13, 17;                                                \
        mov     r12, rcx;                                               \
        sar     r12, 17;                                                \
        mov     rcx, QWORD PTR [rsp+MAT];                               \
        imul    rcx, rax;                                               \
        mov     rdx, QWORD PTR [rsp+MAT+16];                            \
        imul    rdx, rbx;                                               \
        add     rcx, rdx;                                               \
        imul    rax, QWORD PTR [rsp+MAT+8];                             \
        imul    rbx, QWORD PTR [rsp+MAT+24];                            \
        add     rax, rbx;                                               \
        mov     rbx, QWORD PTR [rsp+MAT];                               \
        imul    rbx, rbp;                                               \
        mov     rdx, QWORD PTR [rsp+MAT+16];                            \
        imul    rdx, r10;                                               \
        add     rbx, rdx;                                               \
        imul    rbp, QWORD PTR [rsp+MAT+8];                             \
        imul    r10, QWORD PTR [rsp+MAT+24];                            \
        add     rbp, r10;                                               \
        mov     QWORD PTR [rsp+MAT], rcx;                               \
        mov     QWORD PTR [rsp+MAT+8], rax;                             \
        mov     QWORD PTR [rsp+MAT+16], rbx;                            \
        mov     QWORD PTR [rsp+MAT+24], rbp;                            \
        mov     r8, r12;                                                \
        and     r8, 0x1ffff;                                            \
        shl     r8, 6;                                                  \
        movabs  rax, 0x40000000000;                                     \
        add     r8, rax;                                                \
        mov     r9, r13;                                                \
        and     r9, 0x1ffff;                                            \
        shl     r9, 7;                                                  \
        movabs  rax, 0x4000000000000000;                                \
        add     r9, rax;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        movabs  rbx, 0x80000000000;                                     \
        add     rbx, r8;                                                \
        sar     rbx, 44;                                                \
        movabs  r9, 0x100000000000;                                     \
        add     r9, r10;                                                \
        sar     r9, 45;                                                 \
        mov     eax, 0x1000000;                                         \
        add     rax, r8;                                                \
        shl     rax, 20;                                                \
        sar     rax, 45;                                                \
        mov     ebp, 0x2000000;                                         \
        add     rbp, r10;                                               \
        shl     rbp, 19;                                                \
        sar     rbp, 45;                                                \
        mov     rcx, r12;                                               \
        imul    rcx, rax;                                               \
        mov     rdx, r13;                                               \
        imul    rdx, rbx;                                               \
        add     rcx, rdx;                                               \
        imul    r12, rbp;                                               \
        imul    r13, r9;                                                \
        add     r13, r12;                                               \
        sar     r13, 17;                                                \
        mov     r12, rcx;                                               \
        sar     r12, 17;                                                \
        mov     rcx, QWORD PTR [rsp+MAT];                               \
        imul    rcx, rax;                                               \
        mov     rdx, QWORD PTR [rsp+MAT+16];                            \
        imul    rdx, rbx;                                               \
        add     rcx, rdx;                                               \
        imul    rax, QWORD PTR [rsp+MAT+8];                             \
        imul    rbx, QWORD PTR [rsp+MAT+24];                            \
        add     rax, rbx;                                               \
        mov     rbx, QWORD PTR [rsp+MAT];                               \
        imul    rbx, rbp;                                               \
        mov     rdx, QWORD PTR [rsp+MAT+16];                            \
        imul    rdx, r9;                                                \
        add     rbx, rdx;                                               \
        imul    rbp, QWORD PTR [rsp+MAT+8];                             \
        imul    r9, QWORD PTR [rsp+MAT+24];                             \
        add     rbp, r9;                                                \
        mov     QWORD PTR [rsp+MAT], rcx;                               \
        mov     QWORD PTR [rsp+MAT+8], rax;                             \
        mov     QWORD PTR [rsp+MAT+16], rbx;                            \
        mov     QWORD PTR [rsp+MAT+24], rbp;                            \
        mov     r8, r12;                                                \
        and     r8, 0xff;                                               \
        shl     r8, 6;                                                  \
        mov     eax, 0x1000000;                                         \
        add     r8, rax;                                                \
        mov     r10, r13;                                               \
        and     r10, 0xff;                                              \
        shl     r10, 7;                                                 \
        movabs  rax, 0x800000000;                                       \
        add     r10, rax;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     rdx, r11;                                               \
        sar     rdx, 63;                                                \
        mov     r9, r10;                                                \
        lea     rsi, [r11+1];                                           \
        bzhi    rcx, r8, r10;                                           \
        neg     r11;                                                    \
        sar     r9, 1;                                                  \
        cmp     rdx, rcx;                                               \
        cmovc   rsi, r11;                                               \
        cmovc   r8, r9;                                                 \
        xor     rcx, rdx;                                               \
        sub     r9, rcx;                                                \
        mov     rdx, rsi;                                               \
        sar     rdx, 63;                                                \
        mov     r10, r9;                                                \
        lea     r11, [rsi+1];                                           \
        bzhi    rcx, r8, r9;                                            \
        neg     rsi;                                                    \
        sar     r10, 1;                                                 \
        cmp     rdx, rcx;                                               \
        cmovc   r11, rsi;                                               \
        cmovc   r8, r10;                                                \
        xor     rcx, rdx;                                               \
        sub     r10, rcx;                                               \
        mov     ebx, 0x2000000;                                         \
        add     rbx, r8;                                                \
        sar     rbx, 26;                                                \
        mov     r9d, 0x4000000;                                         \
        add     r9, r10;                                                \
        sar     r9, 27;                                                 \
        mov     eax, 0x8000;                                            \
        add     rax, r8;                                                \
        shl     rax, 38;                                                \
        sar     rax, 54;                                                \
        mov     ebp, 0x10000;                                           \
        add     rbp, r10;                                               \
        shl     rbp, 37;                                                \
        sar     rbp, 54;                                                \
        mov     rcx, QWORD PTR [rsp+MAT];                               \
        imul    rcx, rax;                                               \
        mov     rdx, QWORD PTR [rsp+MAT+16];                            \
        imul    rdx, rbx;                                               \
        add     rcx, rdx;                                               \
        imul    rax, QWORD PTR [rsp+MAT+8];                             \
        imul    rbx, QWORD PTR [rsp+MAT+24];                            \
        add     rax, rbx;                                               \
        mov     rbx, QWORD PTR [rsp+MAT];                               \
        imul    rbx, rbp;                                               \
        mov     rdx, QWORD PTR [rsp+MAT+16];                            \
        imul    rdx, r9;                                                \
        add     rbx, rdx;                                               \
        imul    rbp, QWORD PTR [rsp+MAT+8];                             \
        imul    r9, QWORD PTR [rsp+MAT+24];                             \
        add     rbp, r9;                                                \
        lea     rsi, [r11+r11+1];                                       \
        mov     r8, rcx;                                                \
        mov     r10, rax;                                               \
        mov     r12, rbx;                                               \
        mov     r14, rbp

S2N_BN_SYMBOL(bignum_inv_p448):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
#endif

// Save registers and make room for temporaries

        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)

        CFI_DEC_RSP(NSPACE)

// Save the return pointer for the end so we can overwrite rdi later

        mov     res, rdi

// Copy the constant p_448 into f including the 8th zero digit

        xor     ebp, ebp
        lea     rax, [rbp-1]
        mov     [rsp+F], rax
        mov     [rsp+F+N], rax
        mov     [rsp+F+2*N], rax
        mov     rbx, 0xfffffffeffffffff
        mov     [rsp+F+3*N], rbx
        mov     [rsp+F+4*N], rax
        mov     [rsp+F+5*N], rax
        mov     [rsp+F+6*N], rax
        mov     [rsp+F+7*N], rbp

// Copy input but to g, reduced mod p_448 so that g <= f as assumed
// in the divstep bound proof.

        mov     r8, [rsi]
        sub     r8, rax
        mov     r9, [rsi+N]
        sbb     r9, rax
        mov     r10, [rsi+2*N]
        sbb     r10, rax
        mov     r11, [rsi+3*N]
        sbb     r11, rbx
        mov     r12, [rsi+4*N]
        sbb     r12, rax
        mov     r13, [rsi+5*N]
        sbb     r13, rax
        mov     r14, [rsi+6*N]
        sbb     r14, rax

        cmovc   r8, [rsi]
        cmovc   r9, [rsi+N]
        cmovc   r10, [rsi+2*N]
        cmovc   r11, [rsi+3*N]
        cmovc   r12, [rsi+4*N]
        cmovc   r13, [rsi+5*N]
        cmovc   r14, [rsi+6*N]

        mov     [rsp+G], r8
        mov     [rsp+G+N], r9
        mov     [rsp+G+2*N], r10
        mov     [rsp+G+3*N], r11
        mov     [rsp+G+4*N], r12
        mov     [rsp+G+5*N], r13
        mov     [rsp+G+6*N], r14
        mov     [rsp+G+7*N], rbp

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

        xor     eax, eax
        mov     [rsp+U], rax
        mov     [rsp+U+N], rax
        mov     [rsp+U+2*N], rax
        mov     [rsp+U+3*N], rax
        mov     [rsp+U+4*N], rax
        mov     [rsp+U+5*N], rax
        mov     [rsp+U+6*N], rax

        mov     ecx, 0x4000000
        mov     [rsp+V], rax
        mov     [rsp+V+N], rcx
        mov     [rsp+V+2*N], rax
        mov     [rsp+V+3*N], rax
        mov     [rsp+V+4*N], rax
        mov     [rsp+V+5*N], rax
        mov     [rsp+V+6*N], rax

// Start of main loop. We jump into the middle so that the divstep
// portion is common to the special eighteenth iteration after a uniform
// first 17.

        mov     i, 18
        mov     d, 1
        jmp     Lbignum_inv_p448_midloop

Lbignum_inv_p448_loop:

// Separate out the matrix into sign-magnitude pairs

        mov     r9, r8
        sar     r9, 63
        xor     r8, r9
        sub     r8, r9

        mov     r11, r10
        sar     r11, 63
        xor     r10, r11
        sub     r10, r11

        mov     r13, r12
        sar     r13, 63
        xor     r12, r13
        sub     r12, r13

        mov     r15, r14
        sar     r15, 63
        xor     r14, r15
        sub     r14, r15

// Adjust the initial values to allow for complement instead of negation
// This initial offset is the same for [f,g] and [u,v] compositions.
// Save it in temporary storage for the [u,v] part and do [f,g] first.

        mov     rax, r8
        and     rax, r9
        mov     rdi, r10
        and     rdi, r11
        add     rdi, rax
        mov     tmp, rdi

        mov     rax, r12
        and     rax, r13
        mov     rsi, r14
        and     rsi, r15
        add     rsi, rax
        mov     tmp2, rsi

// Now the computation of the updated f and g values. This maintains a
// 2-word carry between stages so we can conveniently insert the shift
// right by 59 before storing back, and not overwrite digits we need
// again of the old f and g values.
//
// Digit 0 of [f,g]

        xor     ebx, ebx
        mov     rax, [rsp+F]
        xor     rax, r9
        mul     r8
        add     rdi, rax
        adc     rbx, rdx
        mov     rax, [rsp+G]
        xor     rax, r11
        mul     r10
        add     rdi, rax
        adc     rbx, rdx

        xor     ebp, ebp
        mov     rax, [rsp+F]
        xor     rax, r13
        mul     r12
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+G]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx

// Digit 1 of [f,g]

        xor     ecx, ecx
        mov     rax, [rsp+F+N]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+G+N]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        shrd    rdi, rbx, 59
        mov     [rsp+F], rdi

        xor     edi, edi
        mov     rax, [rsp+F+N]
        xor     rax, r13
        mul     r12
        add     rbp, rax
        adc     rdi, rdx
        mov     rax, [rsp+G+N]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rdi, rdx
        shrd    rsi, rbp, 59
        mov     [rsp+G], rsi

// Digit 2 of [f,g]

        xor     esi, esi
        mov     rax, [rsp+F+2*N]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rsi, rdx
        mov     rax, [rsp+G+2*N]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rsi, rdx
        shrd    rbx, rcx, 59
        mov     [rsp+F+N], rbx

        xor     ebx, ebx
        mov     rax, [rsp+F+2*N]
        xor     rax, r13
        mul     r12
        add     rdi, rax
        adc     rbx, rdx
        mov     rax, [rsp+G+2*N]
        xor     rax, r15
        mul     r14
        add     rdi, rax
        adc     rbx, rdx
        shrd    rbp, rdi, 59
        mov     [rsp+G+N], rbp

// Digit 3 of [f,g]

        xor     ebp, ebp
        mov     rax, [rsp+F+3*N]
        xor     rax, r9
        mul     r8
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+G+3*N]
        xor     rax, r11
        mul     r10
        add     rsi, rax
        adc     rbp, rdx
        shrd    rcx, rsi, 59
        mov     [rsp+F+2*N], rcx

        xor     ecx, ecx
        mov     rax, [rsp+F+3*N]
        xor     rax, r13
        mul     r12
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+G+3*N]
        xor     rax, r15
        mul     r14
        add     rbx, rax
        adc     rcx, rdx
        shrd    rdi, rbx, 59
        mov     [rsp+G+2*N], rdi

// Digit 4 of [f,g]

        xor     edi, edi
        mov     rax, [rsp+F+4*N]
        xor     rax, r9
        mul     r8
        add     rbp, rax
        adc     rdi, rdx
        mov     rax, [rsp+G+4*N]
        xor     rax, r11
        mul     r10
        add     rbp, rax
        adc     rdi, rdx
        shrd    rsi, rbp, 59
        mov     [rsp+F+3*N], rsi

        xor     esi, esi
        mov     rax, [rsp+F+4*N]
        xor     rax, r13
        mul     r12
        add     rcx, rax
        adc     rsi, rdx
        mov     rax, [rsp+G+4*N]
        xor     rax, r15
        mul     r14
        add     rcx, rax
        adc     rsi, rdx
        shrd    rbx, rcx, 59
        mov     [rsp+G+3*N], rbx

// Digit 5 of [f,g]

        xor     ebx, ebx
        mov     rax, [rsp+F+5*N]
        xor     rax, r9
        mul     r8
        add     rdi, rax
        adc     rbx, rdx
        mov     rax, [rsp+G+5*N]
        xor     rax, r11
        mul     r10
        add     rdi, rax
        adc     rbx, rdx
        shrd    rbp, rdi, 59
        mov     [rsp+F+4*N], rbp

        xor     ebp, ebp
        mov     rax, [rsp+F+5*N]
        xor     rax, r13
        mul     r12
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+G+5*N]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        shrd    rcx, rsi, 59
        mov     [rsp+G+4*N], rcx

// Digits 6 and 7 of [f,g]

        mov     rax, [rsp+F+6*N]
        xor     rax, r9
        mov     rcx, [rsp+F+7*N]
        xor     rcx, r9
        and     rcx, r8
        neg     rcx
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+G+6*N]
        xor     rax, r11
        mov     rdx, [rsp+G+7*N]
        xor     rdx, r11
        and     rdx, r10
        sub     rcx, rdx
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        shrd    rdi, rbx, 59
        mov     [rsp+F+5*N], rdi
        shrd    rbx, rcx, 59
        sar     rcx, 59

        mov     rax, [rsp+F+6*N]
        mov     [rsp+F+6*N], rbx

        mov     rbx, [rsp+F+7*N]
        mov     [rsp+F+7*N], rcx

        xor     rax, r13
        xor     rbx, r13
        and     rbx, r12
        neg     rbx
        mul     r12
        add     rbp, rax
        adc     rbx, rdx
        mov     rax, [rsp+G+6*N]
        xor     rax, r15
        mov     rdx, [rsp+G+7*N]
        xor     rdx, r15
        and     rdx, r14
        sub     rbx, rdx
        mul     r14
        add     rbp, rax
        adc     rbx, rdx
        shrd    rsi, rbp, 59
        mov     [rsp+G+5*N], rsi
        shrd    rbp, rbx, 59
        mov     [rsp+G+6*N], rbp
        sar     rbx, 59
        mov     [rsp+G+7*N], rbx
// Get the initial carries back from storage and do the [u,v] accumulation

        mov     rbx, tmp
        mov     rbp, tmp2

// Digit 0 of [u,v]

        xor     ecx, ecx
        mov     rax, [rsp+U]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+V]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx

        xor     esi, esi
        mov     rax, [rsp+U]
        xor     rax, r13
        mul     r12
        mov     [rsp+U], rbx
        add     rbp, rax
        adc     rsi, rdx
        mov     rax, [rsp+V]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rsi, rdx
        mov     [rsp+V], rbp

// Digit 1 of [u,v]

        xor     ebx, ebx
        mov     rax, [rsp+U+N]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+V+N]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rbx, rdx

        xor     ebp, ebp
        mov     rax, [rsp+U+N]
        xor     rax, r13
        mul     r12
        mov     [rsp+U+N], rcx
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+V+N]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        mov     [rsp+V+N], rsi

// Digit 2 of [u,v]

        xor     ecx, ecx
        mov     rax, [rsp+U+2*N]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+V+2*N]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx

        xor     esi, esi
        mov     rax, [rsp+U+2*N]
        xor     rax, r13
        mul     r12
        mov     [rsp+U+2*N], rbx
        add     rbp, rax
        adc     rsi, rdx
        mov     rax, [rsp+V+2*N]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rsi, rdx
        mov     [rsp+V+2*N], rbp

// Digit 3 of [u,v]

        xor     ebx, ebx
        mov     rax, [rsp+U+3*N]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+V+3*N]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rbx, rdx

        xor     ebp, ebp
        mov     rax, [rsp+U+3*N]
        xor     rax, r13
        mul     r12
        mov     [rsp+U+3*N], rcx
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+V+3*N]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        mov     [rsp+V+3*N], rsi

// Digit 4 of [u,v]

        xor     ecx, ecx
        mov     rax, [rsp+U+4*N]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+V+4*N]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx

        xor     esi, esi
        mov     rax, [rsp+U+4*N]
        xor     rax, r13
        mul     r12
        mov     [rsp+U+4*N], rbx
        add     rbp, rax
        adc     rsi, rdx
        mov     rax, [rsp+V+4*N]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rsi, rdx
        mov     [rsp+V+4*N], rbp

// Digit 5 of [u,v]

        xor     ebx, ebx
        mov     rax, [rsp+U+5*N]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+V+5*N]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rbx, rdx

        xor     ebp, ebp
        mov     rax, [rsp+U+5*N]
        xor     rax, r13
        mul     r12
        mov     [rsp+U+5*N], rcx
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+V+5*N]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        mov     [rsp+V+5*N], rsi

// Digits 6 and 7 of u (top is unsigned)

        mov     rax, [rsp+U+6*N]
        xor     rax, r9
        mov     rcx, r9
        and     rcx, r8
        neg     rcx
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+V+6*N]
        xor     rax, r11
        mov     rdx, r11
        and     rdx, r10
        sub     rcx, rdx
        mul     r10
        add     rbx, rax
        adc     rdx, rcx

// Preload for last use of old u digit 6

        mov     rax, [rsp+U+6*N]
        mov     [rsp+U+6*N], rbx
        mov     [rsp+U+7*N], rdx

// Digits 6 and 7 of v (top is unsigned)

        xor     rax, r13
        mov     rbx, r13
        and     rbx, r12
        neg     rbx
        mul     r12
        add     rbp, rax
        adc     rbx, rdx
        mov     rax, [rsp+V+6*N]
        xor     rax, r15
        mov     rdx, r15
        and     rdx, r14
        sub     rbx, rdx
        mul     r14
        add     rbp, rax
        adc     rdx, rbx
        mov     [rsp+V+6*N], rbp
        mov     [rsp+V+7*N], rdx
// Montgomery reduction of u

        amontred(u)

// Montgomery reduction of v

        amontred(v)

Lbignum_inv_p448_midloop:

        divstep59(d,ff,gg)
        mov     d, rsi

// Next iteration

        dec     i
        jnz     Lbignum_inv_p448_loop

// The 18th and last iteration does not need anything except the
// u value and the sign of f; the latter can be obtained from the
// lowest word of f. So it's done differently from the main loop.
// Find the sign of the new f. For this we just need one digit
// since we know (for in-scope cases) that f is either +1 or -1.
// We don't explicitly shift right by 59 either, but looking at
// bit 63 (or any bit >= 60) of the unshifted result is enough
// to distinguish -1 from +1; this is then made into a mask.

        mov     rax, [rsp+F]
        mov     rcx, [rsp+G]
        imul    rax, r8
        imul    rcx, r10
        add     rax, rcx
        sar     rax, 63

// Now separate out the matrix into sign-magnitude pairs
// and adjust each one based on the sign of f.
//
// Note that at this point we expect |f|=1 and we got its
// sign above, so then since [f,0] == x * [u,v] (mod p_448)
// we want to flip the sign of u according to that of f.

        mov     r9, r8
        sar     r9, 63
        xor     r8, r9
        sub     r8, r9
        xor     r9, rax

        mov     r11, r10
        sar     r11, 63
        xor     r10, r11
        sub     r10, r11
        xor     r11, rax

        mov     r13, r12
        sar     r13, 63
        xor     r12, r13
        sub     r12, r13
        xor     r13, rax

        mov     r15, r14
        sar     r15, 63
        xor     r14, r15
        sub     r14, r15
        xor     r15, rax

// Adjust the initial value to allow for complement instead of negation

        mov     rax, r8
        and     rax, r9
        mov     r12, r10
        and     r12, r11
        add     r12, rax

// Digit 0 of [u]

        xor     r13d, r13d
        mov     rax, [rsp+U]
        xor     rax, r9
        mul     r8
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+V]
        xor     rax, r11
        mul     r10
        add     r12, rax
        mov     [rsp+U], r12
        adc     r13, rdx

// Digit 1 of [u]

        xor     r14d, r14d
        mov     rax, [rsp+U+N]
        xor     rax, r9
        mul     r8
        add     r13, rax
        adc     r14, rdx
        mov     rax, [rsp+V+N]
        xor     rax, r11
        mul     r10
        add     r13, rax
        mov     [rsp+U+N], r13
        adc     r14, rdx

// Digit 2 of [u]

        xor     r15d, r15d
        mov     rax, [rsp+U+2*N]
        xor     rax, r9
        mul     r8
        add     r14, rax
        adc     r15, rdx
        mov     rax, [rsp+V+2*N]
        xor     rax, r11
        mul     r10
        add     r14, rax
        mov     [rsp+U+2*N], r14
        adc     r15, rdx

// Digit 3 of [u]

        xor     r14d, r14d
        mov     rax, [rsp+U+3*N]
        xor     rax, r9
        mul     r8
        add     r15, rax
        adc     r14, rdx
        mov     rax, [rsp+V+3*N]
        xor     rax, r11
        mul     r10
        add     r15, rax
        mov     [rsp+U+3*N], r15
        adc     r14, rdx

// Digit 4 of [u]

        xor     r15d, r15d
        mov     rax, [rsp+U+4*N]
        xor     rax, r9
        mul     r8
        add     r14, rax
        adc     r15, rdx
        mov     rax, [rsp+V+4*N]
        xor     rax, r11
        mul     r10
        add     r14, rax
        mov     [rsp+U+4*N], r14
        adc     r15, rdx

// Digit 5 of [u]

        xor     r14d, r14d
        mov     rax, [rsp+U+5*N]
        xor     rax, r9
        mul     r8
        add     r15, rax
        adc     r14, rdx
        mov     rax, [rsp+V+5*N]
        xor     rax, r11
        mul     r10
        add     r15, rax
        mov     [rsp+U+5*N], r15
        adc     r14, rdx

// Digits 6 and 7 of u (top is unsigned)

        mov     rax, [rsp+U+6*N]
        xor     rax, r9
        and     r9, r8
        neg     r9
        mul     r8
        add     r14, rax
        adc     r9, rdx
        mov     rax, [rsp+V+6*N]
        xor     rax, r11
        mov     rdx, r11
        and     rdx, r10
        sub     r9, rdx
        mul     r10
        add     r14, rax
        mov     [rsp+U+6*N], r14
        adc     r9, rdx
        mov     [rsp+U+7*N], r9
// Montgomery reduce u

        amontred(u)

// Perform final strict reduction mod p_448 and copy to output

        xor     ebp, ebp
        lea     rax, [rbp-1]
        mov     rbx, 0xfffffffeffffffff

        mov     r8, [rsp+U]
        sub     r8, rax
        mov     r9, [rsp+U+N]
        sbb     r9, rax
        mov     r10, [rsp+U+2*N]
        sbb     r10, rax
        mov     r11, [rsp+U+3*N]
        sbb     r11, rbx
        mov     r12, [rsp+U+4*N]
        sbb     r12, rax
        mov     r13, [rsp+U+5*N]
        sbb     r13, rax
        mov     r14, [rsp+U+6*N]
        sbb     r14, rax

        cmovc   r8, [rsp+U]
        cmovc   r9, [rsp+U+N]
        cmovc   r10, [rsp+U+2*N]
        cmovc   r11, [rsp+U+3*N]
        cmovc   r12, [rsp+U+4*N]
        cmovc   r13, [rsp+U+5*N]
        cmovc   r14, [rsp+U+6*N]

        mov     rdi, res
        mov     [rdi], r8
        mov     [rdi+N], r9
        mov     [rdi+2*N], r10
        mov     [rdi+3*N], r11
        mov     [rdi+4*N], r12
        mov     [rdi+5*N], r13
        mov     [rdi+6*N], r14

// Restore stack and registers

        CFI_INC_RSP(NSPACE)

        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)

#if WINDOWS_ABI
        CFI_POP(rsi)
        CFI_POP(rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_inv_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
