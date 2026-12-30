// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Perform 59 "divstep" iterations and return signed matrix of updates
// Inputs d, f, g; output m[2][2] and function return
//
// extern int64_t word_divstep59
//  (int64_t m[2][2],int64_t d,uint64_t f,uint64_t g);
//
// Standard x86-64 ABI: RDI = m, RSI = d, RDX = f, RCX = g, returns RAX
// Microsoft x64 ABI:   RCX = m, RDX = d, R8 = f, R9 = g, returns RAX
// ----------------------------------------------------------------------------
#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(word_divstep59)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(word_divstep59)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(word_divstep59)
        .text
        .balign 64

// This version uses the BMI2 instruction BZHI. The function
// word_divstep59_alt does the same without BMI2 or ADX.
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
// in all cases, the new e being 1 just when c < 0.

#define mat %rdi

#define f %r12
#define g %r13

#define fuv %r8
#define t %rcx
#define z %rdx

// The registers for grs and c alternate between grs0 and grs1, and between
// c0 and c1, from one divstep to the next.

#define grs0 %r9
#define grs1 %r10
#define c0 %rsi
#define c1 %r11

// The update matrix of a batch [m00 m01; m10 m11], using whichever
// of grs0 and grs1 is free for m11

#define m00 %rax
#define m01 %rbx
#define m10 %rbp

// One divstep from (fuv,grs,c) to (fuv,h,n), using t and z as temporaries.
// This order of the instructions was the fastest of those measured.

#define divstep(grs,h,c,n)                                              \
        movq    c, z ;                                                   \
        sarq    $63, z ;                                                  \
        movq    grs, h ;                                                 \
        leaq    1(c), n ;                                               \
        bzhi    grs, fuv, t ;                                            \
        negq    c;                                                      \
        sarq    $1, h ;                                                   \
        cmpq    t, z ;                                                   \
        cmovcq  c, n ;                                                   \
        cmovcq  h, fuv ;                                                 \
        xorq    z, t ;                                                   \
        subq    t, h

#define divstep2(grs,h,c,n)                                             \
        divstep(grs,h,c,n);                                             \
        divstep(h,grs,n,c)

// Multiply the batch matrix [m00 m01; m10 m11] into the stored one
// [n00 n01; n10 n11], i.e.
//
// [n00 n01] := [m00 m01] * [n00 n01]
// [n10 n11]    [m10 m11]   [n10 n11]

#define matmul(m11)                                                     \
        movq    (mat), t ;                                               \
        imulq   m00, t ;                                                 \
        movq    16(mat), z ;                                            \
        imulq   m01, z ;                                                 \
        addq    z, t ;                                                   \
        imulq   8(mat), m00 ;                                           \
        imulq   24(mat), m01 ;                                          \
        addq    m01, m00 ;                                               \
        movq    (mat), m01 ;                                             \
        imulq   m10, m01 ;                                               \
        movq    16(mat), z ;                                            \
        imulq   m11, z ;                                                 \
        addq    z, m01 ;                                                 \
        imulq   8(mat), m10 ;                                           \
        imulq   24(mat), m11 ;                                          \
        addq    m11, m10 ;                                               \
        movq    t, (mat) ;                                               \
        movq    m00, 8(mat) ;                                           \
        movq    m01, 16(mat) ;                                          \
        movq    m10, 24(mat)

S2N_BN_SYMBOL(word_divstep59):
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

// Save extra registers

        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)

// Copy f and g and replace d by c = (d - 1) / 2, exact since d is odd

        movq    %rdx, f
        movq    %rcx, g
        sarq    $1, c0

// Pack the low 17 bits of f and g with the identity matrix for the first
// batch of 17 divsteps:
//
// fuv = 2^6 * (f_lo + 2^36 * 1 + 2^55 * 0)
// grs = 2^7 * (g_lo + 2^36 * 0 + 2^55 * 1)

        movq    f, fuv
        andq    $0x1FFFF, fuv
        shlq    $6, fuv
        movq    $0x0000040000000000, %rax
        addq    %rax, fuv
        movq    g, grs0
        andq    $0x1FFFF, grs0
        shlq    $7, grs0
        movq    $0x4000000000000000, %rax
        addq    %rax, grs0

// First batch of 17 divsteps

        .rep 8
        divstep2(grs0,grs1,c0,c1)
        .endr
        divstep(grs0,grs1,c0,c1)

// Extract the matrix entries, rounding the fields to the nearest integer,
// and store the matrix in the output buffer

        movq    $0x0000080000000000, m01
        addq    fuv, m01
        sarq    $44, m01
        movq    $0x0000100000000000, grs0
        addq    grs1, grs0
        sarq    $45, grs0
        movq    $0x1000000, m00
        addq    fuv, m00
        shlq    $20, m00
        sarq    $45, m00
        movq    $0x2000000, m10
        addq    grs1, m10
        shlq    $19, m10
        sarq    $45, m10

// Compute the new f and g for the next batch using 64-bit arithmetic:
//
//   f = (m00 * f + m01 * g) / 2^17
//   g = (m10 * f + m11 * g) / 2^17

        movq    f, t
        imulq   m00, t
        movq    g, z
        imulq   m01, z
        addq    z, t
        imulq   m10, f
        imulq   grs0, g
        addq    f, g
        sarq    $17, g
        movq    t, f
        sarq    $17, f

        movq    m00, (mat)
        movq    m01, 8(mat)
        movq    m10, 16(mat)
        movq    grs0, 24(mat)

// Second batch of 17 divsteps, in the same style

        movq    f, fuv
        andq    $0x1FFFF, fuv
        shlq    $6, fuv
        movq    $0x0000040000000000, %rax
        addq    %rax, fuv
        movq    g, grs1
        andq    $0x1FFFF, grs1
        shlq    $7, grs1
        movq    $0x4000000000000000, %rax
        addq    %rax, grs1

        .rep 8
        divstep2(grs1,grs0,c1,c0)
        .endr
        divstep(grs1,grs0,c1,c0)

        movq    $0x0000080000000000, m01
        addq    fuv, m01
        sarq    $44, m01
        movq    $0x0000100000000000, grs1
        addq    grs0, grs1
        sarq    $45, grs1
        movq    $0x1000000, m00
        addq    fuv, m00
        shlq    $20, m00
        sarq    $45, m00
        movq    $0x2000000, m10
        addq    grs0, m10
        shlq    $19, m10
        sarq    $45, m10

        movq    f, t
        imulq   m00, t
        movq    g, z
        imulq   m01, z
        addq    z, t
        imulq   m10, f
        imulq   grs1, g
        addq    f, g
        sarq    $17, g
        movq    t, f
        sarq    $17, f

        matmul(grs1)

// Third batch of 17 divsteps, in the same style

        movq    f, fuv
        andq    $0x1FFFF, fuv
        shlq    $6, fuv
        movq    $0x0000040000000000, %rax
        addq    %rax, fuv
        movq    g, grs0
        andq    $0x1FFFF, grs0
        shlq    $7, grs0
        movq    $0x4000000000000000, %rax
        addq    %rax, grs0

        .rep 8
        divstep2(grs0,grs1,c0,c1)
        .endr
        divstep(grs0,grs1,c0,c1)

        movq    $0x0000080000000000, m01
        addq    fuv, m01
        sarq    $44, m01
        movq    $0x0000100000000000, grs0
        addq    grs1, grs0
        sarq    $45, grs0
        movq    $0x1000000, m00
        addq    fuv, m00
        shlq    $20, m00
        sarq    $45, m00
        movq    $0x2000000, m10
        addq    grs1, m10
        shlq    $19, m10
        sarq    $45, m10

        movq    f, t
        imulq   m00, t
        movq    g, z
        imulq   m01, z
        addq    z, t
        imulq   m10, f
        imulq   grs0, g
        addq    f, g
        sarq    $17, g
        movq    t, f
        sarq    $17, f

        matmul(grs0)

// Final batch of 8 divsteps, with the fields at 2^18 and 2^28:
//
// fuv = 2^6 * (f_lo + 2^18 * 1 + 2^28 * 0)
// grs = 2^7 * (g_lo + 2^18 * 0 + 2^28 * 1)

        movq    f, fuv
        andq    $0xFF, fuv
        shlq    $6, fuv
        movq    $0x1000000, %rax
        addq    %rax, fuv
        movq    g, grs1
        andq    $0xFF, grs1
        shlq    $7, grs1
        movq    $0x800000000, %rax
        addq    %rax, grs1

        .rep 4
        divstep2(grs1,grs0,c1,c0)
        .endr

        movq    $0x2000000, m01
        addq    fuv, m01
        sarq    $26, m01
        movq    $0x4000000, grs0
        addq    grs1, grs0
        sarq    $27, grs0
        movq    $0x8000, m00
        addq    fuv, m00
        shlq    $38, m00
        sarq    $54, m00
        movq    $0x10000, m10
        addq    grs1, m10
        shlq    $37, m10
        sarq    $54, m10

// Multiply in the matrix of the final batch, write back the matrix for
// all 59 divsteps and return d = 2 * c + 1

        matmul(grs0)

        leaq    1(c1,c1,1), %rax

// Restore registers and return

        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)

#if WINDOWS_ABI
        CFI_POP(%rsi)
        CFI_POP(%rdi)
#endif

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(word_divstep59)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
