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
#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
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

#define mat rdi

#define f r12
#define g r13

#define fuv r8
#define t rcx
#define z rdx

// The registers for grs and c alternate between grs0 and grs1, and between
// c0 and c1, from one divstep to the next.

#define grs0 r9
#define grs1 r10
#define c0 rsi
#define c1 r11

// The update matrix of a batch [m00 m01; m10 m11], using whichever
// of grs0 and grs1 is free for m11

#define m00 rax
#define m01 rbx
#define m10 rbp

// One divstep from (fuv,grs,c) to (fuv,h,n), using t and z as temporaries.
// This order of the instructions was the fastest of those measured.

#define divstep(grs,h,c,n)                                              \
        mov     z, c;                                                   \
        sar     z, 63;                                                  \
        mov     h, grs;                                                 \
        lea     n, [c+1];                                               \
        bzhi    t, fuv, grs;                                            \
        neg     c;                                                      \
        sar     h, 1;                                                   \
        cmp     z, t;                                                   \
        cmovc   n, c;                                                   \
        cmovc   fuv, h;                                                 \
        xor     t, z;                                                   \
        sub     h, t

#define divstep2(grs,h,c,n)                                             \
        divstep(grs,h,c,n);                                             \
        divstep(h,grs,n,c)

// Multiply the batch matrix [m00 m01; m10 m11] into the stored one
// [n00 n01; n10 n11], i.e.
//
// [n00 n01] := [m00 m01] * [n00 n01]
// [n10 n11]    [m10 m11]   [n10 n11]

#define matmul(m11)                                                     \
        mov     t, [mat];                                               \
        imul    t, m00;                                                 \
        mov     z, [mat+16];                                            \
        imul    z, m01;                                                 \
        add     t, z;                                                   \
        imul    m00, [mat+8];                                           \
        imul    m01, [mat+24];                                          \
        add     m00, m01;                                               \
        mov     m01, [mat];                                             \
        imul    m01, m10;                                               \
        mov     z, [mat+16];                                            \
        imul    z, m11;                                                 \
        add     m01, z;                                                 \
        imul    m10, [mat+8];                                           \
        imul    m11, [mat+24];                                          \
        add     m10, m11;                                               \
        mov     [mat], t;                                               \
        mov     [mat+8], m00;                                           \
        mov     [mat+16], m01;                                          \
        mov     [mat+24], m10

S2N_BN_SYMBOL(word_divstep59):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
        mov     rcx, r9
#endif

// Save extra registers

        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)

// Copy f and g and replace d by c = (d - 1) / 2, exact since d is odd

        mov     f, rdx
        mov     g, rcx
        sar     c0, 1

// Pack the low 17 bits of f and g with the identity matrix for the first
// batch of 17 divsteps:
//
// fuv = 2^6 * (f_lo + 2^36 * 1 + 2^55 * 0)
// grs = 2^7 * (g_lo + 2^36 * 0 + 2^55 * 1)

        mov     fuv, f
        and     fuv, 0x1FFFF
        shl     fuv, 6
        mov     rax, 0x0000040000000000
        add     fuv, rax
        mov     grs0, g
        and     grs0, 0x1FFFF
        shl     grs0, 7
        mov     rax, 0x4000000000000000
        add     grs0, rax

// First batch of 17 divsteps

        .rep 8
        divstep2(grs0,grs1,c0,c1)
        .endr
        divstep(grs0,grs1,c0,c1)

// Extract the matrix entries, rounding the fields to the nearest integer,
// and store the matrix in the output buffer

        mov     m01, 0x0000080000000000
        add     m01, fuv
        sar     m01, 44
        mov     grs0, 0x0000100000000000
        add     grs0, grs1
        sar     grs0, 45
        mov     m00, 0x1000000
        add     m00, fuv
        shl     m00, 20
        sar     m00, 45
        mov     m10, 0x2000000
        add     m10, grs1
        shl     m10, 19
        sar     m10, 45

// Compute the new f and g for the next batch using 64-bit arithmetic:
//
//   f = (m00 * f + m01 * g) / 2^17
//   g = (m10 * f + m11 * g) / 2^17

        mov     t, f
        imul    t, m00
        mov     z, g
        imul    z, m01
        add     t, z
        imul    f, m10
        imul    g, grs0
        add     g, f
        sar     g, 17
        mov     f, t
        sar     f, 17

        mov     [mat], m00
        mov     [mat+8], m01
        mov     [mat+16], m10
        mov     [mat+24], grs0

// Second batch of 17 divsteps, in the same style

        mov     fuv, f
        and     fuv, 0x1FFFF
        shl     fuv, 6
        mov     rax, 0x0000040000000000
        add     fuv, rax
        mov     grs1, g
        and     grs1, 0x1FFFF
        shl     grs1, 7
        mov     rax, 0x4000000000000000
        add     grs1, rax

        .rep 8
        divstep2(grs1,grs0,c1,c0)
        .endr
        divstep(grs1,grs0,c1,c0)

        mov     m01, 0x0000080000000000
        add     m01, fuv
        sar     m01, 44
        mov     grs1, 0x0000100000000000
        add     grs1, grs0
        sar     grs1, 45
        mov     m00, 0x1000000
        add     m00, fuv
        shl     m00, 20
        sar     m00, 45
        mov     m10, 0x2000000
        add     m10, grs0
        shl     m10, 19
        sar     m10, 45

        mov     t, f
        imul    t, m00
        mov     z, g
        imul    z, m01
        add     t, z
        imul    f, m10
        imul    g, grs1
        add     g, f
        sar     g, 17
        mov     f, t
        sar     f, 17

        matmul(grs1)

// Third batch of 17 divsteps, in the same style

        mov     fuv, f
        and     fuv, 0x1FFFF
        shl     fuv, 6
        mov     rax, 0x0000040000000000
        add     fuv, rax
        mov     grs0, g
        and     grs0, 0x1FFFF
        shl     grs0, 7
        mov     rax, 0x4000000000000000
        add     grs0, rax

        .rep 8
        divstep2(grs0,grs1,c0,c1)
        .endr
        divstep(grs0,grs1,c0,c1)

        mov     m01, 0x0000080000000000
        add     m01, fuv
        sar     m01, 44
        mov     grs0, 0x0000100000000000
        add     grs0, grs1
        sar     grs0, 45
        mov     m00, 0x1000000
        add     m00, fuv
        shl     m00, 20
        sar     m00, 45
        mov     m10, 0x2000000
        add     m10, grs1
        shl     m10, 19
        sar     m10, 45

        mov     t, f
        imul    t, m00
        mov     z, g
        imul    z, m01
        add     t, z
        imul    f, m10
        imul    g, grs0
        add     g, f
        sar     g, 17
        mov     f, t
        sar     f, 17

        matmul(grs0)

// Final batch of 8 divsteps, with the fields at 2^18 and 2^28:
//
// fuv = 2^6 * (f_lo + 2^18 * 1 + 2^28 * 0)
// grs = 2^7 * (g_lo + 2^18 * 0 + 2^28 * 1)

        mov     fuv, f
        and     fuv, 0xFF
        shl     fuv, 6
        mov     rax, 0x1000000
        add     fuv, rax
        mov     grs1, g
        and     grs1, 0xFF
        shl     grs1, 7
        mov     rax, 0x800000000
        add     grs1, rax

        .rep 4
        divstep2(grs1,grs0,c1,c0)
        .endr

        mov     m01, 0x2000000
        add     m01, fuv
        sar     m01, 26
        mov     grs0, 0x4000000
        add     grs0, grs1
        sar     grs0, 27
        mov     m00, 0x8000
        add     m00, fuv
        shl     m00, 38
        sar     m00, 54
        mov     m10, 0x10000
        add     m10, grs1
        shl     m10, 37
        sar     m10, 54

// Multiply in the matrix of the final batch, write back the matrix for
// all 59 divsteps and return d = 2 * c + 1

        matmul(grs0)

        lea     rax, [c1+c1+1]

// Restore registers and return

        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)

#if WINDOWS_ABI
        CFI_POP(rsi)
        CFI_POP(rdi)
#endif

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(word_divstep59)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
