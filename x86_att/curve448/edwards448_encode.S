// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Encode edwards448 point into compressed form as 456-bit number
// Input p[14]; output z[57] (bytes)
//
//    extern void edwards448_encode(uint8_t z[static 57],
//                                  const uint64_t p[static 14]);
//
// This assumes that the input buffer p points to a pair of 448-bit
// numbers x (at p) and y (at p+7) representing a point (x,y) on the
// edwards448 curve. It is assumed that both x and y are < p_448
// but there is no checking of this, nor of the fact that (x,y) is
// in fact on the curve.
//
// The output in z is a little-endian array of 57 bytes corresponding
// to the standard compressed encoding of a point as 2^455 * x_0 + y
// where x_0 is the least significant bit of x.
// See "https://datatracker.ietf.org/doc/html/rfc8032#section-5.2.2"
//
// Standard x86-64 ABI: RDI = z, RSI = p
// Microsoft x64 ABI:   RCX = z, RDX = p
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(edwards448_encode)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(edwards448_encode)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(edwards448_encode)
        .text
        .balign 64

#define z %rdi
#define p %rsi

#define y0 %rax
#define y1 %rcx
#define y2 %rdx
#define y3 %r8
#define y4 %r9
#define y5 %r10
#define y6 %rsi
#define xb %r11

S2N_BN_SYMBOL(edwards448_encode):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
#endif

// Load lowest word of x coordinate in xb and full y as [y6;...;y0].
// Everything is read before anything is written, and y6 = p is last.

        movq    (p), xb
        movq    56(p), y0
        movq    64(p), y1
        movq    72(p), y2
        movq    80(p), y3
        movq    88(p), y4
        movq    96(p), y5
        movq    104(p), y6

// The top byte of the encoding is just the LSB of x in its top bit

        andq    $1, xb
        shlq    $7, xb

// Store back (by the word, since x86 is little-endian anyway)

        movq    y0, (z)
        movq    y1, 8(z)
        movq    y2, 16(z)
        movq    y3, 24(z)
        movq    y4, 32(z)
        movq    y5, 40(z)
        movq    y6, 48(z)
        movb     %r11b, 56(z)

#if WINDOWS_ABI
        CFI_POP(%rsi)
        CFI_POP(%rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(edwards448_encode)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
