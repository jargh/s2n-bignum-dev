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
// Standard ARM ABI: X0 = z, X1 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_inv_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_inv_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_inv_p448)
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_inv_p448_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_inv_p448_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_inv_p448_alt)

        .text
        .balign 4

// Size in bytes of a 64-bit word

#define N 8

// Used for the return pointer

#define res x20

// Loop counter and d = 2 * delta value for divstep

#define i x21
#define d x22

// Registers used for matrix element magnitudes and signs

#define m00 x10
#define m01 x11
#define m10 x12
#define m11 x13
#define s00 x14
#define s01 x15
#define s10 x16
#define s11 x17

// Initial carries for combinations

#define car0 x9
#define car1 x19

// Input and output, plain registers treated according to pattern

#define reg0 x0, #0
#define reg1 x1, #0
#define reg2 x2, #0
#define reg3 x3, #0
#define reg4 x4, #0

#define x x1, #0
#define z x0, #0

// Pointer-offset pairs for temporaries on stack
// The u and v variables are 7 words each as expected, but the f and g
// variables are 8 words each -- they need to have at least one extra
// word for a sign word. The u and v variables also have an extra 8th
// word, used for the unreduced intermediate value in the update.

#define f sp, #0
#define g sp, #(8*N)
#define u sp, #(16*N)
#define v sp, #(24*N)

// Total size to reserve on the stack

#define NSPACE 32*N

// ---------------------------------------------------------------------------
// Core signed Montgomery reduction macro. Takes input t in
// [d7;d6;d5;d4;d3;d2;d1;d0], a signed 8-word value with |t| <= 2^508, and
// returns a 7-word unsigned r' in [d7;d6;d5;d4;d3;d2;d1] with
// 2^64 * r' == t (mod p_448), using t2, t1 and t0 as temporaries. Since
// p_448 == -1 (mod 2^64) the Montgomery multiplier is just w = d0, and
// r = (t + w * p_448) / 2^64 = (t div 2^64) + w * (2^384 - 2^160) with
// -2^444 <= r < 2^448 + 2^444. Hence h = r div 2^448 is in {-1,0,1}
// and the final r' = r - h * p_448 satisfies 0 <= r' < 2^448.
// ---------------------------------------------------------------------------

#define amontred(d7,d6,d5,d4,d3,d2,d1,d0, t2,t1,t0)                        \
/* Sign-extend the top 7 words [d7;...;d1] of t to 8 words using t0 */     \
        asr     t0, d7, #63 __LF                                       \
/* Subtract w * 2^160 and add w * 2^384, where w = d0 */                   \
        lsr     t1, d0, #32 __LF                                       \
        subs    d3, d3, d0, lsl #32 __LF                               \
        sbcs    d4, d4, t1 __LF                                        \
        sbcs    d5, d5, xzr __LF                                       \
        sbcs    d6, d6, xzr __LF                                       \
        sbcs    d7, d7, xzr __LF                                       \
        sbc     t0, t0, xzr __LF                                       \
        adds    d7, d7, d0 __LF                                        \
        adc     t0, t0, xzr __LF                                       \
/* Now [t0;d7;...;d1] = r and t0 = h, so subtract h * p_448, */            \
/* i.e. add h * (2^224 + 1) sign-extended to 448 bits.       */            \
        asr     t1, t0, #63 __LF                                       \
        add     t2, t1, t0, lsl #32 __LF                               \
        adds    d1, d1, t0 __LF                                        \
        adcs    d2, d2, t1 __LF                                        \
        adcs    d3, d3, t1 __LF                                        \
        adcs    d4, d4, t2 __LF                                        \
        adcs    d5, d5, t1 __LF                                        \
        adcs    d6, d6, t1 __LF                                        \
        adc     d7, d7, t1

// Very similar to a subroutine call to the s2n-bignum word_divstep59.
// But different in register usage and returning the final matrix in
// registers as follows
//
// [ m00  m01]
// [ m10  m11]

#define divstep59()                                                     \
        asr     x1, x1, #1 __LF                                            \
        mov     x17, #0x80000 __LF                                         \
        add     x17, x17, x17, lsl #21 __LF                                \
        ubfx    x4, x2, #1, #19 __LF                                       \
        orr     x4, x4, #0xffffff0000000000 __LF                           \
        and     x5, x3, #0xfffff __LF                                      \
        orr     x5, x5, #0xc000000000000000 __LF                           \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        add     x8, x4, #0x80, lsl #12 __LF                                \
        sbfx    x8, x8, #20, #21 __LF                                      \
        add     x9, x4, x17 __LF                                           \
        asr     x9, x9, #41 __LF                                           \
        add     x10, x5, #0x100, lsl #12 __LF                              \
        sbfx    x10, x10, #21, #21 __LF                                    \
        add     x11, x5, x17, lsl #1 __LF                                  \
        asr     x11, x11, #42 __LF                                         \
        mul     x6, x8, x2 __LF                                            \
        mul     x7, x9, x3 __LF                                            \
        mul     x2, x10, x2 __LF                                           \
        mul     x3, x11, x3 __LF                                           \
        add     x4, x6, x7 __LF                                            \
        add     x5, x2, x3 __LF                                            \
        asr     x2, x4, #20 __LF                                           \
        asr     x3, x5, #20 __LF                                           \
        ubfx    x4, x2, #1, #19 __LF                                       \
        orr     x4, x4, #0xffffff0000000000 __LF                           \
        and     x5, x3, #0xfffff __LF                                      \
        orr     x5, x5, #0xc000000000000000 __LF                           \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        add     x12, x4, #0x80, lsl #12 __LF                               \
        sbfx    x12, x12, #20, #21 __LF                                    \
        add     x13, x4, x17 __LF                                          \
        asr     x13, x13, #41 __LF                                         \
        add     x14, x5, #0x100, lsl #12 __LF                              \
        sbfx    x14, x14, #21, #21 __LF                                    \
        add     x15, x5, x17, lsl #1 __LF                                  \
        asr     x15, x15, #42 __LF                                         \
        mul     x6, x12, x2 __LF                                           \
        mul     x7, x13, x3 __LF                                           \
        mul     x2, x14, x2 __LF                                           \
        mul     x3, x15, x3 __LF                                           \
        add     x4, x6, x7 __LF                                            \
        add     x5, x2, x3 __LF                                            \
        asr     x2, x4, #20 __LF                                           \
        asr     x3, x5, #20 __LF                                           \
        ubfx    x4, x2, #1, #19 __LF                                       \
        orr     x4, x4, #0xffffff0000000000 __LF                           \
        and     x5, x3, #0xfffff __LF                                      \
        orr     x5, x5, #0xc000000000000000 __LF                           \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        mul     x2, x12, x8 __LF                                           \
        mul     x3, x12, x9 __LF                                           \
        mul     x6, x14, x8 __LF                                           \
        mul     x7, x14, x9 __LF                                           \
        madd    x8, x13, x10, x2 __LF                                      \
        madd    x9, x13, x11, x3 __LF                                      \
        madd    x16, x15, x10, x6 __LF                                     \
        madd    x17, x15, x11, x7 __LF                                     \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        tst     x5, #0x1 __LF                                              \
        eor     x6, x4, x1, asr #63 __LF                                   \
        asr     x0, x5, #1 __LF                                            \
        csel    x6, x6, xzr, ne __LF                                       \
        add     x7, x1, #0x1 __LF                                          \
        ccmp    x1, xzr, #0xa, ne __LF                                     \
        sub     x5, x0, x6 __LF                                            \
        csneg   x1, x7, x1, lt __LF                                        \
        csel    x4, x4, x0, lt __LF                                        \
        add     x12, x4, #0x80, lsl #12 __LF                               \
        sbfx    x12, x12, #21, #21 __LF                                    \
        mov     x15, #0x80000 __LF                                         \
        add     x15, x15, x15, lsl #21 __LF                                \
        add     x13, x4, x15 __LF                                          \
        asr     x13, x13, #42 __LF                                         \
        add     x14, x5, #0x100, lsl #12 __LF                              \
        sbfx    x14, x14, #22, #21 __LF                                    \
        add     x15, x5, x15, lsl #1 __LF                                  \
        asr     x15, x15, #43 __LF                                         \
        mneg    x2, x12, x8 __LF                                           \
        mneg    x3, x12, x9 __LF                                           \
        mneg    x4, x14, x8 __LF                                           \
        mneg    x5, x14, x9 __LF                                           \
        msub    m00, x13, x16, x2 __LF                                     \
        msub    m01, x13, x17, x3 __LF                                     \
        msub    m10, x15, x16, x4 __LF                                     \
        msub    m11, x15, x17, x5 __LF                                     \
        adc     x1, x1, x1

S2N_BN_SYMBOL(bignum_inv_p448):
S2N_BN_SYMBOL(bignum_inv_p448_alt):
        CFI_START

// Save registers and make room for temporaries

        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_DEC_SP(NSPACE)

// Save the return pointer for the end so we can overwrite x0 later

        mov     res, x0

// Copy the prime and input into the main f and g variables respectively.
// Make sure x is reduced so that g <= f as assumed in the bound proof.

        mov     x10, #0xffffffffffffffff
        mov     x11, #0xfffffffeffffffff
        stp     x10, x10, [f]
        stp     x10, x11, [f+2*N]
        stp     x10, x10, [f+4*N]
        stp     x10, xzr, [f+6*N]

        ldp     x2, x3, [x1]
        subs    x12, x2, x10
        sbcs    x13, x3, x10
        ldp     x4, x5, [x1, #(2*N)]
        sbcs    x14, x4, x10
        sbcs    x15, x5, x11
        ldp     x6, x7, [x1, #(4*N)]
        sbcs    x16, x6, x10
        sbcs    x17, x7, x10
        ldr     x8, [x1, #(6*N)]
        sbcs    x9, x8, x10

        csel    x2, x2, x12, cc
        csel    x3, x3, x13, cc
        csel    x4, x4, x14, cc
        csel    x5, x5, x15, cc
        csel    x6, x6, x16, cc
        csel    x7, x7, x17, cc
        csel    x8, x8, x9, cc

        stp     x2, x3, [g]
        stp     x4, x5, [g+2*N]
        stp     x6, x7, [g+4*N]
        stp     x8, xzr, [g+6*N]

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

        stp     xzr, xzr, [u]
        stp     xzr, xzr, [u+2*N]
        stp     xzr, xzr, [u+4*N]
        str     xzr, [u+6*N]

        mov     x10, #0x4000000
        stp     xzr, x10, [v]
        stp     xzr, xzr, [v+2*N]
        stp     xzr, xzr, [v+4*N]
        str     xzr, [v+6*N]

// Start of main loop. We jump into the middle so that the divstep
// portion is common to the special eighteenth iteration after a uniform
// first 17.

        mov     i, #18
        mov     d, #1
        b       Lbignum_inv_p448_midloop

Lbignum_inv_p448_loop:

// Separate the matrix elements into sign-magnitude pairs

        cmp     m00, xzr
        csetm   s00, mi
        cneg    m00, m00, mi

        cmp     m01, xzr
        csetm   s01, mi
        cneg    m01, m01, mi

        cmp     m10, xzr
        csetm   s10, mi
        cneg    m10, m10, mi

        cmp     m11, xzr
        csetm   s11, mi
        cneg    m11, m11, mi

// Adjust the initial values to allow for complement instead of negation
// This initial offset is the same for [f,g] and [u,v] compositions.
// Save it in stable registers for the [u,v] part and do [f,g] first.

        and     x0, m00, s00
        and     x1, m01, s01
        add     car0, x0, x1

        and     x0, m10, s10
        and     x1, m11, s11
        add     car1, x0, x1

// Now the computation of the updated f and g values. This maintains a
// 2-word carry between stages so we can conveniently insert the shift
// right by 59 before storing back, and not overwrite digits we need
// again of the old f and g values.
//
// Digit 0 of [f,g]

        ldr     x7, [f]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x4, car0, x0
        adc     x2, xzr, x1
        ldr     x8, [g]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x4, x4, x0
        adc     x2, x2, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x5, car1, x0
        adc     x3, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x5, x5, x0
        adc     x3, x3, x1

// Digit 1 of [f,g]

        ldr     x7, [f+N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [g+N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        adc     x6, x6, x1
        extr    x4, x2, x4, #59
        str     x4, [f]

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x3, x3, x0
        adc     x4, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x3, x3, x0
        adc     x4, x4, x1
        extr    x5, x3, x5, #59
        str     x5, [g]

// Digit 2 of [f,g]

        ldr     x7, [f+2*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [g+2*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x6, x6, x0
        adc     x5, x5, x1
        extr    x2, x6, x2, #59
        str     x2, [f+N]

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x4, x4, x0
        adc     x2, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x4, x4, x0
        adc     x2, x2, x1
        extr    x3, x4, x3, #59
        str     x3, [g+N]

// Digit 3 of [f,g]

        ldr     x7, [f+3*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x5, x5, x0
        adc     x3, xzr, x1
        ldr     x8, [g+3*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x5, x5, x0
        adc     x3, x3, x1
        extr    x6, x5, x6, #59
        str     x6, [f+2*N]

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x2, x2, x0
        adc     x6, x6, x1
        extr    x4, x2, x4, #59
        str     x4, [g+2*N]

// Digit 4 of [f,g]

        ldr     x7, [f+4*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x3, x3, x0
        adc     x4, xzr, x1
        ldr     x8, [g+4*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x3, x3, x0
        adc     x4, x4, x1
        extr    x5, x3, x5, #59
        str     x5, [f+3*N]

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x6, x6, x0
        adc     x5, x5, x1
        extr    x2, x6, x2, #59
        str     x2, [g+3*N]

// Digit 5 of [f,g]

        ldr     x7, [f+5*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x4, x4, x0
        adc     x2, xzr, x1
        ldr     x8, [g+5*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x4, x4, x0
        adc     x2, x2, x1
        extr    x3, x4, x3, #59
        str     x3, [f+4*N]

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x5, x5, x0
        adc     x3, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x5, x5, x0
        adc     x3, x3, x1
        extr    x6, x5, x6, #59
        str     x6, [g+4*N]

// Digits 6 and 7 of [f,g]

        ldr     x7, [f+6*N]
        eor     x1, x7, s00
        ldr     x23, [f+7*N]
        eor     x6, x23, s00
        and     x6, x6, m00
        neg     x6, x6
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, x6, x1
        ldr     x8, [g+6*N]
        eor     x1, x8, s01
        ldr     x24, [g+7*N]
        eor     x0, x24, s01
        and     x0, x0, m01
        sub     x6, x6, x0
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        adc     x6, x6, x1
        extr    x4, x2, x4, #59
        str     x4, [f+5*N]
        extr    x2, x6, x2, #59
        str     x2, [f+6*N]
        asr     x6, x6, #59
        str     x6, [f+7*N]

        eor     x1, x7, s10
        eor     x4, x23, s10
        and     x4, x4, m10
        neg     x4, x4
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x3, x3, x0
        adc     x4, x4, x1
        eor     x1, x8, s11
        eor     x0, x24, s11
        and     x0, x0, m11
        sub     x4, x4, x0
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x3, x3, x0
        adc     x4, x4, x1
        extr    x5, x3, x5, #59
        str     x5, [g+5*N]
        extr    x3, x4, x3, #59
        str     x3, [g+6*N]
        asr     x4, x4, #59
        str     x4, [g+7*N]

// Now the computation of the updated u and v values and their
// Montgomery reductions. A very similar accumulation except that
// the top words of u and v are unsigned and we don't shift.
//
// Digit 0 of [u,v]

        ldr     x7, [u]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x4, car0, x0
        adc     x2, xzr, x1
        ldr     x8, [v]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x4, x4, x0
        str     x4, [u]
        adc     x2, x2, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x5, car1, x0
        adc     x3, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x5, x5, x0
        str     x5, [v]
        adc     x3, x3, x1

// Digit 1 of [u,v]

        ldr     x7, [u+N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [v+N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        str     x2, [u+N]
        adc     x6, x6, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x3, x3, x0
        adc     x4, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x3, x3, x0
        str     x3, [v+N]
        adc     x4, x4, x1

// Digit 2 of [u,v]

        ldr     x7, [u+2*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [v+2*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x6, x6, x0
        str     x6, [u+2*N]
        adc     x5, x5, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x4, x4, x0
        adc     x2, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x4, x4, x0
        str     x4, [v+2*N]
        adc     x2, x2, x1

// Digit 3 of [u,v]

        ldr     x7, [u+3*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x5, x5, x0
        adc     x3, xzr, x1
        ldr     x8, [v+3*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x5, x5, x0
        str     x5, [u+3*N]
        adc     x3, x3, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x2, x2, x0
        str     x2, [v+3*N]
        adc     x6, x6, x1

// Digit 4 of [u,v]

        ldr     x7, [u+4*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x3, x3, x0
        adc     x4, xzr, x1
        ldr     x8, [v+4*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x3, x3, x0
        str     x3, [u+4*N]
        adc     x4, x4, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x6, x6, x0
        str     x6, [v+4*N]
        adc     x5, x5, x1

// Digit 5 of [u,v]

        ldr     x7, [u+5*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x4, x4, x0
        adc     x2, xzr, x1
        ldr     x8, [v+5*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x4, x4, x0
        str     x4, [u+5*N]
        adc     x2, x2, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x5, x5, x0
        adc     x3, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x5, x5, x0
        str     x5, [v+5*N]
        adc     x3, x3, x1

// Digits 6 and 7 of [u,v] (top is unsigned)

        ldr     x7, [u+6*N]
        eor     x1, x7, s00
        and     x6, s00, m00
        neg     x6, x6
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, x6, x1
        ldr     x8, [v+6*N]
        eor     x1, x8, s01
        and     x0, s01, m01
        sub     x6, x6, x0
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        str     x2, [u+6*N]
        adc     x6, x6, x1
        str     x6, [u+7*N]

        eor     x1, x7, s10
        and     x4, s10, m10
        neg     x4, x4
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x3, x3, x0
        adc     x4, x4, x1
        eor     x1, x8, s11
        and     x0, s11, m11
        sub     x4, x4, x0
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x3, x3, x0
        str     x3, [v+6*N]
        adc     x4, x4, x1
        str     x4, [v+7*N]

// Montgomery reduction of u

        ldp     x0, x1, [u]
        ldp     x2, x3, [u+16]
        ldp     x4, x5, [u+32]
        ldp     x6, x7, [u+48]
        amontred(x7,x6,x5,x4,x3,x2,x1,x0, x10,x9,x8)
        stp     x1, x2, [u]
        stp     x3, x4, [u+16]
        stp     x5, x6, [u+32]
        str     x7, [u+48]

// Montgomery reduction of v

        ldp     x0, x1, [v]
        ldp     x2, x3, [v+16]
        ldp     x4, x5, [v+32]
        ldp     x6, x7, [v+48]
        amontred(x7,x6,x5,x4,x3,x2,x1,x0, x10,x9,x8)
        stp     x1, x2, [v]
        stp     x3, x4, [v+16]
        stp     x5, x6, [v+32]
        str     x7, [v+48]

Lbignum_inv_p448_midloop:

        mov     x1, d
        ldr     x2, [f]
        ldr     x3, [g]
        divstep59()
        mov     d, x1

// Next iteration

        subs    i, i, #1
        bne     Lbignum_inv_p448_loop

// The 18th and last iteration does not need anything except the
// u value and the sign of f; the latter can be obtained from the
// lowest word of f. So it's done differently from the main loop.
// Find the sign of the new f. For this we just need one digit
// since we know (for in-scope cases) that f is either +1 or -1.
// We don't explicitly shift right by 59 either, but looking at
// bit 63 (or any bit >= 60) of the unshifted result is enough
// to distinguish -1 from +1; this is then made into a mask.

        ldr     x0, [f]
        ldr     x1, [g]
        mul     x0, x0, m00
        madd    x1, x1, m01, x0
        asr     x0, x1, #63

// Now separate out the matrix into sign-magnitude pairs
// and adjust each one based on the sign of f.
//
// Note that at this point we expect |f|=1 and we got its
// sign above, so then since [f,0] == x * [u,v] (mod p_448)
// we want to flip the sign of u according to that of f.

        cmp     m00, xzr
        csetm   s00, mi
        cneg    m00, m00, mi
        eor     s00, s00, x0

        cmp     m01, xzr
        csetm   s01, mi
        cneg    m01, m01, mi
        eor     s01, s01, x0

        cmp     m10, xzr
        csetm   s10, mi
        cneg    m10, m10, mi
        eor     s10, s10, x0

        cmp     m11, xzr
        csetm   s11, mi
        cneg    m11, m11, mi
        eor     s11, s11, x0

// Adjust the initial value to allow for complement instead of negation

        and     x0, m00, s00
        and     x1, m01, s01
        add     car0, x0, x1

// Digit 0 of [u]

        ldr     x7, [u]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x4, car0, x0
        adc     x2, xzr, x1
        ldr     x8, [v]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x4, x4, x0
        str     x4, [u]
        adc     x2, x2, x1

// Digit 1 of [u]

        ldr     x7, [u+N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [v+N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        str     x2, [u+N]
        adc     x6, x6, x1

// Digit 2 of [u]

        ldr     x7, [u+2*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [v+2*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x6, x6, x0
        str     x6, [u+2*N]
        adc     x5, x5, x1

// Digit 3 of [u]

        ldr     x7, [u+3*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x5, x5, x0
        adc     x3, xzr, x1
        ldr     x8, [v+3*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x5, x5, x0
        str     x5, [u+3*N]
        adc     x3, x3, x1

// Digit 4 of [u]

        ldr     x7, [u+4*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x3, x3, x0
        adc     x4, xzr, x1
        ldr     x8, [v+4*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x3, x3, x0
        str     x3, [u+4*N]
        adc     x4, x4, x1

// Digit 5 of [u]

        ldr     x7, [u+5*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x4, x4, x0
        adc     x2, xzr, x1
        ldr     x8, [v+5*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x4, x4, x0
        str     x4, [u+5*N]
        adc     x2, x2, x1

// Digits 6 and 7 of [u] (top is unsigned)

        ldr     x7, [u+6*N]
        eor     x1, x7, s00
        and     x6, s00, m00
        neg     x6, x6
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, x6, x1
        ldr     x8, [v+6*N]
        eor     x1, x8, s01
        and     x0, s01, m01
        sub     x6, x6, x0
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        str     x2, [u+6*N]
        adc     x6, x6, x1
        str     x6, [u+7*N]

// Montgomery reduction of u. This needs to be strict not "almost"
// so it is followed by an optional subtraction of p_448

        ldp     x10, x0, [u]
        ldp     x1, x2, [u+16]
        ldp     x3, x4, [u+32]
        ldp     x5, x6, [u+48]
        amontred(x6,x5,x4,x3,x2,x1,x0,x10, x9,x8,x7)

        mov     x10, #0xffffffffffffffff
        mov     x11, #0xfffffffeffffffff
        subs    x12, x0, x10
        sbcs    x13, x1, x10
        sbcs    x14, x2, x10
        sbcs    x15, x3, x11
        sbcs    x16, x4, x10
        sbcs    x17, x5, x10
        sbcs    x9, x6, x10

        csel    x0, x0, x12, cc
        csel    x1, x1, x13, cc
        csel    x2, x2, x14, cc
        csel    x3, x3, x15, cc
        csel    x4, x4, x16, cc
        csel    x5, x5, x17, cc
        csel    x6, x6, x9, cc

// Store it back to the final output

        stp     x0, x1, [res]
        stp     x2, x3, [res, #16]
        stp     x4, x5, [res, #32]
        str     x6, [res, #48]

// Restore stack and registers

        CFI_INC_SP(NSPACE)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_inv_p448)
S2N_BN_SIZE_DIRECTIVE(bignum_inv_p448_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
