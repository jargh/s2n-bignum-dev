// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Multiply-add modulo the order of the edwards448 basepoint
// Inputs x[7], y[7], c[7]; output z[7]
//
//    extern void bignum_madd_n448(uint64_t z[static 7],
//                                 const uint64_t x[static 7],
//                                 const uint64_t y[static 7],
//                                 const uint64_t c[static 7]);
//
// Performs z := (x * y + c) mod n_448, where the modulus is
// n_448 = 2^446 - 13818066809895115352007386748515426880336692474882178609894547503885,
// the order of the edwards448 basepoint. The result z and the inputs x, y
// and c are all 7 digits (448 bits).
//
// Standard ARM ABI: X0 = z, X1 = x, X2 = y, X3 = c
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_madd_n448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_madd_n448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_madd_n448)
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_madd_n448_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_madd_n448_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_madd_n448_alt)
        .text
        .balign 4

#define z x0
#define x x1
#define y x2
#define c x3

// The digits of x, and two registers for digits of y

#define a0 x4
#define a1 x5
#define a2 x6
#define a3 x7
#define a4 x8
#define a5 x9
#define a6 x10

#define b0 x11
#define b1 x12

// The 14 digits of the product x * y + c

#define p0 x13
#define p1 x14
#define p2 x15
#define p3 x16
#define p4 x17
#define p5 x19
#define p6 x20
#define p7 x21
#define p8 x22
#define p9 x23
#define p10 x24
#define p11 x25
#define p12 x26
#define p13 x27

// Temporaries for the multiplication, re-using the x and c pointers

#define u0 x1
#define u1 x3

// The four digits of 4 * c = 2^448 mod n_448 < 2^226, used in the
// reduction steps, and later the digits of c itself, where c here means
// 2^446 - n_448 < 2^224 (not the addend). They re-use a0,...,a3, since
// x is no longer needed by then.

#define k0 x4
#define k1 x5
#define k2 x6
#define k3 x7

#define c0 x4
#define c1 x5
#define c2 x6
#define c3 x7

// Temporaries for the reduction steps, re-using a4,...,a6, b0 and b1

#define t0 x8
#define t1 x9
#define t2 x10
#define t3 x11
#define t4 x12

// Aliases for the final reduction

#define q x8
#define h0 x9
#define h1 x10
#define h2 x11
#define h3 x12
#define t x1

// Loading large constants

#define movbig(nn,n3,n2,n1,n0)                                      \
        movz    nn, n0 __LF                                         \
        movk    nn, n1, lsl #16 __LF                                \
        movk    nn, n2, lsl #32 __LF                                \
        movk    nn, n3, lsl #48

// One step of reduction, folding the top digit h = m6 of the 7-digit state
// [m6;m5;m4;m3;m2;m1;m0] into the 7 digits below it, which are the rest of
// the state and the next digit w, using 2^448 == 4 * c (mod n_448). Thus
// [m5;m4;m3;m2;m1;m0;w] + h * 4 * c is formed in place, and if that
// carries out of 448 bits, 4 * c is added back to the bottom 5 digits
// (since the result without the carry is then < 2^290 it can't carry
// further). The new state is [m5;m4;m3;m2;m1;m0;w] and m6 is spoilt.

#define lazystep(m6,m5,m4,m3,m2,m1,m0,w)                            \
        mul     t0, m6, k0 __LF                                     \
        umulh   t1, m6, k0 __LF                                     \
        mul     t4, m6, k1 __LF                                     \
        umulh   t2, m6, k1 __LF                                     \
        adds    t1, t1, t4 __LF                                     \
        mul     t4, m6, k2 __LF                                     \
        umulh   t3, m6, k2 __LF                                     \
        adcs    t2, t2, t4 __LF                                     \
        mul     t4, m6, k3 __LF                                     \
        umulh   m6, m6, k3 __LF                                     \
        adcs    t3, t3, t4 __LF                                     \
        adc     m6, m6, xzr __LF                                    \
        adds    w, w, t0 __LF                                       \
        adcs    m0, m0, t1 __LF                                     \
        adcs    m1, m1, t2 __LF                                     \
        adcs    m2, m2, t3 __LF                                     \
        adcs    m3, m3, m6 __LF                                     \
        adcs    m4, m4, xzr __LF                                    \
        adcs    m5, m5, xzr __LF                                    \
        csel    t0, k0, xzr, cs __LF                                \
        csel    t1, k1, xzr, cs __LF                                \
        csel    t2, k2, xzr, cs __LF                                \
        csel    t3, k3, xzr, cs __LF                                \
        adds    w, w, t0 __LF                                       \
        adcs    m0, m0, t1 __LF                                     \
        adcs    m1, m1, t2 __LF                                     \
        adcs    m2, m2, t3 __LF                                     \
        adc     m3, m3, xzr

S2N_BN_SYMBOL(bignum_madd_n448):

S2N_BN_SYMBOL(bignum_madd_n448_alt):
        CFI_START

// Save registers

        CFI_PUSH2N(x19,x20,80)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE2X(x25,x26,48,56)
        CFI_STACKSAVE1Z(x27,64)

// Load the digits of x, the first two digits of y, and the digits of c
// as the initial accumulator [p6;...;p0]

        ldp     a0, a1, [x]
        ldp     a2, a3, [x, #16]
        ldp     a4, a5, [x, #32]
        ldr     a6, [x, #48]
        ldp     b0, b1, [y]
        ldp     p0, p1, [c]
        ldp     p2, p3, [c, #16]
        ldp     p4, p5, [c, #32]
        ldr     p6, [c, #48]

// The 7x7 multiply-add x * y + c, by rows, each adding x * y[i] using two
// carry chains, one for the low and one for the high parts of the
// products. This gives the 14-digit product [p13;...;p0].

// Row 0, adding x * y[0] to [p6;...;p0], with p7 new

        mul     u0, a0, b0
        mul     u1, a1, b0
        adds    p0, p0, u0
        mul     u0, a2, b0
        adcs    p1, p1, u1
        mul     u1, a3, b0
        adcs    p2, p2, u0
        mul     u0, a4, b0
        adcs    p3, p3, u1
        mul     u1, a5, b0
        adcs    p4, p4, u0
        mul     u0, a6, b0
        adcs    p5, p5, u1
        umulh   u1, a0, b0
        adcs    p6, p6, u0
        umulh   u0, a1, b0
        adc     p7, xzr, xzr
        adds    p1, p1, u1
        umulh   u1, a2, b0
        adcs    p2, p2, u0
        umulh   u0, a3, b0
        adcs    p3, p3, u1
        umulh   u1, a4, b0
        adcs    p4, p4, u0
        umulh   u0, a5, b0
        adcs    p5, p5, u1
        umulh   u1, a6, b0
        adcs    p6, p6, u0
        adc     p7, p7, u1

// Row 1, adding x * y[1] to [p7;...;p1], with p8 new

        mul     u0, a0, b1
        mul     u1, a1, b1
        adds    p1, p1, u0
        mul     u0, a2, b1
        adcs    p2, p2, u1
        mul     u1, a3, b1
        adcs    p3, p3, u0
        mul     u0, a4, b1
        adcs    p4, p4, u1
        mul     u1, a5, b1
        adcs    p5, p5, u0
        mul     u0, a6, b1
        adcs    p6, p6, u1
        umulh   u1, a0, b1
        adcs    p7, p7, u0
        umulh   u0, a1, b1
        adc     p8, xzr, xzr
        adds    p2, p2, u1
        umulh   u1, a2, b1
        adcs    p3, p3, u0
        umulh   u0, a3, b1
        adcs    p4, p4, u1
        umulh   u1, a4, b1
        adcs    p5, p5, u0
        umulh   u0, a5, b1
        adcs    p6, p6, u1
        umulh   u1, a6, b1
        adcs    p7, p7, u0
        adc     p8, p8, u1

// Row 2, adding x * y[2] to [p8;...;p2], with p9 new

        ldp     b0, b1, [y, #16]
        mul     u0, a0, b0
        mul     u1, a1, b0
        adds    p2, p2, u0
        mul     u0, a2, b0
        adcs    p3, p3, u1
        mul     u1, a3, b0
        adcs    p4, p4, u0
        mul     u0, a4, b0
        adcs    p5, p5, u1
        mul     u1, a5, b0
        adcs    p6, p6, u0
        mul     u0, a6, b0
        adcs    p7, p7, u1
        umulh   u1, a0, b0
        adcs    p8, p8, u0
        umulh   u0, a1, b0
        adc     p9, xzr, xzr
        adds    p3, p3, u1
        umulh   u1, a2, b0
        adcs    p4, p4, u0
        umulh   u0, a3, b0
        adcs    p5, p5, u1
        umulh   u1, a4, b0
        adcs    p6, p6, u0
        umulh   u0, a5, b0
        adcs    p7, p7, u1
        umulh   u1, a6, b0
        adcs    p8, p8, u0
        adc     p9, p9, u1

// Row 3, adding x * y[3] to [p9;...;p3], with p10 new

        mul     u0, a0, b1
        mul     u1, a1, b1
        adds    p3, p3, u0
        mul     u0, a2, b1
        adcs    p4, p4, u1
        mul     u1, a3, b1
        adcs    p5, p5, u0
        mul     u0, a4, b1
        adcs    p6, p6, u1
        mul     u1, a5, b1
        adcs    p7, p7, u0
        mul     u0, a6, b1
        adcs    p8, p8, u1
        umulh   u1, a0, b1
        adcs    p9, p9, u0
        umulh   u0, a1, b1
        adc     p10, xzr, xzr
        adds    p4, p4, u1
        umulh   u1, a2, b1
        adcs    p5, p5, u0
        umulh   u0, a3, b1
        adcs    p6, p6, u1
        umulh   u1, a4, b1
        adcs    p7, p7, u0
        umulh   u0, a5, b1
        adcs    p8, p8, u1
        umulh   u1, a6, b1
        adcs    p9, p9, u0
        adc     p10, p10, u1

// Row 4, adding x * y[4] to [p10;...;p4], with p11 new

        ldp     b0, b1, [y, #32]
        mul     u0, a0, b0
        mul     u1, a1, b0
        adds    p4, p4, u0
        mul     u0, a2, b0
        adcs    p5, p5, u1
        mul     u1, a3, b0
        adcs    p6, p6, u0
        mul     u0, a4, b0
        adcs    p7, p7, u1
        mul     u1, a5, b0
        adcs    p8, p8, u0
        mul     u0, a6, b0
        adcs    p9, p9, u1
        umulh   u1, a0, b0
        adcs    p10, p10, u0
        umulh   u0, a1, b0
        adc     p11, xzr, xzr
        adds    p5, p5, u1
        umulh   u1, a2, b0
        adcs    p6, p6, u0
        umulh   u0, a3, b0
        adcs    p7, p7, u1
        umulh   u1, a4, b0
        adcs    p8, p8, u0
        umulh   u0, a5, b0
        adcs    p9, p9, u1
        umulh   u1, a6, b0
        adcs    p10, p10, u0
        adc     p11, p11, u1

// Row 5, adding x * y[5] to [p11;...;p5], with p12 new

        mul     u0, a0, b1
        mul     u1, a1, b1
        adds    p5, p5, u0
        mul     u0, a2, b1
        adcs    p6, p6, u1
        mul     u1, a3, b1
        adcs    p7, p7, u0
        mul     u0, a4, b1
        adcs    p8, p8, u1
        mul     u1, a5, b1
        adcs    p9, p9, u0
        mul     u0, a6, b1
        adcs    p10, p10, u1
        umulh   u1, a0, b1
        adcs    p11, p11, u0
        umulh   u0, a1, b1
        adc     p12, xzr, xzr
        adds    p6, p6, u1
        umulh   u1, a2, b1
        adcs    p7, p7, u0
        umulh   u0, a3, b1
        adcs    p8, p8, u1
        umulh   u1, a4, b1
        adcs    p9, p9, u0
        umulh   u0, a5, b1
        adcs    p10, p10, u1
        umulh   u1, a6, b1
        adcs    p11, p11, u0
        adc     p12, p12, u1

// Row 6, adding x * y[6] to [p12;...;p6], with p13 new

        ldr     b0, [y, #48]
        mul     u0, a0, b0
        mul     u1, a1, b0
        adds    p6, p6, u0
        mul     u0, a2, b0
        adcs    p7, p7, u1
        mul     u1, a3, b0
        adcs    p8, p8, u0
        mul     u0, a4, b0
        adcs    p9, p9, u1
        mul     u1, a5, b0
        adcs    p10, p10, u0
        mul     u0, a6, b0
        adcs    p11, p11, u1
        umulh   u1, a0, b0
        adcs    p12, p12, u0
        umulh   u0, a1, b0
        adc     p13, xzr, xzr
        adds    p7, p7, u1
        umulh   u1, a2, b0
        adcs    p8, p8, u0
        umulh   u0, a3, b0
        adcs    p9, p9, u1
        umulh   u1, a4, b0
        adcs    p10, p10, u0
        umulh   u0, a5, b0
        adcs    p11, p11, u1
        umulh   u1, a6, b0
        adcs    p12, p12, u0
        adc     p13, p13, u1

// Now x * y + c = 2^448 * h + l with the low half l = [p6;...;p0] and the
// high half h = [p13;...;p7]. Fold in the digits of l from the top down,
// keeping a 7-digit state congruent modulo n_448. First load the four
// digits of 4 * c = 2^448 mod n_448.

        movbig( k0, #0x721c, #0xf5b5, #0x529e, #0xec34)
        movbig( k1, #0x7a4c, #0xf635, #0xc8e9, #0xc2ab)
        movbig( k2, #0xeec4, #0x92d9, #0x44a7, #0x25bf)
        movz    k3, #0x7058
        movk    k3, #0x0cd7, lsl #16
        movk    k3, #0x0002, lsl #32

        lazystep(p13,p12,p11,p10,p9,p8,p7,p6)
        lazystep(p12,p11,p10,p9,p8,p7,p6,p5)
        lazystep(p11,p10,p9,p8,p7,p6,p5,p4)
        lazystep(p10,p9,p8,p7,p6,p5,p4,p3)
        lazystep(p9,p8,p7,p6,p5,p4,p3,p2)
        lazystep(p8,p7,p6,p5,p4,p3,p2,p1)
        lazystep(p7,p6,p5,p4,p3,p2,p1,p0)

// Final reduction of the state r = [p6;p5;p4;p3;p2;p1;p0] modulo n_448,
// which is arbitrary but < 2^448. First get the digits of c = (4 * c) / 4.

        extr    c0, k1, k0, #2
        extr    c1, k2, k1, #2
        extr    c2, k3, k2, #2
        lsr     c3, k3, #2

// Get the quotient q = floor(r / 2^446) <= 3 from the top digit, and
// reduce the top digit so that [p6;...;p0] = r mod 2^446

        lsr     q, p6, #62
        and     p6, p6, #0x3fffffffffffffff

// Form [h3;h2;h1;h0] = q * c < 2^226

        mul     h0, q, c0
        umulh   h1, q, c0
        mul     t, q, c1
        umulh   h2, q, c1
        adds    h1, h1, t
        mul     t, q, c2
        umulh   h3, q, c2
        adcs    h2, h2, t
        mul     t, q, c3
        adc     h3, h3, t

// Add it to r mod 2^446, giving [p6;...;p0] = v where v = r - q * n_448
// < 2^446 + 3 * c, so r mod n_448 is v or v - n_448.

        adds    p0, p0, h0
        adcs    p1, p1, h1
        adcs    p2, p2, h2
        adcs    p3, p3, h3
        adcs    p4, p4, xzr
        adcs    p5, p5, xzr
        adc     p6, p6, xzr

// Form [h2;h1;h0;c3;c2;c1;c0] = v + (2^448 - n_448) mod 2^448 where
// 2^448 - n_448 = 3 * 2^446 + c, with CF set exactly if v >= n_448, in
// which case it is v - n_448.

        mov     t, #0xc000000000000000
        adds    c0, p0, c0
        adcs    c1, p1, c1
        adcs    c2, p2, c2
        adcs    c3, p3, c3
        adcs    h0, p4, xzr
        adcs    h1, p5, xzr
        adcs    h2, p6, t

// Select the right one and write back

        csel    p0, c0, p0, cs
        csel    p1, c1, p1, cs
        csel    p2, c2, p2, cs
        csel    p3, c3, p3, cs
        csel    p4, h0, p4, cs
        csel    p5, h1, p5, cs
        csel    p6, h2, p6, cs

        stp     p0, p1, [z]
        stp     p2, p3, [z, #16]
        stp     p4, p5, [z, #32]
        str     p6, [z, #48]

// Restore registers and return

        CFI_STACKLOAD1Z(x27,64)
        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,80)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_madd_n448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
