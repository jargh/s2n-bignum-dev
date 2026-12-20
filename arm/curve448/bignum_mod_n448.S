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
// Standard ARM ABI: X0 = z, X1 = k, X2 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mod_n448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mod_n448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mod_n448)
        .text
        .balign 4

#define z x0
#define k x1
#define x x2

// The 7-digit state [m6;m5;m4;m3;m2;m1;m0], finally the result

#define m0 x3
#define m1 x4
#define m2 x5
#define m3 x6
#define m4 x7
#define m5 x8
#define m6 x9

// The four digits of 4 * c = 2^448 mod n_448 < 2^226, where
// c = 2^446 - n_448 < 2^224, and later the digits of c itself

#define k0 x10
#define k1 x11
#define k2 x12
#define k3 x13

#define c0 x10
#define c1 x11
#define c2 x12
#define c3 x13

// Temporaries

#define t0 x14
#define t1 x15
#define t2 x16
#define t3 x17
#define t4 x19
#define t5 x20

// Aliases for the final reduction

#define q x14
#define h0 x15
#define h1 x16
#define h2 x17
#define h3 x19
#define t x20

// Loading large constants

#define movbig(nn,n3,n2,n1,n0)                                      \
        movz    nn, n0 __LF                                         \
        movk    nn, n1, lsl #16 __LF                                \
        movk    nn, n2, lsl #32 __LF                                \
        movk    nn, n3, lsl #48

S2N_BN_SYMBOL(bignum_mod_n448):
        CFI_START

// Save extra registers

        CFI_PUSH2(x19,x20)

// If the input is shorter than 7 digits then x < 2^384 < n_448 already,
// so just copy it, padding with zeros. Otherwise go to the main path.

        cmp     k, #7
        bcs     Lbignum_mod_n448_main

        mov     m0, xzr
        mov     m1, xzr
        mov     m2, xzr
        mov     m3, xzr
        mov     m4, xzr
        mov     m5, xzr
        mov     m6, xzr

        cbz     k, Lbignum_mod_n448_writeback
        ldr     m0, [x]
        subs    k, k, #1
        beq     Lbignum_mod_n448_writeback
        ldr     m1, [x, #8]
        subs    k, k, #1
        beq     Lbignum_mod_n448_writeback
        ldr     m2, [x, #16]
        subs    k, k, #1
        beq     Lbignum_mod_n448_writeback
        ldr     m3, [x, #24]
        subs    k, k, #1
        beq     Lbignum_mod_n448_writeback
        ldr     m4, [x, #32]
        subs    k, k, #1
        beq     Lbignum_mod_n448_writeback
        ldr     m5, [x, #40]
        b       Lbignum_mod_n448_writeback

// Load the top 7 digits and reduce k by 7. This [m6;m5;m4;m3;m2;m1;m0]
// is the initial state. The state is only kept congruent to the
// corresponding part of x modulo n_448, and is fully reduced at the end.

Lbignum_mod_n448_main:

        sub     k, k, #7
        lsl     t0, k, #3
        add     t0, t0, x
        ldp     m0, m1, [t0]
        ldp     m2, m3, [t0, #16]
        ldp     m4, m5, [t0, #32]
        ldr     m6, [t0, #48]

// Load the four digits of 4 * c

        movbig( k0, #0x721c, #0xf5b5, #0x529e, #0xec34)
        movbig( k1, #0x7a4c, #0xf635, #0xc8e9, #0xc2ab)
        movbig( k2, #0xeec4, #0x92d9, #0x44a7, #0x25bf)
        movz    k3, #0x7058
        movk    k3, #0x0cd7, lsl #16
        movk    k3, #0x0002, lsl #32

// Now do k-7 iterations of folding in the next digit

        cbz     k, Lbignum_mod_n448_final

Lbignum_mod_n448_loop:

// The new value is 2^64 * m + w where m = [m6;...;m0] is the state and w
// the next digit. Since 2^448 == 4 * c (mod n_448) we fold the top digit
// h = m6 back, forming [m5;...;m0;w] + h * 4 * c. First get the product
// [t4;t3;t2;t1;t0] = h * 4 * c.

        mul     t0, m6, k0
        umulh   t1, m6, k0
        mul     t5, m6, k1
        umulh   t2, m6, k1
        adds    t1, t1, t5
        mul     t5, m6, k2
        umulh   t3, m6, k2
        adcs    t2, t2, t5
        mul     t5, m6, k3
        umulh   t4, m6, k3
        adcs    t3, t3, t5
        adc     t4, t4, xzr

// Decrement k and load the next digit w

        sub     k, k, #1
        ldr     t5, [x, k, lsl #3]

// Add the product to [m5;m4;m3;m2;m1;m0;w], giving
// [m6;t5;t4;t3;t2;t1;t0] + 2^448 * CF

        adds    t0, t5, t0
        adcs    t1, m0, t1
        adcs    t2, m1, t2
        adcs    t3, m2, t3
        adcs    t4, m3, t4
        adcs    t5, m4, xzr
        adcs    m6, m5, xzr

// If there was a carry, fold it back by adding 4 * c to the bottom 5
// digits. In that case the sum without the carry is < 2^290, so this
// cannot carry out of 5 digits. Put the new state in place and loop.

        csel    m0, k0, xzr, cs
        csel    m1, k1, xzr, cs
        csel    m2, k2, xzr, cs
        csel    m3, k3, xzr, cs
        adds    m0, t0, m0
        adcs    m1, t1, m1
        adcs    m2, t2, m2
        adcs    m3, t3, m3
        adc     m4, t4, xzr
        mov     m5, t5

        cbnz    k, Lbignum_mod_n448_loop

// Final reduction of the state r = [m6;m5;m4;m3;m2;m1;m0] modulo n_448,
// which is arbitrary but < 2^448. First get the digits of c = (4 * c) / 4.

Lbignum_mod_n448_final:

        extr    c0, k1, k0, #2
        extr    c1, k2, k1, #2
        extr    c2, k3, k2, #2
        lsr     c3, k3, #2

// Get the quotient q = floor(r / 2^446) <= 3 from the top digit, and
// reduce the top digit so that [m6;...;m0] = r mod 2^446

        lsr     q, m6, #62
        and     m6, m6, #0x3fffffffffffffff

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

// Add it to r mod 2^446, giving [m6;...;m0] = v where v = r - q * n_448
// < 2^446 + 3 * c, so r mod n_448 is v or v - n_448.

        adds    m0, m0, h0
        adcs    m1, m1, h1
        adcs    m2, m2, h2
        adcs    m3, m3, h3
        adcs    m4, m4, xzr
        adcs    m5, m5, xzr
        adc     m6, m6, xzr

// Form [h2;h1;h0;c3;c2;c1;c0] = v + (2^448 - n_448) mod 2^448 where
// 2^448 - n_448 = 3 * 2^446 + c, with CF set exactly if v >= n_448, in
// which case it is v - n_448.

        mov     t, #0xc000000000000000
        adds    c0, m0, c0
        adcs    c1, m1, c1
        adcs    c2, m2, c2
        adcs    c3, m3, c3
        adcs    h0, m4, xzr
        adcs    h1, m5, xzr
        adcs    h2, m6, t

// Select the right one

        csel    m0, c0, m0, cs
        csel    m1, c1, m1, cs
        csel    m2, c2, m2, cs
        csel    m3, c3, m3, cs
        csel    m4, h0, m4, cs
        csel    m5, h1, m5, cs
        csel    m6, h2, m6, cs

// Write back [m6;m5;m4;m3;m2;m1;m0], restore registers and return

Lbignum_mod_n448_writeback:

        stp     m0, m1, [z]
        stp     m2, m3, [z, #16]
        stp     m4, m5, [z, #32]
        str     m6, [z, #48]

        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_mod_n448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
