// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Montgomery-Jacobian form scalar multiplication for the P-256 generator
// Input scalar[4]; output res[12]
//
// extern void p256_montjscalarmulbase_alt
//   (uint64_t res[static 12],const uint64_t scalar[static 4]);
//
// Given a scalar n, returns a representation of n * G where G is the
// standard generator of the NIST elliptic curve P-256. The output is in
// Jacobian form with its coordinates in the Montgomery domain, like
// p256_montjscalarmul_alt: if priming indicates Montgomery form, i.e.
// x' = (2^256 * x) mod p_256, the triple (x',y',z') represents the affine
// point (x/z^2,y/z^3) when z' is nonzero or the point at infinity (group
// identity) if z' = 0. The coordinates are reduced mod p_256. Any 256-bit
// scalar can be used (it is reduced mod n_256 first). If the result is the
// point at infinity (the scalar is a multiple of n_256) then the output
// has z coordinate zero.
//
// The method is a signed comb with four tables and eight columns, with
// all 32 table lookups done at once by byte-plane TBL selection:
//
//  - The scalar is reduced to k = n mod n_256. If k is even it is replaced
//    by K = n_256 - k and the result is negated at the end, else K = k, so
//    K is odd and 1 <= K <= n_256.
//
//  - With B = (K - 1) / 2 + 2^255, K = sum_i (2 * B_i - 1) * 2^i over the
//    256 bits B_i (i = 0..255), a representation with all digits +1 or -1.
//    Bit i = 64 * s + 8 * u + j of B is tooth u (0..7) of column j (0..7)
//    in table s (0..3), so table s uses the bits of word s of B.
//
//  - Column j contributes 2^j * (T_0 + T_1 + T_2 + T_3) * G where, with
//    b_u the tooth bits, T_s = sum_u (2 * b_u - 1) * 2^(64*s+8*u).
//    Flipping all the bits negates T_s, so table s holds only the 128
//    points with b_7 = 1: entry e (bits e_0..e_6) of table s is the point
//    (2^(64*s+56) + sum_{u<7} (2 * e_u - 1) * 2^(64*s+8*u)) * G.
//    Each entry is stored as (x/2, y/2 + H) in the Montgomery domain,
//    where 2 * H = 2^256 - 1 mod p_256, so that the negated point is the
//    bitwise complement of the y part.
//
//  - The columns are accumulated by Horner's rule from the top: with A_j
//    and B_j the sums of the points looked up for column j in tables 0
//    and 1 and in tables 2 and 3, R_8 = 0 and R_j = 2 * R_(j+1) + A_j +
//    B_j, so that R_0 = K * G. The state after column j is the pair
//    U_j = R_(j+1) + A_j, V_j = R_(j+1) + B_j, and column j - 1 computes
//    U_j + V_j = R_j and adds A_(j-1) and B_(j-1) to it. All five
//    additions of a column share one denominator, and the state is two
//    points over the common Jacobian z coordinate W. In fact the state
//    holds -U_j and -V_j: column 7 negates its sums, the lower 7 columns
//    are looked up negated, and the final addition computes
//    -((-U_0) + (-V_0)) = R_0.
//
// No addition before the last is exceptional: the multipliers of G being
// added are signed-digit numbers in disjoint 8-bit blocks with odd lowest
// digits, so they are nonzero and distinct, and too small to be congruent
// mod n_256. The final addition gives the point at infinity exactly when
// K = n_256, i.e. n is a multiple of n_256, and then z = 0.
//
// The field operations are those of p256_montjmixadd_alt, except that the
// Montgomery reductions use shifts instead of multiplications, plus a
// Montgomery dot product (a * b + c * d) / 2^256 mod p_256 that shares
// one reduction between two products. The table lookups read the whole
// table, and the code has no data-dependent branches or memory addresses.
//
// Standard ARM ABI: X0 = res, X1 = scalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p256_montjscalarmulbase_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p256_montjscalarmulbase_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p256_montjscalarmulbase_alt)
        .text
        .balign 4

// Size of individual field elements

#define NUMSIZE 32

// Stack layout, after the register saves: 32 slots of NUMSIZE bytes for
// field elements (slots 0 .. 15 at sp, slots 16 .. 31 at x28 = sp + 512),
// the 32 table entries looked up (at sp + ENTRIES, entry s of column j at
// ENTRIES + 256 * j + 64 * s, the x part then the y part), the 4 index
// records for the table scan (32 bytes each, at sp + RECORDS), the flip
// flag and the saved result pointer.

#define ENTRIES 1024
#define RECORDS 3072
#define FLIPOFF 3200
#define RESOFF 3208
#define NSPACE 3216

// The state: the two points (xU,yU) and (xV,yV) over the common
// Jacobian z coordinate W, and the constant 2 * H, in the slots
// 0 .. 5

#define xU sp, #0
#define yU sp, #(1*NUMSIZE)
#define xV sp, #(2*NUMSIZE)
#define yV sp, #(3*NUMSIZE)
#define W sp, #(4*NUMSIZE)
#define H2 sp, #(5*NUMSIZE)

// The other slots, for temporaries, liveness-allocated separately in
// the first column, the loop body and the final addition

#define t6 sp, #(6*NUMSIZE)
#define t7 sp, #(7*NUMSIZE)
#define t8 sp, #(8*NUMSIZE)
#define t9 sp, #(9*NUMSIZE)
#define t10 sp, #(10*NUMSIZE)
#define t11 sp, #(11*NUMSIZE)
#define t12 sp, #(12*NUMSIZE)
#define t13 sp, #(13*NUMSIZE)
#define t14 sp, #(14*NUMSIZE)
#define t15 sp, #(15*NUMSIZE)
#define t16 x28, #0
#define t17 x28, #(1*NUMSIZE)
#define t18 x28, #(2*NUMSIZE)
#define t19 x28, #(3*NUMSIZE)

// The four entries (x_s,v_s) of the column being processed, at x26

#define x_0 x26, #0
#define v_0 x26, #32
#define x_1 x26, #64
#define v_1 x26, #96
#define x_2 x26, #128
#define v_2 x26, #160
#define x_3 x26, #192
#define v_3 x26, #224

// The result, at x29 at the end

#define resx x29, #0
#define resy x29, #32
#define resz x29, #64

// The Montgomery reduction step of bignum_deamont_p256: with w = d0, adds
// (2^256 - 2^224 + 2^192 + 2^96) * w to [d3;d2;d1;0] giving [d4;d3;d2;d1]
// (d4 is generated from zero; d0 is reused as a temporary, together with
// t0, t1 and t2). The product (2^64 - 2^32 + 1) * w is computed by shifts
// and a subtraction: [t2;t1] = 2^32 * w and [d0;t0] = (2^64 - 2^32 + 1) * w.
#define montreds(d4,d3,d2,d1,d0,t2,t1,t0)  \
        lsl     t1, d0, #32 __LF           \
        subs    t0, d0, t1 __LF            \
        lsr     t2, d0, #32 __LF           \
        sbc     d0, d0, t2 __LF            \
        adds    d1, d1, t1 __LF            \
        adcs    d2, d2, t2 __LF            \
        adcs    d3, d3, t0 __LF            \
        adc     d4, d0, xzr

// Corresponds to bignum_montmul_p256_alt except registers and except that
// the Montgomery reduction steps are montreds above. Uses x0 .. x17.
#define montmul_p256(P0,P1,P2)                       \
        ldp     x3, x4, [P1] __LF                    \
        ldp     x7, x8, [P2] __LF                    \
        mul     x12, x3, x7 __LF                     \
        umulh   x13, x3, x7 __LF                     \
        mul     x11, x3, x8 __LF                     \
        umulh   x14, x3, x8 __LF                     \
        adds    x13, x13, x11 __LF                   \
        ldp     x9, x10, [P2+16] __LF                \
        mul     x11, x3, x9 __LF                     \
        umulh   x0, x3, x9 __LF                      \
        adcs    x14, x14, x11 __LF                   \
        mul     x11, x3, x10 __LF                    \
        umulh   x1, x3, x10 __LF                     \
        adcs    x0, x0, x11 __LF                     \
        adc     x1, x1, xzr __LF                     \
        ldp     x5, x6, [P1+16] __LF                 \
        mul     x11, x4, x7 __LF                     \
        adds    x13, x13, x11 __LF                   \
        mul     x11, x4, x8 __LF                     \
        adcs    x14, x14, x11 __LF                   \
        mul     x11, x4, x9 __LF                     \
        adcs    x0, x0, x11 __LF                     \
        mul     x11, x4, x10 __LF                    \
        adcs    x1, x1, x11 __LF                     \
        umulh   x3, x4, x10 __LF                     \
        adc     x3, x3, xzr __LF                     \
        umulh   x11, x4, x7 __LF                     \
        adds    x14, x14, x11 __LF                   \
        umulh   x11, x4, x8 __LF                     \
        adcs    x0, x0, x11 __LF                     \
        umulh   x11, x4, x9 __LF                     \
        adcs    x1, x1, x11 __LF                     \
        adc     x3, x3, xzr __LF                     \
        mul     x11, x5, x7 __LF                     \
        adds    x14, x14, x11 __LF                   \
        mul     x11, x5, x8 __LF                     \
        adcs    x0, x0, x11 __LF                     \
        mul     x11, x5, x9 __LF                     \
        adcs    x1, x1, x11 __LF                     \
        mul     x11, x5, x10 __LF                    \
        adcs    x3, x3, x11 __LF                     \
        umulh   x4, x5, x10 __LF                     \
        adc     x4, x4, xzr __LF                     \
        umulh   x11, x5, x7 __LF                     \
        adds    x0, x0, x11 __LF                     \
        umulh   x11, x5, x8 __LF                     \
        adcs    x1, x1, x11 __LF                     \
        umulh   x11, x5, x9 __LF                     \
        adcs    x3, x3, x11 __LF                     \
        adc     x4, x4, xzr __LF                     \
        mul     x11, x6, x7 __LF                     \
        adds    x0, x0, x11 __LF                     \
        mul     x11, x6, x8 __LF                     \
        adcs    x1, x1, x11 __LF                     \
        mul     x11, x6, x9 __LF                     \
        adcs    x3, x3, x11 __LF                     \
        mul     x11, x6, x10 __LF                    \
        adcs    x4, x4, x11 __LF                     \
        umulh   x5, x6, x10 __LF                     \
        adc     x5, x5, xzr __LF                     \
        mov     x10, #0xffffffff00000001 __LF        \
        montreds(x12,x0,x14,x13,x12, x17,x15,x16) __LF\
        umulh   x11, x6, x7 __LF                     \
        adds    x1, x1, x11 __LF                     \
        umulh   x11, x6, x8 __LF                     \
        adcs    x3, x3, x11 __LF                     \
        umulh   x11, x6, x9 __LF                     \
        adcs    x4, x4, x11 __LF                     \
        adc     x5, x5, xzr __LF                     \
        montreds(x13,x12,x0,x14,x13, x17,x15,x16) __LF\
        montreds(x14,x13,x12,x0,x14, x17,x15,x16) __LF\
        montreds(x0,x14,x13,x12,x0, x17,x15,x16) __LF\
        adds    x12, x12, x1 __LF                    \
        adcs    x13, x13, x3 __LF                    \
        adcs    x14, x14, x4 __LF                    \
        adcs    x0, x0, x5 __LF                      \
        cset    x8, cs __LF                          \
        mov     x11, #0xffffffff __LF                \
        adds    x1, x12, #0x1 __LF                   \
        sbcs    x3, x13, x11 __LF                    \
        sbcs    x4, x14, xzr __LF                    \
        sbcs    x5, x0, x10 __LF                     \
        sbcs    xzr, x8, xzr __LF                    \
        csel    x12, x12, x1, cc __LF                \
        csel    x13, x13, x3, cc __LF                \
        csel    x14, x14, x4, cc __LF                \
        csel    x0, x0, x5, cc __LF                  \
        stp     x12, x13, [P0] __LF                  \
        stp     x14, x0, [P0+16]

// Corresponds to bignum_montsqr_p256_alt except that the Montgomery
// reduction steps are montreds above. Uses x0 .. x17.
#define montsqr_p256(P0,P1)                         \
        ldp     x2, x3, [P1] __LF                   \
        mul     x9, x2, x3 __LF                     \
        umulh   x10, x2, x3 __LF                    \
        ldp     x4, x5, [P1+16] __LF                \
        mul     x11, x2, x5 __LF                    \
        umulh   x12, x2, x5 __LF                    \
        mul     x6, x2, x4 __LF                     \
        umulh   x7, x2, x4 __LF                     \
        adds    x10, x10, x6 __LF                   \
        adcs    x11, x11, x7 __LF                   \
        mul     x6, x3, x4 __LF                     \
        umulh   x7, x3, x4 __LF                     \
        adc     x7, x7, xzr __LF                    \
        adds    x11, x11, x6 __LF                   \
        mul     x13, x4, x5 __LF                    \
        umulh   x14, x4, x5 __LF                    \
        adcs    x12, x12, x7 __LF                   \
        mul     x6, x3, x5 __LF                     \
        umulh   x7, x3, x5 __LF                     \
        adc     x7, x7, xzr __LF                    \
        adds    x12, x12, x6 __LF                   \
        adcs    x13, x13, x7 __LF                   \
        adc     x14, x14, xzr __LF                  \
        adds    x9, x9, x9 __LF                     \
        adcs    x10, x10, x10 __LF                  \
        adcs    x11, x11, x11 __LF                  \
        adcs    x12, x12, x12 __LF                  \
        adcs    x13, x13, x13 __LF                  \
        adcs    x14, x14, x14 __LF                  \
        cset    x7, cs __LF                         \
        umulh   x6, x2, x2 __LF                     \
        mul     x8, x2, x2 __LF                     \
        adds    x9, x9, x6 __LF                     \
        mul     x6, x3, x3 __LF                     \
        adcs    x10, x10, x6 __LF                   \
        umulh   x6, x3, x3 __LF                     \
        adcs    x11, x11, x6 __LF                   \
        mul     x6, x4, x4 __LF                     \
        adcs    x12, x12, x6 __LF                   \
        umulh   x6, x4, x4 __LF                     \
        adcs    x13, x13, x6 __LF                   \
        mul     x6, x5, x5 __LF                     \
        adcs    x14, x14, x6 __LF                   \
        umulh   x6, x5, x5 __LF                     \
        adc     x7, x7, x6 __LF                     \
        montreds(x8,x11,x10,x9,x8, x17,x15,x16) __LF\
        montreds(x9,x8,x11,x10,x9, x17,x15,x16) __LF\
        montreds(x10,x9,x8,x11,x10, x17,x15,x16) __LF\
        montreds(x11,x10,x9,x8,x11, x17,x15,x16) __LF\
        adds    x8, x8, x12 __LF                    \
        adcs    x9, x9, x13 __LF                    \
        adcs    x10, x10, x14 __LF                  \
        adcs    x11, x11, x7 __LF                   \
        cset    x2, cs __LF                         \
        mov     x3, #0xffffffff __LF                \
        mov     x5, #0xffffffff00000001 __LF        \
        adds    x12, x8, #0x1 __LF                  \
        sbcs    x13, x9, x3 __LF                    \
        sbcs    x14, x10, xzr __LF                  \
        sbcs    x7, x11, x5 __LF                    \
        sbcs    xzr, x2, xzr __LF                   \
        csel    x8, x8, x12, cc __LF                \
        csel    x9, x9, x13, cc __LF                \
        csel    x10, x10, x14, cc __LF              \
        csel    x11, x11, x7, cc __LF               \
        stp     x8, x9, [P0] __LF                   \
        stp     x10, x11, [P0+16]

// Montgomery dot product: P0 = (P1 * P2 + P3 * P4) / 2^256 mod p_256 for
// reduced inputs. The two products (the row structure of montmul_p256)
// go to [x7;...;x0] and [x30;x25;...;x19], their sum to [x8;x7;...;x0],
// four montreds steps reduce the lower half, and the sum with the upper
// half, less than 3 * p_256, is reduced by two conditional subtractions
// of p_256. Uses x0 .. x17, x19 .. x25 and x30.
#define montdot_p256(P0,P1,P2,P3,P4)             \
        ldp     x9, x10, [P1] __LF               \
        ldp     x11, x12, [P1+16] __LF           \
        ldp     x13, x14, [P2] __LF              \
        ldp     x15, x16, [P2+16] __LF           \
        mul     x0, x9, x13 __LF                 \
        umulh   x1, x9, x13 __LF                 \
        mul     x17, x9, x14 __LF                \
        umulh   x2, x9, x14 __LF                 \
        adds    x1, x1, x17 __LF                 \
        mul     x17, x9, x15 __LF                \
        umulh   x3, x9, x15 __LF                 \
        adcs    x2, x2, x17 __LF                 \
        mul     x17, x9, x16 __LF                \
        umulh   x4, x9, x16 __LF                 \
        adcs    x3, x3, x17 __LF                 \
        adc     x4, x4, xzr __LF                 \
        mul     x17, x10, x13 __LF               \
        adds    x1, x1, x17 __LF                 \
        mul     x17, x10, x14 __LF               \
        adcs    x2, x2, x17 __LF                 \
        mul     x17, x10, x15 __LF               \
        adcs    x3, x3, x17 __LF                 \
        mul     x17, x10, x16 __LF               \
        adcs    x4, x4, x17 __LF                 \
        umulh   x5, x10, x16 __LF                \
        adc     x5, x5, xzr __LF                 \
        umulh   x17, x10, x13 __LF               \
        adds    x2, x2, x17 __LF                 \
        umulh   x17, x10, x14 __LF               \
        adcs    x3, x3, x17 __LF                 \
        umulh   x17, x10, x15 __LF               \
        adcs    x4, x4, x17 __LF                 \
        adc     x5, x5, xzr __LF                 \
        mul     x17, x11, x13 __LF               \
        adds    x2, x2, x17 __LF                 \
        mul     x17, x11, x14 __LF               \
        adcs    x3, x3, x17 __LF                 \
        mul     x17, x11, x15 __LF               \
        adcs    x4, x4, x17 __LF                 \
        mul     x17, x11, x16 __LF               \
        adcs    x5, x5, x17 __LF                 \
        umulh   x6, x11, x16 __LF                \
        adc     x6, x6, xzr __LF                 \
        umulh   x17, x11, x13 __LF               \
        adds    x3, x3, x17 __LF                 \
        umulh   x17, x11, x14 __LF               \
        adcs    x4, x4, x17 __LF                 \
        umulh   x17, x11, x15 __LF               \
        adcs    x5, x5, x17 __LF                 \
        adc     x6, x6, xzr __LF                 \
        mul     x17, x12, x13 __LF               \
        adds    x3, x3, x17 __LF                 \
        mul     x17, x12, x14 __LF               \
        adcs    x4, x4, x17 __LF                 \
        mul     x17, x12, x15 __LF               \
        adcs    x5, x5, x17 __LF                 \
        mul     x17, x12, x16 __LF               \
        adcs    x6, x6, x17 __LF                 \
        umulh   x7, x12, x16 __LF                \
        adc     x7, x7, xzr __LF                 \
        umulh   x17, x12, x13 __LF               \
        adds    x4, x4, x17 __LF                 \
        umulh   x17, x12, x14 __LF               \
        adcs    x5, x5, x17 __LF                 \
        umulh   x17, x12, x15 __LF               \
        adcs    x6, x6, x17 __LF                 \
        adc     x7, x7, xzr __LF                 \
        ldp     x9, x10, [P3] __LF               \
        ldp     x11, x12, [P3+16] __LF           \
        ldp     x13, x14, [P4] __LF              \
        ldp     x15, x16, [P4+16] __LF           \
        mul     x19, x9, x13 __LF                \
        umulh   x20, x9, x13 __LF                \
        mul     x17, x9, x14 __LF                \
        umulh   x21, x9, x14 __LF                \
        adds    x20, x20, x17 __LF               \
        mul     x17, x9, x15 __LF                \
        umulh   x22, x9, x15 __LF                \
        adcs    x21, x21, x17 __LF               \
        mul     x17, x9, x16 __LF                \
        umulh   x23, x9, x16 __LF                \
        adcs    x22, x22, x17 __LF               \
        adc     x23, x23, xzr __LF               \
        mul     x17, x10, x13 __LF               \
        adds    x20, x20, x17 __LF               \
        mul     x17, x10, x14 __LF               \
        adcs    x21, x21, x17 __LF               \
        mul     x17, x10, x15 __LF               \
        adcs    x22, x22, x17 __LF               \
        mul     x17, x10, x16 __LF               \
        adcs    x23, x23, x17 __LF               \
        umulh   x24, x10, x16 __LF               \
        adc     x24, x24, xzr __LF               \
        umulh   x17, x10, x13 __LF               \
        adds    x21, x21, x17 __LF               \
        umulh   x17, x10, x14 __LF               \
        adcs    x22, x22, x17 __LF               \
        umulh   x17, x10, x15 __LF               \
        adcs    x23, x23, x17 __LF               \
        adc     x24, x24, xzr __LF               \
        mul     x17, x11, x13 __LF               \
        adds    x21, x21, x17 __LF               \
        mul     x17, x11, x14 __LF               \
        adcs    x22, x22, x17 __LF               \
        mul     x17, x11, x15 __LF               \
        adcs    x23, x23, x17 __LF               \
        mul     x17, x11, x16 __LF               \
        adcs    x24, x24, x17 __LF               \
        umulh   x25, x11, x16 __LF               \
        adc     x25, x25, xzr __LF               \
        umulh   x17, x11, x13 __LF               \
        adds    x22, x22, x17 __LF               \
        umulh   x17, x11, x14 __LF               \
        adcs    x23, x23, x17 __LF               \
        umulh   x17, x11, x15 __LF               \
        adcs    x24, x24, x17 __LF               \
        adc     x25, x25, xzr __LF               \
        mul     x17, x12, x13 __LF               \
        adds    x22, x22, x17 __LF               \
        mul     x17, x12, x14 __LF               \
        adcs    x23, x23, x17 __LF               \
        mul     x17, x12, x15 __LF               \
        adcs    x24, x24, x17 __LF               \
        mul     x17, x12, x16 __LF               \
        adcs    x25, x25, x17 __LF               \
        umulh   x30, x12, x16 __LF               \
        adc     x30, x30, xzr __LF               \
        umulh   x17, x12, x13 __LF               \
        adds    x23, x23, x17 __LF               \
        umulh   x17, x12, x14 __LF               \
        adcs    x24, x24, x17 __LF               \
        umulh   x17, x12, x15 __LF               \
        adcs    x25, x25, x17 __LF               \
        adc     x30, x30, xzr __LF               \
        adds    x0, x0, x19 __LF                 \
        adcs    x1, x1, x20 __LF                 \
        adcs    x2, x2, x21 __LF                 \
        adcs    x3, x3, x22 __LF                 \
        adcs    x4, x4, x23 __LF                 \
        adcs    x5, x5, x24 __LF                 \
        adcs    x6, x6, x25 __LF                 \
        adcs    x7, x7, x30 __LF                 \
        adc     x8, xzr, xzr __LF                \
        montreds(x0,x3,x2,x1,x0, x17,x15,x16) __LF\
        montreds(x1,x0,x3,x2,x1, x17,x15,x16) __LF\
        montreds(x2,x1,x0,x3,x2, x17,x15,x16) __LF\
        montreds(x3,x2,x1,x0,x3, x17,x15,x16) __LF\
        adds    x0, x0, x4 __LF                  \
        adcs    x1, x1, x5 __LF                  \
        adcs    x2, x2, x6 __LF                  \
        adcs    x3, x3, x7 __LF                  \
        adc     x8, x8, xzr __LF                 \
        mov     x11, #0xffffffff __LF            \
        mov     x10, #0xffffffff00000001 __LF    \
        adds    x4, x0, #0x1 __LF                \
        sbcs    x5, x1, x11 __LF                 \
        sbcs    x6, x2, xzr __LF                 \
        sbcs    x7, x3, x10 __LF                 \
        sbcs    x9, x8, xzr __LF                 \
        csel    x0, x0, x4, cc __LF              \
        csel    x1, x1, x5, cc __LF              \
        csel    x2, x2, x6, cc __LF              \
        csel    x3, x3, x7, cc __LF              \
        csel    x8, x8, x9, cc __LF              \
        adds    x4, x0, #0x1 __LF                \
        sbcs    x5, x1, x11 __LF                 \
        sbcs    x6, x2, xzr __LF                 \
        sbcs    x7, x3, x10 __LF                 \
        sbcs    x9, x8, xzr __LF                 \
        csel    x0, x0, x4, cc __LF              \
        csel    x1, x1, x5, cc __LF              \
        csel    x2, x2, x6, cc __LF              \
        csel    x3, x3, x7, cc __LF              \
        stp     x0, x1, [P0] __LF                \
        stp     x2, x3, [P0+16]

// Corresponds exactly to the add_p256 macro of p256_montjdouble_alt
// (modular addition of reduced inputs)

#define add_p256(P0,P1,P2)                     \
        ldp     x5, x6, [P1] __LF              \
        ldp     x4, x3, [P2] __LF              \
        adds    x5, x5, x4 __LF                \
        adcs    x6, x6, x3 __LF                \
        ldp     x7, x8, [P1+16] __LF           \
        ldp     x4, x3, [P2+16] __LF           \
        adcs    x7, x7, x4 __LF                \
        adcs    x8, x8, x3 __LF                \
        adc     x3, xzr, xzr __LF              \
        cmn     x5, #1 __LF                    \
        mov     x4, #4294967295 __LF           \
        sbcs    xzr, x6, x4 __LF               \
        sbcs    xzr, x7, xzr __LF              \
        mov     x4, #-4294967295 __LF          \
        sbcs    xzr, x8, x4 __LF               \
        adcs    x3, x3, xzr __LF               \
        csetm   x3, ne __LF                    \
        subs    x5, x5, x3 __LF                \
        and     x4, x3, #0xffffffff __LF       \
        sbcs    x6, x6, x4 __LF                \
        sbcs    x7, x7, xzr __LF               \
        and     x4, x3, #0xffffffff00000001 __LF\
        sbc     x8, x8, x4 __LF                \
        stp     x5, x6, [P0] __LF              \
        stp     x7, x8, [P0+16]

// Corresponds exactly to bignum_sub_p256

#define sub_p256(P0,P1,P2)                 \
        ldp     x5, x6, [P1] __LF          \
        ldp     x4, x3, [P2] __LF          \
        subs    x5, x5, x4 __LF            \
        sbcs    x6, x6, x3 __LF            \
        ldp     x7, x8, [P1+16] __LF       \
        ldp     x4, x3, [P2+16] __LF       \
        sbcs    x7, x7, x4 __LF            \
        sbcs    x8, x8, x3 __LF            \
        csetm   x3, cc __LF                \
        adds    x5, x5, x3 __LF            \
        mov     x4, #0xffffffff __LF       \
        and     x4, x4, x3 __LF            \
        adcs    x6, x6, x4 __LF            \
        adcs    x7, x7, xzr __LF           \
        mov     x4, #0xffffffff00000001 __LF\
        and     x4, x4, x3 __LF            \
        adc     x8, x8, x4 __LF            \
        stp     x5, x6, [P0] __LF          \
        stp     x7, x8, [P0+16]

// Corresponds exactly to bignum_half_p256 except registers

#define half_p256(P0,P1)                       \
        ldp     x3, x4, [P1] __LF              \
        ldp     x5, x6, [P1+16] __LF           \
        and     x8, x3, #1 __LF                \
        neg     x8, x8 __LF                    \
        adds    x3, x3, x8 __LF                \
        and     x9, x8, #0x00000000ffffffff __LF\
        adcs    x4, x4, x9 __LF                \
        adcs    x5, x5, xzr __LF               \
        and     x9, x8, #0xffffffff00000001 __LF\
        adcs    x6, x6, x9 __LF                \
        adc     x7, xzr, xzr __LF              \
        extr    x3, x4, x3, #1 __LF            \
        extr    x4, x5, x4, #1 __LF            \
        extr    x5, x6, x5, #1 __LF            \
        extr    x6, x7, x6, #1 __LF            \
        stp     x3, x4, [P0] __LF              \
        stp     x5, x6, [P0+16]

S2N_BN_SYMBOL(p256_montjscalarmulbase_alt):
        CFI_START

// Save registers (the table scan uses v8-v15 too) and make room on the
// stack for the temporaries

        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_PUSH2(x25,x26)
        CFI_PUSH2(x27,x28)
        CFI_PUSH2(x29,x30)
        CFI_PUSH2(d8,d9)
        CFI_PUSH2(d10,d11)
        CFI_PUSH2(d12,d13)
        CFI_PUSH2(d14,d15)
        CFI_DEC_SP(NSPACE)

// Save the result pointer and set up the base x28 of slots 16 .. 31

        str     x0, [sp, #RESOFF]
        add     x28, sp, #512

// Load the scalar and reduce it mod n_256, i.e. conditionally subtract
// n_256, which is enough since 2^256 < 2 * n_256, giving k in x3..x6

        ldp     x3, x4, [x1]
        ldp     x5, x6, [x1, #16]
        movz    x15, #0x2551
        movk    x15, #0xfc63, lsl #16
        movk    x15, #0xcac2, lsl #32
        movk    x15, #0xf3b9, lsl #48
        movz    x16, #0x9e84
        movk    x16, #0xa717, lsl #16
        movk    x16, #0xfaad, lsl #32
        movk    x16, #0xbce6, lsl #48
        mov     x17, #-1
        movz    x19, #0x0
        movk    x19, #0xffff, lsl #32
        movk    x19, #0xffff, lsl #48
        subs    x9, x3, x15
        sbcs    x10, x4, x16
        sbcs    x11, x5, x17
        sbcs    x12, x6, x19
        csel    x3, x3, x9, cc
        csel    x4, x4, x10, cc
        csel    x5, x5, x11, cc
        csel    x6, x6, x12, cc

// K = k if k is odd, else K = n_256 - k with flip = 1 (negating the
// result at the end), so that K is odd and 1 <= K <= n_256

        subs    x9, x15, x3
        sbcs    x10, x16, x4
        sbcs    x11, x17, x5
        sbc     x12, x19, x6
        tst     x3, #1
        csel    x3, x3, x9, ne
        csel    x4, x4, x10, ne
        csel    x5, x5, x11, ne
        csel    x6, x6, x12, ne
        cset    x20, eq
        str     x20, [sp, #FLIPOFF]

// B = (K - 1) / 2 + 2^255 = floor(K / 2) + 2^255 in x9..x12

        extr    x9, x4, x3, #1
        extr    x10, x5, x4, #1
        extr    x11, x6, x5, #1
        lsr     x12, x6, #1
        orr     x12, x12, #0x8000000000000000

// The index records for the table scan. For table s the bytes of word s of
// B are transposed as an 8 x 8 bit matrix, so that byte j holds the eight
// teeth of column j (tooth u in bit u). With c that byte and top = bit 7 of
// c, the entry index is c AND 127 if top = 1, else (NOT c) AND 127, and the
// entry is negated iff (top = 0) XOR (j < 7). Record s (32 bytes) holds the
// indices (byte j for column j, bytes 8 .. 15 all ones) and the negation
// mask (byte j all ones iff the entry for column j is negated, bytes 8 .. 15
// zero).

        movz    x21, #0xaa
        movk    x21, #0xaa, lsl #16
        movk    x21, #0xaa, lsl #32
        movk    x21, #0xaa, lsl #48
        movz    x22, #0xcccc
        movk    x22, #0xcccc, lsl #32
        movz    x23, #0xf0f0
        movk    x23, #0xf0f0, lsl #16
        mov     x24, #0x0101010101010101
        movz    x25, #0x101
        movk    x25, #0x101, lsl #16
        movk    x25, #0x101, lsl #32
        movk    x25, #0x1, lsl #48
        add     x3, sp, #RECORDS
        mov     x17, #-1

// Table 0, from word 0 of B in x9

        eor     x13, x9, x9, lsr #7
        and     x13, x13, x21
        eor     x9, x9, x13
        eor     x9, x9, x13, lsl #7
        eor     x13, x9, x9, lsr #14
        and     x13, x13, x22
        eor     x9, x9, x13
        eor     x9, x9, x13, lsl #14
        eor     x13, x9, x9, lsr #28
        and     x13, x13, x23
        eor     x9, x9, x13
        eor     x9, x9, x13, lsl #28
        and     x14, x24, x9, lsr #7
        eor     x14, x14, x24
        lsl     x15, x14, #7
        sub     x15, x15, x14
        eor     x15, x15, x9
        and     x15, x15, #0x7f7f7f7f7f7f7f7f
        eor     x14, x14, x25
        lsl     x16, x14, #8
        sub     x16, x16, x14
        stp     x15, x17, [x3, #0]
        stp     x16, xzr, [x3, #16]

// Table 1, from word 1 of B in x10

        eor     x13, x10, x10, lsr #7
        and     x13, x13, x21
        eor     x10, x10, x13
        eor     x10, x10, x13, lsl #7
        eor     x13, x10, x10, lsr #14
        and     x13, x13, x22
        eor     x10, x10, x13
        eor     x10, x10, x13, lsl #14
        eor     x13, x10, x10, lsr #28
        and     x13, x13, x23
        eor     x10, x10, x13
        eor     x10, x10, x13, lsl #28
        and     x14, x24, x10, lsr #7
        eor     x14, x14, x24
        lsl     x15, x14, #7
        sub     x15, x15, x14
        eor     x15, x15, x10
        and     x15, x15, #0x7f7f7f7f7f7f7f7f
        eor     x14, x14, x25
        lsl     x16, x14, #8
        sub     x16, x16, x14
        stp     x15, x17, [x3, #32]
        stp     x16, xzr, [x3, #48]

// Table 2, from word 2 of B in x11

        eor     x13, x11, x11, lsr #7
        and     x13, x13, x21
        eor     x11, x11, x13
        eor     x11, x11, x13, lsl #7
        eor     x13, x11, x11, lsr #14
        and     x13, x13, x22
        eor     x11, x11, x13
        eor     x11, x11, x13, lsl #14
        eor     x13, x11, x11, lsr #28
        and     x13, x13, x23
        eor     x11, x11, x13
        eor     x11, x11, x13, lsl #28
        and     x14, x24, x11, lsr #7
        eor     x14, x14, x24
        lsl     x15, x14, #7
        sub     x15, x15, x14
        eor     x15, x15, x11
        and     x15, x15, #0x7f7f7f7f7f7f7f7f
        eor     x14, x14, x25
        lsl     x16, x14, #8
        sub     x16, x16, x14
        stp     x15, x17, [x3, #64]
        stp     x16, xzr, [x3, #80]

// Table 3, from word 3 of B in x12

        eor     x13, x12, x12, lsr #7
        and     x13, x13, x21
        eor     x12, x12, x13
        eor     x12, x12, x13, lsl #7
        eor     x13, x12, x12, lsr #14
        and     x13, x13, x22
        eor     x12, x12, x13
        eor     x12, x12, x13, lsl #14
        eor     x13, x12, x12, lsr #28
        and     x13, x13, x23
        eor     x12, x12, x13
        eor     x12, x12, x13, lsl #28
        and     x14, x24, x12, lsr #7
        eor     x14, x14, x24
        lsl     x15, x14, #7
        sub     x15, x15, x14
        eor     x15, x15, x12
        and     x15, x15, #0x7f7f7f7f7f7f7f7f
        eor     x14, x14, x25
        lsl     x16, x14, #8
        sub     x16, x16, x14
        stp     x15, x17, [x3, #96]
        stp     x16, xzr, [x3, #112]

// The table lookups, scanning the whole table once. Table s consists of 64
// byte planes of 128 bytes, plane b holding byte b of all its entries. Each
// iteration of the loop does one table, in four quarters of 16 planes (16
// bytes of each entry). The bytes of a plane for the 8 columns are selected
// by 4 TBLs of 32 bytes each, with the indices offset by 0, 32, 64 and 96
// (out-of-range lanes give 0), and in the y part (the last two quarters)
// XORed with the negation mask.

#if defined(__ELF__)
        adrp    x1, S2N_BN_SYMBOL(p256_montjscalarmulbase_alt_table)
        add     x1, x1, :lo12:S2N_BN_SYMBOL(p256_montjscalarmulbase_alt_table)
#else
        adrp    x1, S2N_BN_SYMBOL(p256_montjscalarmulbase_alt_table)@PAGE
        add     x1, x1, S2N_BN_SYMBOL(p256_montjscalarmulbase_alt_table)@PAGEOFF
#endif
        add     x2, sp, #ENTRIES
        mov     x4, #4

Lp256_montjscalarmulbase_alt_scanloop:
        ldp     q28, q31, [x3]
        movi    v27.16b, #32
        sub     v29.16b, v28.16b, v27.16b
        sub     v30.16b, v29.16b, v27.16b
        sub     v27.16b, v30.16b, v27.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v0.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v0.16b, v0.16b, v26.16b
        eor     v0.16b, v0.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v1.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v1.16b, v1.16b, v26.16b
        eor     v1.16b, v1.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v2.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v2.16b, v2.16b, v26.16b
        eor     v2.16b, v2.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v3.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v3.16b, v3.16b, v26.16b
        eor     v3.16b, v3.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v4.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v4.16b, v4.16b, v26.16b
        eor     v4.16b, v4.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v5.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v5.16b, v5.16b, v26.16b
        eor     v5.16b, v5.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v6.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v6.16b, v6.16b, v26.16b
        eor     v6.16b, v6.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v7.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v7.16b, v7.16b, v26.16b
        eor     v7.16b, v7.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v8.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v8.16b, v8.16b, v26.16b
        eor     v8.16b, v8.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v9.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v9.16b, v9.16b, v26.16b
        eor     v9.16b, v9.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v10.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v10.16b, v10.16b, v26.16b
        eor     v10.16b, v10.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v11.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v11.16b, v11.16b, v26.16b
        eor     v11.16b, v11.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v12.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v12.16b, v12.16b, v26.16b
        eor     v12.16b, v12.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v13.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v13.16b, v13.16b, v26.16b
        eor     v13.16b, v13.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v14.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v14.16b, v14.16b, v26.16b
        eor     v14.16b, v14.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v15.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v15.16b, v15.16b, v26.16b
        eor     v15.16b, v15.16b, v24.16b

// Transpose the 16 plane registers into the quarters of the entries for the
// 8 columns by 4 rounds of ZIP1/ZIP2, leaving out the operations whose
// results would be zero (lanes 8 .. 15 of the planes are), and store them.

        zip1    v16.16b, v0.16b, v8.16b
        zip1    v18.16b, v1.16b, v9.16b
        zip1    v20.16b, v2.16b, v10.16b
        zip1    v22.16b, v3.16b, v11.16b
        zip1    v24.16b, v4.16b, v12.16b
        zip1    v26.16b, v5.16b, v13.16b
        zip1    v28.16b, v6.16b, v14.16b
        zip1    v30.16b, v7.16b, v15.16b
        zip1    v0.16b, v16.16b, v24.16b
        zip2    v1.16b, v16.16b, v24.16b
        zip1    v4.16b, v18.16b, v26.16b
        zip2    v5.16b, v18.16b, v26.16b
        zip1    v8.16b, v20.16b, v28.16b
        zip2    v9.16b, v20.16b, v28.16b
        zip1    v12.16b, v22.16b, v30.16b
        zip2    v13.16b, v22.16b, v30.16b
        zip1    v16.16b, v0.16b, v8.16b
        zip2    v17.16b, v0.16b, v8.16b
        zip1    v18.16b, v1.16b, v9.16b
        zip2    v19.16b, v1.16b, v9.16b
        zip1    v24.16b, v4.16b, v12.16b
        zip2    v25.16b, v4.16b, v12.16b
        zip1    v26.16b, v5.16b, v13.16b
        zip2    v27.16b, v5.16b, v13.16b
        zip1    v0.16b, v16.16b, v24.16b
        zip2    v1.16b, v16.16b, v24.16b
        zip1    v2.16b, v17.16b, v25.16b
        zip2    v3.16b, v17.16b, v25.16b
        zip1    v4.16b, v18.16b, v26.16b
        zip2    v5.16b, v18.16b, v26.16b
        zip1    v6.16b, v19.16b, v27.16b
        zip2    v7.16b, v19.16b, v27.16b
        str     q0, [x2, #0]
        str     q1, [x2, #256]
        str     q2, [x2, #512]
        str     q3, [x2, #768]
        str     q4, [x2, #1024]
        str     q5, [x2, #1280]
        str     q6, [x2, #1536]
        str     q7, [x2, #1792]
        ldp     q28, q31, [x3]
        movi    v27.16b, #32
        sub     v29.16b, v28.16b, v27.16b
        sub     v30.16b, v29.16b, v27.16b
        sub     v27.16b, v30.16b, v27.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v0.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v0.16b, v0.16b, v26.16b
        eor     v0.16b, v0.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v1.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v1.16b, v1.16b, v26.16b
        eor     v1.16b, v1.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v2.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v2.16b, v2.16b, v26.16b
        eor     v2.16b, v2.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v3.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v3.16b, v3.16b, v26.16b
        eor     v3.16b, v3.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v4.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v4.16b, v4.16b, v26.16b
        eor     v4.16b, v4.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v5.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v5.16b, v5.16b, v26.16b
        eor     v5.16b, v5.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v6.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v6.16b, v6.16b, v26.16b
        eor     v6.16b, v6.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v7.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v7.16b, v7.16b, v26.16b
        eor     v7.16b, v7.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v8.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v8.16b, v8.16b, v26.16b
        eor     v8.16b, v8.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v9.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v9.16b, v9.16b, v26.16b
        eor     v9.16b, v9.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v10.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v10.16b, v10.16b, v26.16b
        eor     v10.16b, v10.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v11.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v11.16b, v11.16b, v26.16b
        eor     v11.16b, v11.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v12.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v12.16b, v12.16b, v26.16b
        eor     v12.16b, v12.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v13.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v13.16b, v13.16b, v26.16b
        eor     v13.16b, v13.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v14.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v14.16b, v14.16b, v26.16b
        eor     v14.16b, v14.16b, v24.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v15.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v15.16b, v15.16b, v26.16b
        eor     v15.16b, v15.16b, v24.16b

        zip1    v16.16b, v0.16b, v8.16b
        zip1    v18.16b, v1.16b, v9.16b
        zip1    v20.16b, v2.16b, v10.16b
        zip1    v22.16b, v3.16b, v11.16b
        zip1    v24.16b, v4.16b, v12.16b
        zip1    v26.16b, v5.16b, v13.16b
        zip1    v28.16b, v6.16b, v14.16b
        zip1    v30.16b, v7.16b, v15.16b
        zip1    v0.16b, v16.16b, v24.16b
        zip2    v1.16b, v16.16b, v24.16b
        zip1    v4.16b, v18.16b, v26.16b
        zip2    v5.16b, v18.16b, v26.16b
        zip1    v8.16b, v20.16b, v28.16b
        zip2    v9.16b, v20.16b, v28.16b
        zip1    v12.16b, v22.16b, v30.16b
        zip2    v13.16b, v22.16b, v30.16b
        zip1    v16.16b, v0.16b, v8.16b
        zip2    v17.16b, v0.16b, v8.16b
        zip1    v18.16b, v1.16b, v9.16b
        zip2    v19.16b, v1.16b, v9.16b
        zip1    v24.16b, v4.16b, v12.16b
        zip2    v25.16b, v4.16b, v12.16b
        zip1    v26.16b, v5.16b, v13.16b
        zip2    v27.16b, v5.16b, v13.16b
        zip1    v0.16b, v16.16b, v24.16b
        zip2    v1.16b, v16.16b, v24.16b
        zip1    v2.16b, v17.16b, v25.16b
        zip2    v3.16b, v17.16b, v25.16b
        zip1    v4.16b, v18.16b, v26.16b
        zip2    v5.16b, v18.16b, v26.16b
        zip1    v6.16b, v19.16b, v27.16b
        zip2    v7.16b, v19.16b, v27.16b
        str     q0, [x2, #16]
        str     q1, [x2, #272]
        str     q2, [x2, #528]
        str     q3, [x2, #784]
        str     q4, [x2, #1040]
        str     q5, [x2, #1296]
        str     q6, [x2, #1552]
        str     q7, [x2, #1808]
        ldp     q28, q31, [x3]
        movi    v27.16b, #32
        sub     v29.16b, v28.16b, v27.16b
        sub     v30.16b, v29.16b, v27.16b
        sub     v27.16b, v30.16b, v27.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v0.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v0.16b, v0.16b, v26.16b
        eor     v0.16b, v0.16b, v24.16b
        eor     v0.16b, v0.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v1.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v1.16b, v1.16b, v26.16b
        eor     v1.16b, v1.16b, v24.16b
        eor     v1.16b, v1.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v2.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v2.16b, v2.16b, v26.16b
        eor     v2.16b, v2.16b, v24.16b
        eor     v2.16b, v2.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v3.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v3.16b, v3.16b, v26.16b
        eor     v3.16b, v3.16b, v24.16b
        eor     v3.16b, v3.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v4.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v4.16b, v4.16b, v26.16b
        eor     v4.16b, v4.16b, v24.16b
        eor     v4.16b, v4.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v5.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v5.16b, v5.16b, v26.16b
        eor     v5.16b, v5.16b, v24.16b
        eor     v5.16b, v5.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v6.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v6.16b, v6.16b, v26.16b
        eor     v6.16b, v6.16b, v24.16b
        eor     v6.16b, v6.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v7.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v7.16b, v7.16b, v26.16b
        eor     v7.16b, v7.16b, v24.16b
        eor     v7.16b, v7.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v8.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v8.16b, v8.16b, v26.16b
        eor     v8.16b, v8.16b, v24.16b
        eor     v8.16b, v8.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v9.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v9.16b, v9.16b, v26.16b
        eor     v9.16b, v9.16b, v24.16b
        eor     v9.16b, v9.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v10.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v10.16b, v10.16b, v26.16b
        eor     v10.16b, v10.16b, v24.16b
        eor     v10.16b, v10.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v11.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v11.16b, v11.16b, v26.16b
        eor     v11.16b, v11.16b, v24.16b
        eor     v11.16b, v11.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v12.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v12.16b, v12.16b, v26.16b
        eor     v12.16b, v12.16b, v24.16b
        eor     v12.16b, v12.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v13.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v13.16b, v13.16b, v26.16b
        eor     v13.16b, v13.16b, v24.16b
        eor     v13.16b, v13.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v14.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v14.16b, v14.16b, v26.16b
        eor     v14.16b, v14.16b, v24.16b
        eor     v14.16b, v14.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v15.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v15.16b, v15.16b, v26.16b
        eor     v15.16b, v15.16b, v24.16b
        eor     v15.16b, v15.16b, v31.16b

        zip1    v16.16b, v0.16b, v8.16b
        zip1    v18.16b, v1.16b, v9.16b
        zip1    v20.16b, v2.16b, v10.16b
        zip1    v22.16b, v3.16b, v11.16b
        zip1    v24.16b, v4.16b, v12.16b
        zip1    v26.16b, v5.16b, v13.16b
        zip1    v28.16b, v6.16b, v14.16b
        zip1    v30.16b, v7.16b, v15.16b
        zip1    v0.16b, v16.16b, v24.16b
        zip2    v1.16b, v16.16b, v24.16b
        zip1    v4.16b, v18.16b, v26.16b
        zip2    v5.16b, v18.16b, v26.16b
        zip1    v8.16b, v20.16b, v28.16b
        zip2    v9.16b, v20.16b, v28.16b
        zip1    v12.16b, v22.16b, v30.16b
        zip2    v13.16b, v22.16b, v30.16b
        zip1    v16.16b, v0.16b, v8.16b
        zip2    v17.16b, v0.16b, v8.16b
        zip1    v18.16b, v1.16b, v9.16b
        zip2    v19.16b, v1.16b, v9.16b
        zip1    v24.16b, v4.16b, v12.16b
        zip2    v25.16b, v4.16b, v12.16b
        zip1    v26.16b, v5.16b, v13.16b
        zip2    v27.16b, v5.16b, v13.16b
        zip1    v0.16b, v16.16b, v24.16b
        zip2    v1.16b, v16.16b, v24.16b
        zip1    v2.16b, v17.16b, v25.16b
        zip2    v3.16b, v17.16b, v25.16b
        zip1    v4.16b, v18.16b, v26.16b
        zip2    v5.16b, v18.16b, v26.16b
        zip1    v6.16b, v19.16b, v27.16b
        zip2    v7.16b, v19.16b, v27.16b
        str     q0, [x2, #32]
        str     q1, [x2, #288]
        str     q2, [x2, #544]
        str     q3, [x2, #800]
        str     q4, [x2, #1056]
        str     q5, [x2, #1312]
        str     q6, [x2, #1568]
        str     q7, [x2, #1824]
        ldp     q28, q31, [x3]
        movi    v27.16b, #32
        sub     v29.16b, v28.16b, v27.16b
        sub     v30.16b, v29.16b, v27.16b
        sub     v27.16b, v30.16b, v27.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v0.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v0.16b, v0.16b, v26.16b
        eor     v0.16b, v0.16b, v24.16b
        eor     v0.16b, v0.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v1.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v1.16b, v1.16b, v26.16b
        eor     v1.16b, v1.16b, v24.16b
        eor     v1.16b, v1.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v2.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v2.16b, v2.16b, v26.16b
        eor     v2.16b, v2.16b, v24.16b
        eor     v2.16b, v2.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v3.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v3.16b, v3.16b, v26.16b
        eor     v3.16b, v3.16b, v24.16b
        eor     v3.16b, v3.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v4.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v4.16b, v4.16b, v26.16b
        eor     v4.16b, v4.16b, v24.16b
        eor     v4.16b, v4.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v5.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v5.16b, v5.16b, v26.16b
        eor     v5.16b, v5.16b, v24.16b
        eor     v5.16b, v5.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v6.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v6.16b, v6.16b, v26.16b
        eor     v6.16b, v6.16b, v24.16b
        eor     v6.16b, v6.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v7.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v7.16b, v7.16b, v26.16b
        eor     v7.16b, v7.16b, v24.16b
        eor     v7.16b, v7.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v8.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v8.16b, v8.16b, v26.16b
        eor     v8.16b, v8.16b, v24.16b
        eor     v8.16b, v8.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v9.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v9.16b, v9.16b, v26.16b
        eor     v9.16b, v9.16b, v24.16b
        eor     v9.16b, v9.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v10.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v10.16b, v10.16b, v26.16b
        eor     v10.16b, v10.16b, v24.16b
        eor     v10.16b, v10.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v11.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v11.16b, v11.16b, v26.16b
        eor     v11.16b, v11.16b, v24.16b
        eor     v11.16b, v11.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v12.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v12.16b, v12.16b, v26.16b
        eor     v12.16b, v12.16b, v24.16b
        eor     v12.16b, v12.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v13.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v13.16b, v13.16b, v26.16b
        eor     v13.16b, v13.16b, v24.16b
        eor     v13.16b, v13.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v14.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v14.16b, v14.16b, v26.16b
        eor     v14.16b, v14.16b, v24.16b
        eor     v14.16b, v14.16b, v31.16b
        ldp     q16, q17, [x1], #32
        ldp     q18, q19, [x1], #32
        ldp     q20, q21, [x1], #32
        ldp     q22, q23, [x1], #32
        tbl     v24.16b, {v16.16b, v17.16b}, v28.16b
        tbl     v25.16b, {v18.16b, v19.16b}, v29.16b
        tbl     v26.16b, {v20.16b, v21.16b}, v30.16b
        tbl     v15.16b, {v22.16b, v23.16b}, v27.16b
        eor     v24.16b, v24.16b, v25.16b
        eor     v15.16b, v15.16b, v26.16b
        eor     v15.16b, v15.16b, v24.16b
        eor     v15.16b, v15.16b, v31.16b

        zip1    v16.16b, v0.16b, v8.16b
        zip1    v18.16b, v1.16b, v9.16b
        zip1    v20.16b, v2.16b, v10.16b
        zip1    v22.16b, v3.16b, v11.16b
        zip1    v24.16b, v4.16b, v12.16b
        zip1    v26.16b, v5.16b, v13.16b
        zip1    v28.16b, v6.16b, v14.16b
        zip1    v30.16b, v7.16b, v15.16b
        zip1    v0.16b, v16.16b, v24.16b
        zip2    v1.16b, v16.16b, v24.16b
        zip1    v4.16b, v18.16b, v26.16b
        zip2    v5.16b, v18.16b, v26.16b
        zip1    v8.16b, v20.16b, v28.16b
        zip2    v9.16b, v20.16b, v28.16b
        zip1    v12.16b, v22.16b, v30.16b
        zip2    v13.16b, v22.16b, v30.16b
        zip1    v16.16b, v0.16b, v8.16b
        zip2    v17.16b, v0.16b, v8.16b
        zip1    v18.16b, v1.16b, v9.16b
        zip2    v19.16b, v1.16b, v9.16b
        zip1    v24.16b, v4.16b, v12.16b
        zip2    v25.16b, v4.16b, v12.16b
        zip1    v26.16b, v5.16b, v13.16b
        zip2    v27.16b, v5.16b, v13.16b
        zip1    v0.16b, v16.16b, v24.16b
        zip2    v1.16b, v16.16b, v24.16b
        zip1    v2.16b, v17.16b, v25.16b
        zip2    v3.16b, v17.16b, v25.16b
        zip1    v4.16b, v18.16b, v26.16b
        zip2    v5.16b, v18.16b, v26.16b
        zip1    v6.16b, v19.16b, v27.16b
        zip2    v7.16b, v19.16b, v27.16b
        str     q0, [x2, #48]
        str     q1, [x2, #304]
        str     q2, [x2, #560]
        str     q3, [x2, #816]
        str     q4, [x2, #1072]
        str     q5, [x2, #1328]
        str     q6, [x2, #1584]
        str     q7, [x2, #1840]
        add     x3, x3, #32
        add     x2, x2, #64
        subs    x4, x4, #1
        bne     Lp256_montjscalarmulbase_alt_scanloop

// The constant 2 * H = (2^256 - 1) mod p_256, used to remove the offsets
// H of the y parts of the entries

        movz    x3, #0x0
        movz    x4, #0x0
        movk    x4, #0xffff, lsl #32
        movk    x4, #0xffff, lsl #48
        stp     x3, x4, [sp, #160]
        movz    x3, #0xffff
        movk    x3, #0xffff, lsl #16
        movk    x3, #0xffff, lsl #32
        movk    x3, #0xffff, lsl #48
        movz    x4, #0xfffe
        movk    x4, #0xffff, lsl #16
        stp     x3, x4, [sp, #176]

// Column 7: with the entries (x_s,v_s), i.e. the points
// P_s = (2 * x_s, 2 * v_s - 2 * H) in the Montgomery domain, the state
// becomes (xU,yU) = -(P_0 + P_1) and (xV,yV) = -(P_2 + P_3) over the common
// z coordinate W (affine x / W^2, y / W^3). The operations are in an order
// shortening the critical path.

        add     x26, sp, #(ENTRIES+1792)

        sub_p256(t6,x_1,x_0)                    // lB = x1 - x0
        sub_p256(t7,x_3,x_2)                    // lA = x3 - x2
        montmul_p256(W,t7,t6)                   // W = lA * lB
        sub_p256(t8,v_1,v_0)                    // eA = v1 - v0
        sub_p256(t9,v_3,v_2)                    // eB = v3 - v2
        montmul_p256(t8,t7,t8)                  // mA = lA * eA
        montmul_p256(t9,t6,t9)                  // mB = lB * eB
        montsqr_p256(t6,W)                      // W2 = W^2
        add_p256(t7,x_0,x_1)                    // x01 = x0 + x1
        add_p256(t10,x_2,x_3)                   // x23 = x2 + x3
        montmul_p256(t7,t7,t6)                  // tA = x01 * W2
        montmul_p256(t10,t10,t6)                // tB = x23 * W2
        montsqr_p256(t11,t8)                    // mA2 = mA^2
        montsqr_p256(t12,t9)                    // mB2 = mB^2
        montmul_p256(t6,W,t6)                   // W3 = W * W2
        sub_p256(t11,t11,t7)                    // xA0 = mA2 - tA
        sub_p256(t12,t12,t10)                   // xB0 = mB2 - tB
        add_p256(t13,v_0,v_1)                   // sA0 = v0 + v1
        add_p256(t14,v_2,v_3)                   // sB0 = v2 + v3
        sub_p256(xU,t11,t7)                     // xU = xA0 - tA
        sub_p256(xV,t12,t10)                    // xV = xB0 - tB
        sub_p256(t13,t13,H2)                    // sA = sA0 - H2
        sub_p256(t14,t14,H2)                    // sB = sB0 - H2
        sub_p256(t7,xU,t7)                      // xAt = xU - tA
        sub_p256(t10,xV,t10)                    // xBt = xV - tB
        montdot_p256(yU,t13,t6,t8,t7)           // yU = sA * W3 + mA * xAt
        montdot_p256(yV,t14,t6,t9,t10)          // yV = sB * W3 + mB * xBt

// Columns 6, ..., 0 (x26 pointing at the entries of the column): from the
// state -U, -V and the negated entries -P_s, the points A = P_0 + P_1,
// B = P_2 + P_3, R = U + V, U' = R + A and V' = R + B are computed over one
// new common denominator, and the state becomes -U', -V'.

        mov     x27, #7
Lp256_montjscalarmulbase_alt_loop:
        sub     x26, x26, #256
        sub_p256(t6,x_1,x_0)                    // d0 = x1 - x0
        sub_p256(t7,x_3,x_2)                    // d1 = x3 - x2
        montmul_p256(t8,t6,t7)                  // g = d0 * d1
        sub_p256(t9,xV,xU)                      // d = xV - xU
        montmul_p256(t10,W,t9)                  // Z = W * d
        montmul_p256(t9,t8,t9)                  // Q = g * d
        montmul_p256(t7,t7,t10)                 // lA = d1 * Z
        montmul_p256(t10,t6,t10)                // lB = d0 * Z
        montmul_p256(W,W,t9)                    // W = W * Q
        sub_p256(t6,v_1,v_0)                    // eA = v1 - v0
        sub_p256(t11,v_3,v_2)                   // eB = v3 - v2
        sub_p256(t12,yV,yU)                     // ee = yV - yU
        montsqr_p256(t13,t9)                    // Q2 = Q^2
        montmul_p256(t6,t7,t6)                  // mA = lA * eA
        montmul_p256(t11,t10,t11)               // mB = lB * eB
        montmul_p256(t12,t8,t12)                // mR = g * ee
        montsqr_p256(t8,W)                      // W2 = W^2
        half_p256(t13,t13)                      // f0 = Q2 / 2
        add_p256(t10,xU,xV)                     // sU = xU + xV
        add_p256(t7,x_0,x_1)                    // x01 = x0 + x1
        add_p256(t14,x_2,x_3)                   // x23 = x2 + x3
        montmul_p256(t10,t13,t10)               // tR1 = f0 * sU
        montmul_p256(t7,t7,t8)                  // tA = x01 * W2
        montmul_p256(t14,t14,t8)                // tB = x23 * W2
        montsqr_p256(t15,t6)                    // mA2 = mA^2
        montsqr_p256(t16,t11)                   // mB2 = mB^2
        montsqr_p256(t17,t12)                   // mR2 = mR^2
        montmul_p256(t8,W,t8)                   // W3 = W * W2
        montmul_p256(t13,t9,t13)                // f1 = Q * f0
        sub_p256(t15,t15,t7)                    // xA0 = mA2 - tA
        sub_p256(t16,t16,t14)                   // xB0 = mB2 - tB
        sub_p256(t17,t17,t10)                   // xR0 = mR2 - tR1
        add_p256(t9,v_0,v_1)                    // sA0 = v0 + v1
        add_p256(t18,v_2,v_3)                   // sB0 = v2 + v3
        sub_p256(t15,t15,t7)                    // xA = xA0 - tA
        sub_p256(t16,t16,t14)                   // xB = xB0 - tB
        sub_p256(t17,t17,t10)                   // xR = xR0 - tR1
        sub_p256(t9,t9,H2)                      // sA = sA0 - H2
        sub_p256(t18,t18,H2)                    // sB = sB0 - H2
        sub_p256(t7,t15,t7)                     // xAt = xA - tA
        sub_p256(t14,t16,t14)                   // xBt = xB - tB
        add_p256(t19,yU,yV)                     // sY = yU + yV
        sub_p256(t10,t17,t10)                   // xRt = xR - tR1
        montdot_p256(t7,t9,t8,t6,t7)            // yA = sA * W3 + mA * xAt
        montdot_p256(t14,t18,t8,t11,t14)        // yB = sB * W3 + mB * xBt
        montdot_p256(t19,t12,t10,t13,t19)       // yR = mR * xRt + f1 * sY
        sub_p256(t13,t15,t17)                   // a = xA - xR
        sub_p256(t10,t16,t17)                   // b = xB - xR
        montmul_p256(t12,t13,t10)               // PP = a * b
        sub_p256(t7,t19,t7)                     // dA = yR - yA
        sub_p256(t14,t19,t14)                   // dB = yR - yB
        montmul_p256(t10,t7,t10)                // mU = dA * b
        montmul_p256(t13,t14,t13)               // mV = dB * a
        montsqr_p256(t14,t12)                   // f1n = PP^2
        add_p256(t15,t15,t17)                   // xAR = xA + xR
        add_p256(t16,t16,t17)                   // xBR = xB + xR
        montmul_p256(t15,t15,t14)               // aF1 = xAR * f1n
        montmul_p256(t16,t16,t14)               // bF1 = xBR * f1n
        montsqr_p256(t7,t10)                    // mU2 = mU^2
        montsqr_p256(t11,t13)                   // mV2 = mV^2
        montmul_p256(t17,t17,t14)               // n1 = xR * f1n
        montmul_p256(t14,t12,t14)               // P3 = PP * f1n
        sub_p256(xU,t7,t15)                     // xU = mU2 - aF1
        sub_p256(xV,t11,t16)                    // xV = mV2 - bF1
        sub_p256(t16,xU,t17)                    // xUn = xU - n1
        sub_p256(t17,xV,t17)                    // xVn = xV - n1
        montmul_p256(t14,t19,t14)               // GG = yR * P3
        montmul_p256(t16,t10,t16)               // z1 = mU * xUn
        montmul_p256(t17,t13,t17)               // z2 = mV * xVn
        montmul_p256(W,W,t12)                   // W = W * PP
        sub_p256(yU,t14,t16)                    // yU = GG - z1
        sub_p256(yV,t14,t17)                    // yV = GG - z2
        subs    x27, x27, #1
        bne     Lp256_montjscalarmulbase_alt_loop

// The final addition: (X,Y,Z) = -((-U) + (-V)), with the result pointer in
// x29.

        ldr     x29, [sp, #RESOFF]
        sub_p256(t6,xV,xU)                      // d = xV - xU
        montsqr_p256(t7,t6)                     // q = d^2
        half_p256(t7,t7)                        // c = q / 2
        add_p256(t8,xU,xV)                      // sU = xU + xV
        sub_p256(t9,yV,yU)                      // e = yV - yU
        montmul_p256(t8,t7,t8)                  // t1 = c * sU
        montsqr_p256(t10,t9)                    // e2 = e^2
        add_p256(t11,yU,yV)                     // sY = yU + yV
        montmul_p256(t11,t6,t11)                // u = d * sY
        sub_p256(t10,t10,t8)                    // X0 = e2 - t1
        sub_p256(t10,t10,t8)                    // XX = X0 - t1
        sub_p256(t8,t10,t8)                     // Xt = XX - t1
        montdot_p256(t7,t9,t8,t11,t7)           // YY = e * Xt + u * c
        montmul_p256(t6,W,t6)                   // ZZ = W * d

// Copy X and Z to the result, and Y negated if flip = 1, using
// bignum_optneg_p256 (which gives 0 for an input 0)

        ldp     x3, x4, [sp, #320]
        ldp     x5, x6, [sp, #336]
        stp     x3, x4, [resx]
        stp     x5, x6, [resx+16]
        ldp     x3, x4, [sp, #192]
        ldp     x5, x6, [sp, #208]
        stp     x3, x4, [resz]
        stp     x5, x6, [resz+16]
        ldr     x20, [sp, #FLIPOFF]
        ldp     x3, x4, [sp, #224]
        ldp     x5, x6, [sp, #240]
        orr     x7, x3, x4
        orr     x8, x5, x6
        orr     x9, x7, x8
        cmp     x9, #0
        csel    x20, xzr, x20, eq
        mov     x7, #0xffffffffffffffff
        mov     x8, #0x00000000ffffffff
        mov     x10, #0xffffffff00000001
        subs    x7, x7, x3
        sbcs    x8, x8, x4
        sbcs    x9, xzr, x5
        sbc     x10, x10, x6
        cmp     x20, #0
        csel    x7, x7, x3, ne
        csel    x8, x8, x4, ne
        csel    x9, x9, x5, ne
        csel    x10, x10, x6, ne
        stp     x7, x8, [resy]
        stp     x9, x10, [resy+16]

// Restore stack and registers

        CFI_INC_SP(NSPACE)
        CFI_POP2(d14,d15)
        CFI_POP2(d12,d13)
        CFI_POP2(d10,d11)
        CFI_POP2(d8,d9)
        CFI_POP2(x29,x30)
        CFI_POP2(x27,x28)
        CFI_POP2(x25,x26)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p256_montjscalarmulbase_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// The precomputed table (read-only): four tables of 128 entries, entry e
// of table s being the point (2^(64*s+56) + sum_{u<7} (2 * e_u - 1) *
// 2^(64*s+8*u)) * G, with e_u the bits of e, stored as (x/2, y/2 + H) with
// x and y in Montgomery form, 2 * H = 2^256 - 1 mod p_256 and each part 4
// little-endian words. Each table consists of 64 byte planes of 128 bytes:
// byte e of plane b of table s (at offset 8192 * s + 128 * b) is byte b of
// the 64-byte entry e.

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p256_montjscalarmulbase_alt_table), %object
.size S2N_BN_SYMBOL(p256_montjscalarmulbase_alt_table), 32768
#elif defined(__APPLE__)
.const_data
#endif

.balign 64
S2N_BN_SYMBOL(p256_montjscalarmulbase_alt_table):

// Table 0

        .quad 0x72012e6926e244b8, 0x400a227cac5615f4
        .quad 0x3bc21e810f75c4d5, 0x8f1d7d219e9ba269
        .quad 0xb744746c5336cc4d, 0xafaa8eea2758ff80
        .quad 0xfdbf9878c314fb9d, 0x6886958d618c329d
        .quad 0xc1be0041a4648b79, 0xb6fe5a354769f203
        .quad 0x6b52ffa9ac68a1c4, 0x272583fd21470309
        .quad 0x5db976c32119a573, 0x7c99ba7e98ed13e9
        .quad 0xda5b3907bf5559e1, 0x56096cf276191215
        .quad 0x7b68fe431a13e8df, 0xfad4355e58b36873
        .quad 0x35940dc8f790b236, 0x1e28ab8db1245d7a
        .quad 0x2f4ac102e216c491, 0xae0536d0a9414cfd
        .quad 0x1847e382394f503a, 0x51eba1d04a17ebf6
        .quad 0xa12bcc2709f0748d, 0xeebe6f0e00806a00
        .quad 0x72996cb5cb63dfcf, 0x85ebc257edd7b0d9
        .quad 0x5eacadbdda39336c, 0xab388f151a79430b
        .quad 0x992b30ad463b3181, 0xd601a9a8b76f6256
        .quad 0xcf9564a0f887ef5b, 0x75ef61f524efee51
        .quad 0xa417f9b52fe2bf46, 0x5f65603b0b597884
        .quad 0x2361e01eda844c6c, 0x7db2a9a1b5520ce4
        .quad 0x2e26221532e9b9ee, 0xcb72071dd399d39f
        .quad 0x9cd13c45b2899966, 0xbc4a291ee40e545c
        .quad 0x86b994822f1e950a, 0xb8bd456537b0ab28
        .quad 0x5fb565103073f552, 0x35740e333888686c
        .quad 0xf4d544d6d286cf1b, 0x862783eb1d31453c
        .quad 0x20c547810378929a, 0xb4f374211055fe19
        .quad 0x539d48d30aa2d037, 0x91efdf582a12148c
        .quad 0x399e7e91fd38c69a, 0x05eff607e184afc8
        .quad 0xed8542240b233551, 0xd2b64ba33f4f6aa2
        .quad 0xf6ff692980215254, 0x5772731bbab1b217
        .quad 0x588cb9d4cbf17d41, 0x5103e06d7a1199f9
        .quad 0xf0300f4508833c16, 0xd2aae5af5c478039
        .quad 0xbedefc79d263c772, 0x8ce98d6d961d082d
        .quad 0x30fcf307c57e7c65, 0x293cc4eea379309e
        .quad 0xe1f63583ed7b70af, 0xfe4122d3b76f1c2d
        .quad 0x7ec52aa8c7ea7774, 0x294cff66775fb79a
        .quad 0x180d22cda744cc37, 0x7be9e82c12eb9106
        .quad 0x408fbba70039238f, 0x5d1ed5839f177fb5
        .quad 0xe4ab5c2c1f55f0d8, 0x5dfec269f5b62f00
        .quad 0x76c677808935ab41, 0x9cd391f87009ae3a
        .quad 0xeb7725ddfcdcaefa, 0xf4fd12da7ddb6c81
        .quad 0x905c93617c592eec, 0x9619792f4311cfa7
        .quad 0xe8ea59ee91b2c74a, 0x174368c3e4ce48f9
        .quad 0x6a03f38152a772f9, 0xae6102079febc96b
        .quad 0x2304632b912aa1cc, 0x1a7331e307e92a97
        .quad 0x469c63026ddc491d, 0x431e42cb48dc1dc1
        .quad 0xe27d128765b8234d, 0x25bb12b0805f53ab
        .quad 0x16d5de122ac7553f, 0x32bc843455967aa0
        .quad 0x553ce047bdc0704d, 0xb67ca508e3311480
        .quad 0xd4f9f5f8e708d83e, 0xa775ce80ea293369
        .quad 0xe69c4672889d7718, 0x2267b4adb626320e
        .quad 0xdaae7aaed80357e1, 0x51a05849965cc4ef
        .quad 0xc0cca5b5c2918b6f, 0x0df7ca3308e475c5
        .quad 0xc5ecb9ab708a43ab, 0x961df4dddb40832e
        .quad 0x5d17b983d7a1543b, 0x02407497dfd8a5a5
        .quad 0xe92707bcc3575f37, 0x76495b1eb1862cac
        .quad 0x95eb26532fdd6775, 0xba2159a3f311bb75
        .quad 0x845654bc542168a2, 0xc0e4adb842a11142
        .quad 0xe564e6d4d5bdc0ee, 0xce8901633e210b4e
        .quad 0x7d144e711eb165d2, 0xee59c4afce797545
        .quad 0x945aa45e745d5856, 0x93e562461a4ec2f3
        .quad 0xdc5994b2165cd916, 0x031f4120e99b234b
        .quad 0x0ae62e3c5b99912f, 0x6b52b756669a94e9
        .quad 0xc3a062fa9ab42089, 0x1b3119b52c876711
        .quad 0x5d9bc9657cd2439a, 0x53a7aecd5fc99e48
        .quad 0x4b6fdbd8a9f1ea8b, 0xcab45acd590949d3
        .quad 0xf7d68c4e39eb0c95, 0x3189b92335223860
        .quad 0x2d538d595a57c853, 0x43469a76b1ff5fbf
        .quad 0x2ee7b907bb7140a2, 0x34cb59f3306e9c3d
        .quad 0x4f78e619f35b30c4, 0xd833f2b943232faf
        .quad 0xe16f5545a2dc1b65, 0x50a752ab292b09fc
        .quad 0x28fdb1725af91d49, 0xa7928c006ba22502
        .quad 0xedcc36e8732cc8a6, 0x1099646045ec800d
        .quad 0x5a044413d2ae8138, 0x328dbedf30e18233
        .quad 0xd3e9aed313bdf918, 0xd712a4d904172c16
        .quad 0xa2da47f5d51532bb, 0x35183bd5a61173f9
        .quad 0x8aa87b4e35a75b27, 0xb80072c547666b93
        .quad 0xa24c61bbf210eb56, 0x4d956bfa9cfc2098
        .quad 0x76632bca9c934c04, 0x1d5d6e26b1ee155c
        .quad 0x6477b51a90254e31, 0xd543e58394ce1c64
        .quad 0xd20c6528ae7c64fb, 0xff1bc19a1cb4d5af
        .quad 0x3b064c139b5437e6, 0xf1ec0a4edf3544c2
        .quad 0xcee36111d4f00466, 0xc247563fd7f3f7e4
        .quad 0x70d6f1a7e7d93c6d, 0x6efabb16e487cb7f
        .quad 0x976fd4b4826b7d10, 0x3d4e956d7b7dcef7
        .quad 0x25c48fdefd7ce3fb, 0x45f9c73800b68a21
        .quad 0x77bef6f066fcfdd1, 0xe8f2ade981685a2f
        .quad 0xab2fc221e3b40b11, 0xfc6f0fde83a59819
        .quad 0x0bc65229bfa0c33d, 0x9e7c65919ff5deff
        .quad 0x53f2eb5d32ea9972, 0x67bf5b73ec014da0
        .quad 0xac2ea9db786b17b0, 0xc3f1791abeded424
        .quad 0xa4111a9ce8f7d823, 0xd602ccbfc43bedcb
        .quad 0xf42f3e32ab42d257, 0x228a858c26bcbf30
        .quad 0xab2ea7ead2f4a3f1, 0x2eb0767a0cc8ec26
        .quad 0x314b1b776d66eb1a, 0xdf5db6c7939986d7
        .quad 0xbb12ac929775fc7c, 0x32efc2e325ccb04d
        .quad 0x610af90223160af2, 0xdd833b324e406f72
        .quad 0x5854dc941963c9a1, 0x54554959041350eb
        .quad 0x809a4251dbccf9ed, 0x4e41a742cb00384a
        .quad 0x30ffab33018afdbe, 0xfd616ee1625bff26
        .quad 0xb9d8005fa8593a27, 0xd71ad55a26f17002
        .quad 0x3eddf5cbc40b9e49, 0x18110d6b1677bcb7
        .quad 0xcea448a3ec6e9f79, 0xe9dc0707a01f3e09
        .quad 0x4e5429edf6719670, 0x9a9513726b58911b
        .quad 0x0709042342e8f7bb, 0xb24a06bd36179bbd
        .quad 0x9b610de394cdc520, 0x389a906291af4130
        .quad 0xd8439ed2151ca231, 0xddbe23854b795d66
        .quad 0xb3acd6cac21b6648, 0x16f346a149b027c5
        .quad 0xe24e9ee283bc2632, 0xff36b749913d24eb
        .quad 0xb279c91bd111b40b, 0xa6476cac91e806ae
        .quad 0xc51e8e371727b163, 0xdc7b7e0de2e1b829
        .quad 0x418eafc689910ec2, 0x80a964d3b814e62d
        .quad 0xe5e9ed4cfcea9552, 0x077e3022c821d69f
        .quad 0xd9fd76d13e154a13, 0x24ec9ccbf79ea42c
        .quad 0xe1bf191eb81dbc7d, 0xe982b1ef5ed2cdd2
        .quad 0xf75f3b2b05adc01e, 0x5ba293ce7795d300
        .quad 0xfdc5fb614f53f591, 0x3eb2efe8f57011bd
        .quad 0xc9cc08a6cc3c8a7b, 0x982aa8bf73ce26a6
        .quad 0xe56a2a718be1877d, 0x9c51e49678b6bff1
        .quad 0xe164ced50672b151, 0x6f718989b2239e8b
        .quad 0x20f59a6ff3b29eff, 0xf3381709eef75246
        .quad 0xa9ee33c1d6a966bb, 0x727cdd03ac9b406a
        .quad 0x90dd120692698e41, 0x4b0197debbe99d20
        .quad 0x0db84f1d64d11e4b, 0x6fafb14552de76f5
        .quad 0x9e5c6e3f8ef6a605, 0xfa7fe55da9dc7f1d
        .quad 0xd79305850a22088d, 0xb619bb2347d4c4d2
        .quad 0x00809a30725e19ed, 0x2ffcba8d0898a163
        .quad 0x69b6325f9e5a29e9, 0xd4b54bdf63a262f8
        .quad 0xf6b25b6aa297ce5c, 0xdf9dd1b32c8078fe
        .quad 0x250f3ae21e811ece, 0x7e08bfb7d4fe50ef
        .quad 0xfddf816f93fd14a1, 0x0a64f5dcffdd18ab
        .quad 0x372888c60f8f2e71, 0x057b45c6437969c4
        .quad 0x2d6e81706380fb6a, 0xb1a942a334bc46cb
        .quad 0x6f353578cad75fbd, 0xd6eab7fa7603c947
        .quad 0x64a93ea5b2f092c7, 0x6a1bb799ed9e3728
        .quad 0xfc3a80a8716f6f5e, 0x53f4368470abda58
        .quad 0x5c46f3c06fabbbec, 0x1d9e3fbb6586c566
        .quad 0x151b84cab6b311cc, 0x6688522e2958cb9c
        .quad 0x7c045b947246c2f2, 0xb755209b67ff0d6d
        .quad 0x799a881a4264cefa, 0x4b3ea86d3015da54
        .quad 0x49c74745aec59fb0, 0x335fdec8b3fd3ace
        .quad 0x54db879867330a61, 0x0731340b94f9c134
        .quad 0xf3f910ef2d612111, 0x97a0500e68d4e55d
        .quad 0xe9f1afb4f844a36a, 0x2b741c8ec9defdc3
        .quad 0x69cddee399419422, 0x7aca99dad4e40276
        .quad 0x7878bdf6208f93fd, 0x575209d28269adba
        .quad 0x5c49214a7392830c, 0xbf0911c6ec30b996
        .quad 0xd6aa4aeddfe3ae46, 0x81614cc3cdf4a610
        .quad 0xd14538b83e9aacae, 0x5e5fa8c783575258
        .quad 0xb437da35c9e35774, 0x8fb7392c4d09ee17
        .quad 0x5a703b3a7c987182, 0xe947fb37469ff945
        .quad 0xc22ea0a8d028ae94, 0x697a8f9e60e1a862
        .quad 0xdc38f8cf6a0e21ed, 0x2589003c500cc419
        .quad 0x34afcbdcee1d3659, 0x89d11b916b3bb586
        .quad 0xb5b717729acffdd5, 0xd2ef258a19823be7
        .quad 0xe507d769980bf227, 0x6ec5a5910359d2d4
        .quad 0xf5d1eba73415d46a, 0x36827f43f10318ee
        .quad 0xf7b4da31c5f82f0a, 0xce6b3877ee476fcc
        .quad 0x02b8c4c3593a9656, 0x39adf506ad63bdd3
        .quad 0xbc3e336b6d6e7917, 0xf79853705dc716da
        .quad 0x0bd3d86d2b7966af, 0x4eba7d937c535d46
        .quad 0xcf2d1769847a666d, 0x3d980c25902cfa8c
        .quad 0x3388782f4ad17249, 0x9348e9068499dd54
        .quad 0xef4f0418dea5e352, 0x8c63521f48ebfdae
        .quad 0x3b020d55ec8938ba, 0xeaf66ebfbba3d1a3
        .quad 0x1bf5686f0ddb8d71, 0x3ba1824e3ba155c0
        .quad 0x8faac9783ab8f53e, 0x87f22b0f86683861
        .quad 0xd58263939857e26b, 0x1506a67b0af57974
        .quad 0xc0287f57b2f91fc8, 0x3df7f86489dfb111
        .quad 0x463a4bfb93099adf, 0x7c022ed2e9f14851
        .quad 0x86704c342fe31c6c, 0x9d5a188c874d0e0b
        .quad 0x669e380f66939522, 0x8e18a32d63046a8c
        .quad 0x36223598468cda39, 0x290e7f10282314c3
        .quad 0x99bd80e020875b76, 0x8062263f5f86940e
        .quad 0xa7488ed7cce0544e, 0x296bf0c80b0955c9
        .quad 0x552e5322be58a19e, 0xc0fed81a1fdc79cd
        .quad 0x43a994f0800bf83e, 0x2f645ac42fe5f129
        .quad 0xe6b45a954abe528a, 0x7faf9a14d5ff4f28
        .quad 0xadd55f0774697adc, 0x26ce2eb24eda0171
        .quad 0x91a9eaf5699bc129, 0x019923dfec3ef177
        .quad 0xffd97a47690a127c, 0x8090bb79148bb9d3
        .quad 0xda9caa5dc0df332e, 0x3d6aa9bf9852cf8c
        .quad 0x79de5a6cac0693b1, 0xf94ab82c9fe821e2
        .quad 0xe8d2dddc26e4d202, 0x14c11eb01011c5b2
        .quad 0x7e187f385064c58f, 0x4ed5039881663e53
        .quad 0xb7f0cd0eecb9bc5d, 0xc3db7ab196b7c6ef
        .quad 0xce2c13024d02e3d9, 0x22eec369bce07b43
        .quad 0x9eb52fd033e907ed, 0xd8400d77e10601d3
        .quad 0x7f07f0f47a861941, 0xb764e7d9d4ee80bc
        .quad 0xfbb4f3264c4a381c, 0x5883145ee484e266
        .quad 0xb5a74c7a58c19559, 0x3931de87db24659f
        .quad 0x1d08c07d268557e0, 0xc40f91d121a493c3
        .quad 0x8da754e89c4ddc7d, 0xfd20db3f352207ac
        .quad 0x4078f3d50192a526, 0x58f79da8483d9343
        .quad 0x5abff1c3a579b379, 0xb37c928c4a127417
        .quad 0x28d3ef6f951d0d54, 0x748d995593c074af
        .quad 0x36082b80e5373c14, 0x0a78358460da2e2e
        .quad 0x28436d0929620199, 0x57d14a1e9e4e927f
        .quad 0x1aed0b1b60ef500c, 0xa2672417d3ec970c
        .quad 0xee4ceb0a7a9aae2a, 0x9d1f8772142c5eda
        .quad 0xeac150ca60a7e08c, 0xef1ec94ffdd0f22f
        .quad 0x3bb00e6dc3d2e404, 0xd6cb7e2ca5657274
        .quad 0x7dafd6d4011805ac, 0x638323aac8f7665c
        .quad 0x6be1aabf788478fb, 0xeb45f1ae86989ab0
        .quad 0x97594c2249b502ea, 0xf4c7bd0de0d44d78
        .quad 0x7c48e942af9e21e1, 0xf6991889121875c3
        .quad 0x9aaa43f5d7490767, 0x12a0d41ca5b2eeda
        .quad 0x351928dcde68c5ab, 0xcfb2a7c1654ef223
        .quad 0x63a0672a1db48770, 0xf92df55c7d033d75
        .quad 0x4f42a26ccd82855d, 0x9627e186319cf6d5
        .quad 0xa5aaab346314b627, 0x0d1ac10aac730914
        .quad 0x3b6c8ff4bd3d620c, 0x5a87846f1bd6e946
        .quad 0x827e35663e3f8377, 0x0f595eceb61328b4
        .quad 0x382e84c883afc429, 0xcfda86e142d1eb2c
        .quad 0x3b187feab7db66bf, 0x09d3b6288dd1b1c7
        .quad 0x1644428453be776c, 0x84488d1fa549fc3d
        .quad 0xe797128a1faa0e31, 0x209f9230deffb544
        .quad 0x9de2e4cb7efaa4b4, 0xa499e2da17be5c56
        .quad 0x8326c2f7834ff9d3, 0xfd1e1865ff855163
        .quad 0xbecabcde9d605179, 0x6b9daa2028f2a33f
        .quad 0xe596558774dfe9b1, 0x1e4e94921c49c8f0
        .quad 0x19ae6e43340ab171, 0x5cd1e756081551ff
        .quad 0x091af6f8e21c3dca, 0x82dcf409e782d6c8
        .quad 0xb75bb9774ff7e019, 0xd13ca5c8b244aafa
        .quad 0x0c78cb0f20e0556c, 0x872d724f9fc06d6d
        .quad 0x6865c372eb625912, 0xbf38043fce0281ea
        .quad 0x5895e0c137bd7f2c, 0x86000f95a31750bb
        .quad 0x64f6fe7620605e20, 0x76958fa12ca73338
        .quad 0xc5a92ea2229d3f1e, 0x64409e2650dc68d6
        .quad 0x63e2583dbd3f77e7, 0xa6bb77d9fb9777f4
        .quad 0x085e1e6113c7c6f8, 0x982de842a8dd5a01
        .quad 0x0b48e236c8b54557, 0x30eb56e292fd23b4
        .quad 0xc5c63753109523af, 0x4f1d113f42cf485c
        .quad 0xbfb5355bcb844a75, 0xa6bcd744bace14cd
        .quad 0xafe6af1f7bd1cdd6, 0xcc92c51cfcc62075
        .quad 0xe4757f81060f6cb2, 0xe34baf8cb01b7438
        .quad 0x03dff22ead7181e7, 0xd0e2ee1772edfb96
        .quad 0xe675578b2ee48b21, 0x119b1029c6caadbd
        .quad 0x50d56dba9d5b908d, 0xd048839ed1e8be38
        .quad 0xfa87a37ed25486e5, 0xee965983cc2ddd9a
        .quad 0xc9d2d257ad4a5af1, 0x114d613325d4f6e3
        .quad 0x6c617a4801de46d6, 0x76eca3aa7c73a506
        .quad 0x326d8db2fc8b39e0, 0xfd44a675ce1c6311
        .quad 0xcdafe6e7bb63d709, 0x936a5ea39dea9961
        .quad 0x7fb11ccfa34cbf21, 0x9c23f4abc52a9887
        .quad 0x2edfa5e24c4a7287, 0xdcd5998032d3b0e6
        .quad 0xd3294b6d7ede10ae, 0x57997de89e9548fb
        .quad 0x95378fd9be11c01f, 0x6792cddfa096f0b5
        .quad 0xb9c7e7eafea7a374, 0x2b9656a731aa66e6
        .quad 0x50aed24dde5ef699, 0x5f6cfb7f40044b9b
        .quad 0x7d6c7192c26e43fd, 0x3203ccff606671cb
        .quad 0x06c59fdd60c5ad07, 0xb235a1141a68d2b1
        .quad 0x4fc63f142f858887, 0xe4be6657e659b88a
        .quad 0xed0d41369e4d6cac, 0x637df75915a19ed4
        .quad 0x2b9f676c2cc27b01, 0x643ff0001a319917
        .quad 0x3fc4c2c10fe605a8, 0x8ac62ef490e6dfdc
        .quad 0x57ec48fd68d1398b, 0x1550ad9b9bb2edf7
        .quad 0xfb5f5e3a5d312fbd, 0xdb61233fead2d649
        .quad 0xe48d68689d24f1cd, 0xa6abc4c85da34309
        .quad 0xc5901228fa57bb0a, 0x2947cef9d73f7ca3
        .quad 0x8733bae241712053, 0x33d41acd211cab01
        .quad 0x761d9b5dbcce52fb, 0x10ff6d07384d76e7
        .quad 0x5d6bfcd0c3b4383a, 0xca778dc42aaf4998
        .quad 0x7c76fd6d8d29031e, 0x588bae3db65352d0
        .quad 0xb233fe4c8c425402, 0xa72727536baa2a14
        .quad 0x68d7af0cbb08d465, 0xf788db945889126a
        .quad 0xc80937b3db0071b6, 0x1b48d3fe568a09e9
        .quad 0x0112662fe34c4555, 0xf2c4ca15c69b4073
        .quad 0x885578d33b3879b8, 0xc3ec94d3b6266623
        .quad 0x63192b3db22f9f6d, 0xe2d25cabf3486561
        .quad 0xda215a2896bde5d5, 0xcfa13c404b4c8bcb
        .quad 0xe8cd7c7a27a52884, 0x8d72dbbccd8ad7fc
        .quad 0x4dfb8179df534c42, 0x22ae8914eae141fe
        .quad 0xb3144d048f7525a6, 0x357bae0126675043
        .quad 0x8e9a6a6937f59456, 0x328fabae74e3ea51
        .quad 0x7ac32c33e89d3f87, 0xaeabdb5574151884
        .quad 0x98827a221c8bdc93, 0xdc99523db22d931a
        .quad 0xd6f319712d173554, 0xb1930d168e83a6ec
        .quad 0xe02ce1c25623fc04, 0xd1520129fd38f7ab
        .quad 0xe4d6c5ce1ed170b0, 0xb4bd9e7c8b3342e0
        .quad 0xe2dc32eba73de7d0, 0xf2e02be8e821e256
        .quad 0xe41e3f8f7f530524, 0xbb4eaa03e6d8e819
        .quad 0x69e6471c8e8dd65b, 0xafe497709c2f84be
        .quad 0xc1d124b673779441, 0x65b54b9b93d9d126
        .quad 0x45c872b1880b3086, 0x380008689a1e94eb
        .quad 0x44699c6a6f262159, 0x87a69ef310bbcbe3
        .quad 0x12913c7453ee15a4, 0x9fa8761350a81e5c
        .quad 0x9ec63c8cef0123b0, 0x1125c90e2574ea73
        .quad 0x71770898e3a89ae4, 0xebcfeb1a82dbe93c
        .quad 0x8ee4694515ddcf0f, 0xa2ee32cd9111f349
        .quad 0xa2ce21bee4e6442f, 0x28a7c8410eb061d5
        .quad 0x4509b4085fb897ec, 0x55abcdd623347b0f
        .quad 0xf7a20e1a0155d3dc, 0xba3f9c0eb28f3c21
        .quad 0xa6a00227aa304e35, 0x24cd14b9649264dd
        .quad 0x72eb3eb2133682b3, 0xe6af6b62d266fc14
        .quad 0xa52b4be8d3fa42ec, 0x65d3e6e36b17ae74
        .quad 0xe58fd8d18b59524f, 0xb965ab91b757ffc7
        .quad 0xa5afa4b1a9f23479, 0xb96b2d2d2ac76cd9
        .quad 0xdc31b2121f1f3785, 0x661d80b80c6def97
        .quad 0x4fe77114b95d3727, 0xfbee66488353bce1
        .quad 0x23e89f493a20944e, 0x9e72d2bb1f99d3c4
        .quad 0x35f86144eb9a34a8, 0xe424e3b6c37d023b
        .quad 0x393ceffa3e52f360, 0xddd192d4d727902d
        .quad 0xcca8c124e146464c, 0xcc22fc6a2ef2186b
        .quad 0x2a9673b68ed0a15e, 0x6fe2f8953b14c676
        .quad 0x4e231e3a32241406, 0x44e9dced6a386c57
        .quad 0x0ae04bc2b8f05b57, 0x587f291c826b0e3f
        .quad 0x5b788b466e6be301, 0x030a2c7f22715fba
        .quad 0x832e59d7a768b0bb, 0xa5ce6685ffffc2d4
        .quad 0x24ab599330901c8a, 0xbeb851825838306a
        .quad 0x4e08a9864c1b4994, 0x5567cf0b0c6ae92b
        .quad 0xd86dc915d37e707f, 0x9c083b1f1e9ce84e
        .quad 0x26e90b8b20c08241, 0xc677f37f2d0ca685
        .quad 0x26567dc12600ab4a, 0x5810a066c550669f
        .quad 0x05d57cf52be07dc9, 0xf22fe2e5f6ce7fc9
        .quad 0xbc202edf81fc3864, 0xa99b127960a855ce
        .quad 0x452c5d8aaaa64f74, 0x45de685fed8df270
        .quad 0xb6ba33904350c316, 0x8654066f26bb231c
        .quad 0xdf55fd9a175c6f10, 0xa9f05da637f363c2
        .quad 0x89dc75e021888b3f, 0x146a2c80ee63512b
        .quad 0xecaed5603e4d77bd, 0x80e6035bec1724ce
        .quad 0xf981a3ed98743c0b, 0xcc45675bb6a40ffb
        .quad 0xe15279cb63f4aeea, 0x0a5ff6f4a6c4705c
        .quad 0x29c4f24d66d2ef63, 0x35f5cd5f61f34213
        .quad 0x0b8db7d6f535e36b, 0x4a4fc002928b7b9e
        .quad 0xae04de26702f8f73, 0xec150358f88c9a6d
        .quad 0x3a7f9128c063310d, 0x9f8d0b82d85b45e8
        .quad 0x9bcbdd6a47fbdbe5, 0x0b1c64208257db07
        .quad 0x66b02e4ff84daaa3, 0x72b1a5bc8da730d4
        .quad 0xbf355da60f7a0f55, 0xa7531f8b2cf1940d
        .quad 0x3467a358bbf14648, 0xc180b854a2792c04
        .quad 0xe2aed1a17f519459, 0xc5e68f424b668f2d
        .quad 0xd023848125ce1915, 0x0547568ac1207e36
        .quad 0xa22e58efe0fb547b, 0xdadda0403159bdd9
        .quad 0xe0687dd01efed2b6, 0x3f92221428bb072e
        .quad 0xe58fa8044e7934ae, 0x1268fe2df100741e
        .quad 0xc3340afc9d4918ba, 0x77ba1e92f7dda470
        .quad 0x0f4357d488064cd7, 0x721311b7c52c1aa7
        .quad 0xbb583469acbae20b, 0x3100cbc9935ad9dc
        .quad 0xae42d6f0c8ad2f28, 0xddd6ad20bd189bea
        .quad 0x5fb52354f7bd9643, 0x6f1b0daa2a6047f5
        .quad 0xf5333e439bdfb01c, 0x4a7cda4278ac4eb9
        .quad 0x15d21f984a6e0f35, 0x58256bba8287b5b9
        .quad 0xf0018159034ecf5e, 0x6ca6edbee31c1e5b
        .quad 0x3c9856b43b638d0c, 0x5da7f8d3bc765bd2
        .quad 0x76ae5ff706a17eb5, 0xd7e86d1df429c241
        .quad 0x08777ce34768e66a, 0x5f07ba5e3b0da206
        .quad 0x107d1569a03ccef7, 0x8d6a6e92c519bb61
        .quad 0x5bba8257eadb11b2, 0x1e94776b3b927d98
        .quad 0x0bf8630da4ea01c2, 0x2c64245cff446e14
        .quad 0x4e9002fa8fbb380a, 0x6e422f530bcd0625
        .quad 0x6e03458387a73659, 0xbc7a4013449d13a0
        .quad 0x54843f186d7ff2d2, 0xfe7a3e90ed8c8539
        .quad 0xe9369057b1f2d563, 0x88d5e07814c06904
        .quad 0x36f878d0c85979da, 0x194a75872e0b7a38
        .quad 0x938f4243fa03df26, 0x7c984192fd542825
        .quad 0x16218a7a3e0ab4dd, 0x93742a823f880618
        .quad 0xb81f1ec6f4d1649d, 0xb6c1914d8e77de3d
        .quad 0x4696057ef831bc38, 0xa7f3804232fc41eb
        .quad 0x70436bf1e29c8035, 0x627bdfcb374edba9
        .quad 0x628b27cb1cb1ac75, 0x70fd9608f0892cc5
        .quad 0xce0495f0c8ba2ed2, 0xee72a8d85e28a861
        .quad 0x7c6916a3f6d4bc72, 0xf660a076a34a2e11
        .quad 0x47e5e7454baac01f, 0x9088a46be30cda28
        .quad 0xa0215e7f8f019418, 0xa139d873e409edd9
        .quad 0xef6f3551b2649a89, 0x3c30fc614bd9ab6b
        .quad 0xe0550559a0756c2b, 0x2da75da92726ee0f
        .quad 0xaa0950bc72b4eb96, 0x5ddd19f2a81e6115
        .quad 0xf10e62dd99754084, 0x01190900fd3a3504
        .quad 0x216d8b16e2041816, 0x16d004c5000bb200
        .quad 0x1d5b858085e4acd6, 0xff5e2076d3bcd9dd
        .quad 0x2e9214c5a7e9fd59, 0xc4b58ad9486adaa3
        .quad 0x0273c6b7fcf83b2e, 0x32fbc69dde88cb80
        .quad 0x42ef5a725a4e6797, 0x668e7c713e732be7
        .quad 0xd062567f0c9e35b4, 0x6d8644cd9656ef5e
        .quad 0x6621622253cae536, 0xff4ba3e28efdeba5
        .quad 0x24b7638658d19a53, 0x18f4e979582e45ae
        .quad 0xb5ca4bf593fe1107, 0xe6fc411f3d8f2d13
        .quad 0x4481974919289611, 0xa64ade9c3edb1e9d
        .quad 0x8398867acf3521ff, 0xf3bb8ac8aaed95c4
        .quad 0x77460586ec16ddad, 0x90905153dc0baf70
        .quad 0x73b4f1982c813c95, 0x71737e3ed212fa51
        .quad 0x5e3582ffeb1ed3d1, 0x57a0bf5387e1eea0
        .quad 0x9c77158a3bf95dba, 0x19240787ba569ff9
        .quad 0xfd8679fcc8429063, 0x9712b98138809388
        .quad 0x9fdc72da90a7fed8, 0xba49348935596cc2
        .quad 0x5ccde64c64892648, 0x1cacfe3be8db1a69
        .quad 0xbc751b05197fa259, 0x952caf8aa25123cf
        .quad 0x8ac391ba45af431b, 0x626c22df79f61e4d
        .quad 0x61c1d355fc436030, 0xd072e7f4c7925f22
        .quad 0xb315e68570c712d4, 0x87a29e40a7cf0af9
        .quad 0x29781f789c734367, 0x91052d5a31c38efd
        .quad 0x4363c610bd527d1a, 0xf4c6ac2c50c44673
        .quad 0x701860dce4ce9856, 0xb7cfef578fca35ad
        .quad 0x73a6f4b9979fa80a, 0x73a33dcccd83e0ee
        .quad 0x06fde50d57c6c6da, 0x7c988f5bc0b5530c
        .quad 0x08177423012d14ba, 0x9b978984bb59958f
        .quad 0xe6667f157dcd48b5, 0xfa8e2ab60879de35
        .quad 0x5cdfda36b4985a3e, 0xe4e8831e88c3a9d2
        .quad 0x92cd90bd7fdd95a2, 0xbf366220fbcc3852
        .quad 0x35e8c4efa74b213a, 0x49e4d5b357159d3f
        .quad 0x5e1dd595bea31d96, 0x8889a7df5b93ae68
        .quad 0xaf6111911da85829, 0x8b28bbd536eb67e8
        .quad 0x8a468122d85bec25, 0x2b43d35cc4a4de22
        .quad 0xda567e069d723819, 0x3ffd16396bedf2e1
        .quad 0x7ceee228441eb4ce, 0x96d6f71f49775ecb
        .quad 0x8f59832a8bfbee38, 0xf3c79fd7a4bec3c5
        .quad 0xa57a14fb0acf194b, 0x8bc3405e3e44dd76
        .quad 0x01b2b72bcb23495a, 0xa2eabb8a7b22db70
        .quad 0x227eee94120f2cec, 0x38f3ba8606f2a45a
        .quad 0xf2c97c0c37e97660, 0x84ae009434e1eba6
        .quad 0xa1c37196889a7de4, 0xb322451bec43ddfa
        .quad 0xfc4033c431609c27, 0x180c220883048a28
        .quad 0x8dda1f12d11d4d03, 0x20732d3f5b490396
        .quad 0x3cf14ee3fe5cbd18, 0x1251130188521ecb
        .quad 0x32a33dc94ff9d4e9, 0x37dc261ac2fd253a
        .quad 0x335ff23e6c0af8a2, 0xf65ae2850ed39bcb
        .quad 0x7a1d01f0b504bbb6, 0x4dbdada11f953f48
        .quad 0x671a2572761e8537, 0xfe95feedf79b4997
        .quad 0x03ed4c935c072073, 0xc3a5fda9b228b8f3
        .quad 0x18223b517404eb78, 0x10cdb42bfec28bc1
        .quad 0x055caef9be4d7818, 0x93d5efd9edd0fe04
        .quad 0xd44d2289f25a285c, 0x648ddd27aa600504
        .quad 0x8ca13fdce99bbeb4, 0x004248d4d4a48859
        .quad 0x1d724e37dafbc10d, 0x9d10276b4d4c3668
        .quad 0x964e8b0a2e690c82, 0xff0206aba52df3aa
        .quad 0x861b9e8efdd6f0da, 0xf34b07bc7ec8d7e9
        .quad 0x6267185bb31739a4, 0x7f166ad486b0b9be
        .quad 0xf8127f85f09477a6, 0xe0ab73730d678d0c
        .quad 0x85a39a735210824e, 0x9c903a241d54e80c
        .quad 0xe4091593049f7a67, 0xf79df77bd4a0805e
        .quad 0xc584a53784d87942, 0xac53dc10ff66b22a
        .quad 0xa7f2a230e8d98625, 0xe762f72b6c28ff2c
        .quad 0x85639ce3c30a9e8f, 0xaf6ae3dde81ff870
        .quad 0x26d2c0e861c5e1c4, 0x411289b37ca057e1
        .quad 0xd16490d53908195f, 0x14d04e8772076a45
        .quad 0xafe15074364b5f50, 0x7307f375eed2006a
        .quad 0xbcffe8e869e92065, 0x79ebae2379bd1dc8
        .quad 0xaad39ee5f846d208, 0xc2fa70a09cbf37a1
        .quad 0x159141fd37e367c7, 0x8d77b07ac24656e6
        .quad 0xe85eecd1d13f2016, 0x0e1a4d9407b17d12
        .quad 0xd114f6514bdb5d21, 0x94c2f61888b8d2c2
        .quad 0xafc462cfbae43435, 0xfd297e09ffa6fa21
        .quad 0x8147d6be4bb202a2, 0x4e87a2830e7dfe09
        .quad 0x998b3d7869e6d32e, 0x3ff852a97375b317
        .quad 0xc1ddf99d361ada6e, 0x2806883f5bb86509
        .quad 0x6b8fbeda29b114fd, 0x53741a1bb74727d3
        .quad 0x108e34422f45bebf, 0x2637ba1d34755b4e
        .quad 0x7ed123e29f2433c8, 0x5b1d30dc9ff104f3
        .quad 0xbeea28e33dbb8bc9, 0x6d7ca686b163c7f1
        .quad 0x299efd6cb975c2f5, 0x80171953ad87dcc9
        .quad 0xe5181bbc893a81f6, 0xc101093a0fc7fdca
        .quad 0x7cdab76f48ff4903, 0xd1064555389106eb
        .quad 0x040249dcaffae26b, 0x3306b2c0a775615c
        .quad 0x8883911cdce64e44, 0xee92999d98cddcba
        .quad 0xaa0df1ee9a41950f, 0x0810916bd86844ef
        .quad 0x2cab934804adc138, 0x593debf6351cd1e0
        .quad 0x4db5f04ccb316b9b, 0xa5840a0d26de26d0
        .quad 0xc83b0186ebbdb319, 0xf8469cf3b5efc6ef
        .quad 0xb18a89f06852ac1e, 0x3643fd96fbaa6169
        .quad 0xbcf187a5427abd62, 0x45cd93cf32774b29
        .quad 0xd5a4df1911851b0e, 0xdfe10a09fe985d7d
        .quad 0xc092c334a9518268, 0x90ce7b8abc0e0c1e
        .quad 0x814559ee861f92e0, 0xa3db138e2e2744c3
        .quad 0x1dbb3429eba93206, 0x27acb803a888ae27
        .quad 0x26cb706a5696c203, 0x4ee3e9bd326d3bd9
        .quad 0x7476d2d30f00922b, 0x1f5af4d24559dd04
        .quad 0xed5b75abddfffc90, 0x921b94a6d816c20c
        .quad 0x433aa0374baff5be, 0x77f0da1e142f4573
        .quad 0x84e848ebbcd5c904, 0x29db22a6c13ce3d8
        .quad 0x14d42b787d37e80e, 0x8a8db6a15a879503
        .quad 0x3b3655f256319a8d, 0x26f43af8a7753988
        .quad 0x3e413938dfe78ca7, 0x86bb00bff877d9a6
        .quad 0xf6d2b43b84634209, 0x26ccc2c493acc29c
        .quad 0x6e6d4c409ee8365c, 0x376c03f2185994d8
        .quad 0x64bce3a439cdeb1f, 0x2c3f917482defb19
        .quad 0xf8a2d99d5011f422, 0xaef21b18f7e55b54
        .quad 0xc3b73345dfc0f82d, 0x856802acfdb90823
        .quad 0x84430f8a087497bc, 0x18c20b81529199ee
        .quad 0x1cfd746bc1656485, 0x96da3983f7fed9fa
        .quad 0x66a0af2868afb383, 0x381b9975afc804cb
        .quad 0x59b2a815f98e5878, 0xe5a08abb1f29a250
        .quad 0x5b046ee4b73f23d8, 0x8b2b33ae0f85dcc5
        .quad 0x8cf81d7270926a06, 0x79ce4e9eead7f0e6
        .quad 0x29d5238b6873d15f, 0x285a39ff81dc691b
        .quad 0x71a4fe7964578924, 0xe1d09880e518ec38
        .quad 0x454e588b3a38238b, 0x28a6e596a1b9ee8b
        .quad 0xc3ba178cbf3cdc6a, 0x2c75c5a1af251709
        .quad 0xb688e913f76b3f12, 0xed38962f83a8c408
        .quad 0x82366f45c1fc737e, 0x64c4b0d2b9ed82f3
        .quad 0x83fdf88ece37d93d, 0x6948d42be83fba26
        .quad 0xabc0cb0a638b46c4, 0xbb2e6a0c2ed1833b
        .quad 0xa822bfc569a8bfef, 0xd292cb88b6988ecf
        .quad 0x2ede658bd1190840, 0x65543e8458afa4ac
        .quad 0x868c81fc857d1fdf, 0xbefd60e92a074220
        .quad 0x625d97398ccd628e, 0x42bdce6034f6f418
        .quad 0x38a3acff061ba298, 0xe14b5a165477c445
        .quad 0x921efc9422c28474, 0x5fe89814528fdc1f
        .quad 0x5b68a8bf7a29e160, 0x3fe1002bb1adb24e
        .quad 0x2bf69b68bf306630, 0xf7ab1540a9e1ab97
        .quad 0x0f50abfa47417a0d, 0x2f01d730048a16e5
        .quad 0xa06f1ff4e2ed66de, 0x8a3fe74766b455e6
        .quad 0x85ecb1a5bc7dfb6a, 0xb405baf4292ddb89
        .quad 0x8af78717ff83d132, 0xbb3334b0f4f53b72
        .quad 0x1aefc9e610208519, 0xf035aae1bfbc91ff
        .quad 0xd4b3da266111399b, 0x925ac19167265ffe
        .quad 0xbd2d41c71a25ad4e, 0xc98e978b534fac01
        .quad 0x8cb38c35439fccb2, 0x19b83efab9965830
        .quad 0xcc67f71e44df533a, 0x08f9637e07ccecc0
        .quad 0x93c37faaf426dbdb, 0x1ea962ee646f438d
        .quad 0x3b3bef8075313819, 0xa8fcd55805120bc2
        .quad 0x5de8f733b4ebfc6b, 0x839b7b81ae78600a
        .quad 0xcc5d2cef798d43a4, 0x43abeea3d776bb8a

// Table 1

        .quad 0x352a4550bef7bc12, 0x16b99190c383606b
        .quad 0xd12cb0c0827b6388, 0x4f235337c1874514
        .quad 0x5c0b8d3326ec26d9, 0xe5bf6da904c4d486
        .quad 0xc36f78e8dd0fadcb, 0x4976441eee2f6c60
        .quad 0x53d9b4f6e77631a0, 0xc27c2a6668188d98
        .quad 0xf38e1caf99d5d97d, 0x6d44f448a4515346
        .quad 0x86b6fac7e953f7ea, 0x46ffcc2d030cfb84
        .quad 0x825d927aa8f388d6, 0x35ac4ac52e5bc0cc
        .quad 0xe56c45c08312f439, 0x6c706b9c65c163f6
        .quad 0x1f314d98d24a8cf6, 0x6da93c148e3cd47e
        .quad 0x371ff631a1ae8f3d, 0xa38f58a925459689
        .quad 0x6217733aebe97572, 0x5d061fcf1d72b5e3
        .quad 0x7fafcfc23d26ec1c, 0x0334029710b00a7f
        .quad 0xfc643bdb67248b01, 0xd96a1344911ffd05
        .quad 0xbd82c042f3181b38, 0x4a613c34bba5ebe6
        .quad 0x146c8b6f35c7476e, 0x87f78a82d81af9d5
        .quad 0x881deef0642986a0, 0x6575a4668da09fa5
        .quad 0x4b7575eaf460ea5c, 0x1b549d18533cd3bf
        .quad 0xf709b94f369097f5, 0xf82f409ec9bad291
        .quad 0xcb2400584eebe970, 0xaa0e5481b557aae8
        .quad 0x2b7a42e414d6fffa, 0xc8eeec3c0f2039f5
        .quad 0x12ce849efe392d5d, 0xa75923739148131b
        .quad 0xb8488b7104dc38c6, 0x1227d5d11d35508b
        .quad 0x376d5dce21a8ca6b, 0x5c3ec205e0100434
        .quad 0xdc3e3d04e7757168, 0xa8ff2a748d47fee9
        .quad 0x23072b44403edf02, 0xe99b059ac0f22c4d
        .quad 0xe772adb4e0afb21b, 0x817bb9f6ad9ace4a
        .quad 0x57e31740d5e10e84, 0xa603a0c063a8c926
        .quad 0x5ebf238102168a3a, 0x7c4d1fbf5ff0a864
        .quad 0x42acc7d83c3d2a75, 0x963a29e875686173
        .quad 0x8b618bb126f32c59, 0x961fbc877d46a50c
        .quad 0x74a18256af818eb1, 0xd0247219119c607a
        .quad 0xea4edfbcadf28213, 0xcd01b7c1f58c8a0c
        .quad 0x45f0e9cf9fcdbfc4, 0x2f555027cfaadfbb
        .quad 0xe85efe96b40751b3, 0xdcbce5392d9d7f53
        .quad 0x8723e8d13627d687, 0xc514a815830cfdd3
        .quad 0xcaf673eb0d2ec273, 0x70c18bff4e421c11
        .quad 0xaf9f895fc86ccbe7, 0x530f1a9206f3754b
        .quad 0x678bd64403f6c58e, 0xb67a71905d70a875
        .quad 0xb1f6cce4036b4b81, 0x7913c54f857e38a8
        .quad 0x2f7d6808512b035f, 0xb51504898c4d0f0e
        .quad 0xf1d0d5b8374533ec, 0x06b7fc5c1fdadd04
        .quad 0x479b896ad24b0e35, 0x066462cb27beb3f1
        .quad 0x7b6c51880ddb18b6, 0x9b5cb0542b1e3267
        .quad 0xc29778493ca93652, 0x9e98d3c991b9b2f8
        .quad 0x24675a7a8afae6c9, 0x2311a02807ac65dd
        .quad 0x40cdd200a4b0f580, 0x84afbd1068adc941
        .quad 0x7c3bd09bd6cf4a59, 0x4679157b5eb655d3
        .quad 0xa63be6c8754e0add, 0xddf5f8d81c342dda
        .quad 0x96ededbb01a62347, 0xa8293eb06596fd81
        .quad 0xf0a943db3d1e30e4, 0x82cbbfa99dba8b64
        .quad 0xff298153c256b74a, 0x29917e128cdb8134
        .quad 0x9477d6e288024097, 0x9935c89b21c46bb6
        .quad 0x3f341b4306acae79, 0xad2d8790bb6d4325
        .quad 0x5bca9705354ad3d9, 0xa3f80e38d1974160
        .quad 0xb0838629acd71a97, 0x4dbf5aa8db1d52bc
        .quad 0x07d10d2d5d1e59a7, 0x025d7ab6078b444a
        .quad 0x20379689514055a5, 0x96a47d90034ffd65
        .quad 0x88bd09acb5dbfb7d, 0xa73c01ffa61a5395
        .quad 0x5e7e82e28175fc00, 0xb15ffd38b3a7fc55
        .quad 0x0b8f5ce34815d037, 0x65d16bb78991cc37
        .quad 0x9809d10edc745be0, 0xb1985282a9c05bb7
        .quad 0x1e4e45d7f1868de3, 0x051850e1debf7991
        .quad 0xfd065c15abab7546, 0x56fde335493264eb
        .quad 0x2db6ac4c64570847, 0xd14aa3773623dc6f
        .quad 0x41c026f2be8090df, 0xb1d8ad2e8953f19f
        .quad 0xbc93a6e4c2d5f766, 0x62a30c11cc615ccc
        .quad 0xc477652f94135897, 0x945695c19180c055
        .quad 0x36cbc3c7d8e04ddb, 0x967cc71cad044341
        .quad 0x2b7460c848a39e50, 0xff0090832429af31
        .quad 0x590ca8097270a6eb, 0x0f2702ee78788371
        .quad 0xacefb473d9bb526d, 0x03a2dc0faf4f5a39
        .quad 0x5f167da6d1b9cc09, 0xbd9dfb428c3c66e2
        .quad 0x1213a517ea260822, 0xed8064ee392db3bf
        .quad 0xfc6f8baafb83cff6, 0x08d80492b6b736ac
        .quad 0xd77c315fd60f1b7d, 0x9c4317272ee769b9
        .quad 0xa3fc3de98b4058ad, 0x0432dbbad1a07961
        .quad 0x732667e133107551, 0x8d555501ad7dccfd
        .quad 0x76bd6437c8167b74, 0x73710d2f4be81f62
        .quad 0x8c3b193e1d38e1fb, 0xb6af187426b6310b
        .quad 0x80ed0bf884f5c818, 0xa71659ce566adb18
        .quad 0x4f8e4b08416146f5, 0xa144becff777ebc3
        .quad 0xafbc539a864895a6, 0x2f9d0f42e9fe69b3
        .quad 0x8836deb83fda86f2, 0xf209658903c96f62
        .quad 0x9724e6b5545360d6, 0x985d8fb40e7e598e
        .quad 0x74d1355b7d1b1082, 0x486f1187e19e2aeb
        .quad 0x03fde01f7072fbe3, 0x86231300a77e890a
        .quad 0xd5e3f2328dfc7232, 0xfdc442ae97f49a51
        .quad 0x97524635a1764a91, 0x6d8d05edc8f3de84
        .quad 0x62b71e56b4afe2cd, 0x791e644e2ad751d5
        .quad 0x2756f1cf9ed19930, 0xe57b2800a3d38788
        .quad 0x6350f4e131ee9837, 0x5fe3615796302b28
        .quad 0xacc0f764571a164a, 0x30df89f28c7013eb
        .quad 0x3305725639386ee4, 0x624b4513a3488538
        .quad 0xec7171dd3e14c5b4, 0x90fc1234d5491e55
        .quad 0xca32c89ea418c153, 0x599306dbc4a26624
        .quad 0xa35b37badaff0fbc, 0x2852c052ea59a8df
        .quad 0x3388daaae83f17b7, 0x0e2ddb518901f99b
        .quad 0xabf16d42c0a931c2, 0x2c5cf660371eb604
        .quad 0xdf87837cec4bb8a5, 0x9ea51f788d750fed
        .quad 0xc13e013a18a74242, 0x39788970b949e4c8
        .quad 0x401d1c70a328facf, 0x474f9da4468fd3eb
        .quad 0x0167a30d02c47073, 0x8a34a4549e9079f3
        .quad 0xd58420f5e1ebc7de, 0x872ce9928ce71a38
        .quad 0xc2a1494fed6b73fb, 0x96b715fa185c88f4
        .quad 0x0474c24bd5020c89, 0x597a4afebe34b2c7
        .quad 0x668fca8f8dd0a272, 0xdcde1f47b6670b83
        .quad 0x929a3813876df363, 0x9f2dc51c25b0718d
        .quad 0x71d046d597080506, 0x458114a9dd951ff0
        .quad 0x1e324af2f2de54a4, 0x120c4831fdc20b9a
        .quad 0xa6534be74a98c2b9, 0xf2e25d68043e2d0c
        .quad 0xd901b355d76a6dc8, 0x0f3865d2cf1cd23b
        .quad 0xe1708dd5a976b779, 0xcb00ba66b19424f4
        .quad 0x215b345f4896518c, 0xd2695713ab186f66
        .quad 0xb2cabc0c456b393e, 0x46eca0cb4af1cf13
        .quad 0xbdf2fc436b1a8710, 0xb93e3726ec0af98e
        .quad 0x9c6b3497e9a2cbe0, 0x09ac7cbbc30a8381
        .quad 0x230ad3efdd1ac94a, 0xa4391ccf8bfef899
        .quad 0x5debd3cef8a21c0d, 0x3197a054f207f07d
        .quad 0x115c7d2468b658a3, 0x4e58aca9d6b03913
        .quad 0x6e7be485db0d63e1, 0x687c7f654a421a55
        .quad 0x51ba5f4dd83682fc, 0x88aed6b5684ccb97
        .quad 0xe36d70f5b21538c6, 0x048eb708e2ef78fd
        .quad 0xeb437169af29fade, 0xcf079e9b5942ae0a
        .quad 0x7100e11d7fe6c223, 0x973f440ff3690672
        .quad 0x3d424ea7e7b018fa, 0x3aad720f000ecd2c
        .quad 0x1750c16f39fd3c83, 0x415faaf87402bbce
        .quad 0xf641c9c9b8135bbe, 0xfbe7618cc668dd02
        .quad 0xac384a93d36b4f34, 0x82581675ab41e466
        .quad 0xa04244082d2ec9ac, 0xd33fd427bd0a6953
        .quad 0x9eaec7a84a627029, 0x7c33dbd3029b5c14
        .quad 0xa61ddfb4ce082022, 0x56d88d3091acbd71
        .quad 0x894ef4e0f2aedcd8, 0xd21ded5d2a1f050c
        .quad 0xadf7c394c1fc4092, 0x276501dcb72fa03c
        .quad 0xd275f729c34a5590, 0x9d4326251a51a7e4
        .quad 0x32019042761fa23d, 0x607b45e680581483
        .quad 0xd1554b0bd56991d7, 0xd242dd1e304dc492
        .quad 0x89e88bc52db50653, 0xfce6015afa248c5c
        .quad 0x4f5fceb0ff9f953e, 0x36371176b19fd698
        .quad 0xb76d37a13bb47f3d, 0x70fa23ac0bb2bd80
        .quad 0xcf5a6a1e1fe7fc22, 0x07c2ec00c5271629
        .quad 0xfc075e4d3b18b3dd, 0x5a2388f3e18c32be
        .quad 0x30d40a986e388a02, 0xd96818ac1b1dd5f0
        .quad 0x5478ced5f39e6bd5, 0x2a73684a6a36d122
        .quad 0xfd0e7d746d6cba42, 0x00bb7f8979126197
        .quad 0xb682f8567edfba52, 0xa3aa73251d731c3f
        .quad 0xbe5187c48901ab65, 0xdd051093b5c80c4d
        .quad 0xfe365d440327ea41, 0x8d4013067ef94740
        .quad 0xce1bca01dd0dfbd0, 0xd27f40b5546bc32f
        .quad 0x4521fb5ba802c549, 0xe45ff4a0d825dca5
        .quad 0x3337c002245568ea, 0xceb6495f631387d0
        .quad 0x80c67c2dfd22ceff, 0x864ad1413e80bcc8
        .quad 0xb9273b6b3280a7e2, 0xd2eeb3205fe4f8f9
        .quad 0x6136e436534c9164, 0x4b4123ff45b9746e
        .quad 0x96420f929fe23c3a, 0x54cda0152cba1d61
        .quad 0x74ef5512181e4d0f, 0x40435307d9d0dd73
        .quad 0x851a17f75d7ace91, 0x7d499a2b68bec9a8
        .quad 0x38dac56f3e5dc660, 0x0a1c8b224386b264
        .quad 0x3ebd860de2b252c0, 0x76c9adc517a893c0
        .quad 0x1c25fc1c158cf120, 0xfb2e4da8d76ed549
        .quad 0x629a8c7befeb5459, 0x201fdb887f99651d
        .quad 0xfd7501290fcf3bac, 0x029711ccc9670d4f
        .quad 0xdff112eb5ead007a, 0x3ac960b1265cbc23
        .quad 0x5b506b4efbf990f2, 0x661d10005ff9a4ec
        .quad 0x4e0e5c127a78117a, 0x9e8f9f2736e8f2ab
        .quad 0x67e2da8abce7860e, 0xbc4aef66c1cd45c1
        .quad 0xeebde1f5f1e4ad85, 0xbffc55dcbd7d9537
        .quad 0xefe53045f44f1f25, 0x140b7c2a0c90f7cd
        .quad 0x8244f75fdbdb67f4, 0xfca1c456937053b4
        .quad 0x1e17462116bde17d, 0x4029690c21306785
        .quad 0x437c4062eaa64592, 0x7242dd6074784f5c
        .quad 0x19a2e51989b23ca3, 0x04e106ed65d60f3f
        .quad 0x4d9e83fecccd77d2, 0x4fc5eceac6357140
        .quad 0xda5fdd097c0542e8, 0xb1e618ff9a13b585
        .quad 0x16f663bcad2bb9e4, 0x4d94f0f487c35942
        .quad 0x3d468dde21b8b0dc, 0x596e0d1f5b2d02f8
        .quad 0x45013f1c11a66742, 0x65e8cb4351e4550a
        .quad 0x03b3f050477fb8e3, 0xc7bd74f9f2613abd
        .quad 0x10281d33f17d943a, 0x073b8991463243c7
        .quad 0x9b9186afdbce8b0e, 0x6086e4beace76ccf
        .quad 0x796c957363fbbb0a, 0x0da7fcfddbe78559
        .quad 0xfb64014e6c3c9dde, 0x8abe9b6de0ad49fb
        .quad 0xce8fe5ead109debe, 0x5f0e2c25481e35d7
        .quad 0x901062b2207991c2, 0x732158b10ca227b9
        .quad 0xec60ab9721544b35, 0x0374a2d7740bb29c
        .quad 0x8c8aabd5671d5308, 0xbcdc214318d52e8d
        .quad 0x2a75e512748efc46, 0xb339a6279ce2ad2d
        .quad 0x3b8aca9b4249d3cb, 0x73d7bf49555a21be
        .quad 0xe7af4927b18aa82a, 0x9c3b30bd0908f871
        .quad 0x427dc2b33704df6b, 0x74d67f696e8ca2cb
        .quad 0xc57e2e4625265bc7, 0x443182072e699516
        .quad 0xb21bd651b3e6e202, 0xfc161940ac17ee5a
        .quad 0x7466a17f39cfa57f, 0x18890e6fc5e8bf9d
        .quad 0x6e0efe3e7b947163, 0x8a1344a5c25af3af
        .quad 0x234a4ca0ca6eebec, 0xf7a086e924340c95
        .quad 0xf9c5506544e74578, 0xeb584e7a726c603f
        .quad 0xdfc342dd4031ba98, 0x57a605ddd39ddd44
        .quad 0x1f968805d0e398a1, 0xd206084a7995800e
        .quad 0xafcc06a46103c95e, 0x24767196c4190dc5
        .quad 0x8706373e0ddc9251, 0xbce16180dc0c9ed0
        .quad 0x4f36fac2c86d3cd1, 0xb6610971a4da1da7
        .quad 0xf0343e0e818d6a4f, 0x3ed3fe0b5b9b9cb8
        .quad 0x0049a6e2f90350cf, 0xf8b85946e2f6ea1a
        .quad 0x62f097fc6477568b, 0x06e3ef6d36ae01a0
        .quad 0x5fb735441c60ae06, 0x782c8e92514d70c9
        .quad 0x4138feae3dc55dae, 0x03a67ab70ba54fb8
        .quad 0xeae24653bb4fd183, 0x97372b54843da433
        .quad 0x54ed15f2f6524cd7, 0xcb3f156428f8c809
        .quad 0x8955ee88fde1873c, 0x92bff82d5653082f
        .quad 0x811cccc826692a48, 0x606624e78c679fb7
        .quad 0x3c44b2cb738eadd3, 0x1e8f65207d9c0453
        .quad 0xc4ec84a174746b16, 0xc7e1c60f96b1e664
        .quad 0xb3bf0f0f48b7e88f, 0x8c063e3c2e117245
        .quad 0x2c08fccf2c6afbc4, 0x39c673b75ba9ec4b
        .quad 0x1423f3e464d858ca, 0xa467dec18a9feddf
        .quad 0x01536c9528e489a5, 0x4de11d3181f2500e
        .quad 0x5e4a87168f74a0fe, 0xbffe891b8c97b0db
        .quad 0x96a6d5e0a438a395, 0x6a6208644edfb415
        .quad 0xfb95468f419c417e, 0x03489e7af501f250
        .quad 0xa057c6e4b81aa36d, 0x23d3d5d10fed767b
        .quad 0xd5cccd3a641992f2, 0x94e8fc632486db94
        .quad 0x535f319dfde93307, 0x44bf2ef7a97b52cd
        .quad 0x0f0fddec90e91199, 0xf22ba9c2c581cae8
        .quad 0x517733747b751c5f, 0x2e3f4bf074e40c79
        .quad 0x9891374ba68b0a6c, 0x72521947c4d62b4e
        .quad 0xeaaf66dd47f142c0, 0x45e637957eba1ea0
        .quad 0x703627276dbbf389, 0xd66e3e1608ae8587
        .quad 0xf7ec30cf469d39dd, 0x43422c063cb8593e
        .quad 0xc2205f2b50c3e3ae, 0xc08e010deb65dfc2
        .quad 0x351b3de399914d8f, 0x3c6e3965fbf039d6
        .quad 0x68e18859defa419b, 0xf9908a14b1c58134
        .quad 0xf3b75121f5094864, 0x3aa636fefe2a4ce9
        .quad 0x9ed15126c877cea1, 0x8b3d1c0fa17f4d12
        .quad 0xdb33a78fb8e90e0e, 0xe999c147798a8b9c
        .quad 0x8c1fa0327d1ef397, 0xb4b70d4d9339d95d
        .quad 0xa3388cd39991df49, 0x1ee2e1fe5410afba
        .quad 0x842f2692ff1472cf, 0xa38e03e7bd766354
        .quad 0x251f3432b47f5c4b, 0xf2ada3c9b9f21489
        .quad 0xcd1f79764a614e35, 0x3884a5fca448c05c
        .quad 0x6972232b4cdb6452, 0x7a72886772afc08e
        .quad 0xa26d7450d7adfc0c, 0x3cac100372982fb9
        .quad 0x113ecd27a469aa69, 0x7131b80f3a887a60
        .quad 0x905b99b60e605735, 0x56f787baa18af3f5
        .quad 0xa3322ddf5924fb37, 0x074547192cd34372
        .quad 0x86f7f61fe85087c9, 0xe1fa74e22ddbe6ac
        .quad 0x1e1cef2ba83f460d, 0x20aaa70436b4203c
        .quad 0xaf064feff8c40b6b, 0xa6a9d9a2bb5072d7
        .quad 0x17c63a26ab25d335, 0x088aa519df483561
        .quad 0xce021a3d5d7370eb, 0x6fe2d2ac5c0ced54
        .quad 0x824372cd1ee61edf, 0xc046c439650b3e52
        .quad 0xdaef3811004dd2ad, 0x2b27b5fba26e9b75
        .quad 0x5d6996588b292062, 0xcab19144654e1277
        .quad 0x720cf37857f7c70a, 0xe82681df881d9390
        .quad 0x4a4b07a2112a6e69, 0x02c21ede2a847924
        .quad 0xf0845035292251e2, 0xa43e6cb6ad178a4e
        .quad 0xd542e26e15ef68dc, 0xca192d6ac341392e
        .quad 0x886d89f9b78bd284, 0x60389e6907e70860
        .quad 0x00b03edeb454b62c, 0x31f32966108f6b46
        .quad 0xe309ff4d0c183d9b, 0x1af6a4ffc7bd36f6
        .quad 0x4a4403931056922b, 0x80d32cad974e2f28
        .quad 0x47b5df6d3271f363, 0x4b8be0d472125c2f
        .quad 0xafc665e97d65d2db, 0x890f29465535db95
        .quad 0xc83edd11783250c7, 0x0f1ddf84544a5fda
        .quad 0xf61734cb8702ad09, 0xd45be0eeda877a34
        .quad 0x8a1810ada8981658, 0xc6ccee58fe1cb3bc
        .quad 0x968f4bbaaecae05c, 0xd905fdcb1cd7fae2
        .quad 0x4b5b855ed25d8806, 0xd87aa2b09dd127b7
        .quad 0x2ae0aee571015564, 0x7cba1218cfe9da3c
        .quad 0xf2b0fbc3ce2e1e43, 0x796783d1855b2668
        .quad 0x6bd7b52399f2f0b0, 0x1c7441d0b9b8e940
        .quad 0x360b4392b529dd44, 0xbfaf4f10243ef1aa
        .quad 0x46d729eafd2a5994, 0x6ce6d154e8b17c84
        .quad 0x636b7630b8dbbcfd, 0xf4eaee8b9e053f48
        .quad 0x025b7ada5d46ee8d, 0x16ff48bccb8300ef
        .quad 0xe3f491705b80d19c, 0x240e69b48a347385
        .quad 0x7173bc5bb32a9453, 0x2f1af92421b508cd
        .quad 0xeca088c7ab6dd3d1, 0x4367a40cee016799
        .quad 0x57edc835e1bc0b44, 0x4bd7d6323143991d
        .quad 0x2e022636ab91018e, 0x7d35da350b0d0d46
        .quad 0xaf4741f0a343f9cc, 0x54f539eaf391c778
        .quad 0xa57e7b082c6662cc, 0xf0482980f3a37d21
        .quad 0xc6b4b44f033e0928, 0xf61c9023fa90af8d
        .quad 0xecf078d0a5173b9a, 0x7271e1e7785873e2
        .quad 0xb3ac3cfdf8f2c6d1, 0xc8e8bed1ccc2184d
        .quad 0x3db7da674c8e6d2e, 0x093092fa397560b3
        .quad 0xb0555d55e9d087a7, 0x884e885db74841ee
        .quad 0xd208848f8521270b, 0x32ecc336b193a5c3
        .quad 0x2bf11680da31d4fd, 0x1164936bb8cccabf
        .quad 0xbc7adfaa846f1389, 0x7bb681a977aefd71
        .quad 0x9d506a2644416832, 0xd290d5e7333594fc
        .quad 0x24a126d62dbc4d0f, 0x3cf14a420cea37ed
        .quad 0x36df81cdc471f46a, 0x13bf37758550da1b
        .quad 0x086d791d795936f6, 0x9d5e9ee2c3e31e53
        .quad 0x6e2c74c099b36030, 0x0a676401cb612e0e
        .quad 0x395bc2386e269590, 0x31d8f526260bbdc8
        .quad 0x99f5bc8b69edb669, 0x05067220d32f0205
        .quad 0x1e26eabc0331e2e4, 0x358dec1133d97c8a
        .quad 0x7e1fa275f04e05f3, 0x3f661d7c946c8d21
        .quad 0x38ba97200ebd2e97, 0x2403f8efc587d9c8
        .quad 0xf39c9295a1a07668, 0x6984eca164690b13
        .quad 0x42eb290f8edf8408, 0xcc2ce7165e23fb5a
        .quad 0x7715c1b2c281a7ac, 0x0036e0968f81f50f
        .quad 0xdda61d43347d8e60, 0x44867db7d8db8b3b
        .quad 0x129858e74bc9f08e, 0x9b010abfed451c1b
        .quad 0xe27254ab49552871, 0x85d81e66145ea8ec
        .quad 0x17240d3396cc627e, 0x43dcffc7db3257c0
        .quad 0x55a340aa37b11620, 0xd477568311d16cc1
        .quad 0xfc6352c5875f3502, 0x957915d1152ff834
        .quad 0xde8699e0c3b96eb5, 0x068d1d78b20168f1
        .quad 0x8e4565a7bedf4a85, 0x1eb717d4e00b8b4a
        .quad 0x37185952bfd1088e, 0x3626223eef69d003
        .quad 0x41c2e137ada53c01, 0x233f6b36209542c6
        .quad 0x7e0930704b04dc3f, 0xea746632becba7aa
        .quad 0xa871c71b02ea7bb3, 0xd079510c376312d2
        .quad 0xaf0c5dde9ba91577, 0x10b4db6b7cee82bb
        .quad 0x058da3db29ebbb45, 0x6aa101b57fb32dd9
        .quad 0x577f2d9a2f18189e, 0xa9ec133058a3b5e1
        .quad 0x7814e72132d08ef9, 0x769e3a1066130c7c
        .quad 0x25bb086c760927eb, 0x00c762bf89514667
        .quad 0x92e6ba766c076f8e, 0xac37aed03838692b
        .quad 0xd93d5552f2bab567, 0x21971445acfa61b1
        .quad 0xa51003854b4a6b89, 0x970bf65b945fe528
        .quad 0x779d69950ae9e9c5, 0xe9924b4ff9d1093d
        .quad 0xaa74541cf1527857, 0xae1c5963e785c08a
        .quad 0x103531719c3d94e4, 0x324399edd138c6aa
        .quad 0x6b09901bc2b1d1d6, 0xca45565e31b44a3e
        .quad 0x0d4d33fdcc4e964e, 0x7f66f8360dd1db70
        .quad 0x6d8015ab05795b74, 0x43b643a5ffc50204
        .quad 0xddf4c482372823a6, 0x7f3750b3eed400bd
        .quad 0xb86a0562880c3bc8, 0x2dedd453bd07847d
        .quad 0xeae34c40f635977f, 0x971a896c3188b586
        .quad 0x1ad43a94f924903a, 0x62c90dce1d5de725
        .quad 0x56899f5608b78661, 0xd7c80b47994a676f
        .quad 0x80ceb5347c5262a1, 0xc334d070fb062536
        .quad 0x47ebadc185b1bcfc, 0x87cd9546a0218701
        .quad 0xa0eb1e5eb9c459b4, 0xd85700000ca2c1f6
        .quad 0xe3784e304ccc866d, 0xdbcc1459621dd906
        .quad 0x6314ed940c470c19, 0xa86e77bb3978a88a
        .quad 0xb97eb533d832c9f6, 0xf2696a7e99ac0785
        .quad 0xeeda0dc0c439e6a2, 0xf3cc1027458eaa41
        .quad 0xc93c46e1740b9bc3, 0x4bfe25818f7a671c
        .quad 0x6ff94f3133f941ac, 0x817774a6f1f045df
        .quad 0x4dba04b82b0babfb, 0xe44370d59ce014e6
        .quad 0xded7141a5c04b6a4, 0x5b51908daffc7be7
        .quad 0x05d1804837d22445, 0x10f71395977d7fae
        .quad 0x4be3216d695e0198, 0x82ec8e0441600dd3
        .quad 0x9bf71aefab44d832, 0x6b06316a0b14cabd
        .quad 0x1be3df5845220f6f, 0x4b03ee2c2493accc
        .quad 0x710e5c13ab5f8244, 0xa768021ae33f8d63
        .quad 0x7dc6254791eacaa5, 0x1fd8c90bbee4e9bb
        .quad 0x82a50f03fdf1f4ae, 0xe9cf8b895ef82620
        .quad 0x6212a00f44ba20ec, 0x98b3fed3334b00fe
        .quad 0x676db815373ca65e, 0x42a2db2645f2d9d6
        .quad 0x5eb34342d1989c85, 0xc2dce9ec6f37cd88
        .quad 0x9c05bd0628a104a5, 0x6b86aba3c1f3b828
        .quad 0xfb51f1dbc0998c7f, 0x6694b1e0f95e7db8
        .quad 0x690894478561134d, 0xdd0be6bc60546e28
        .quad 0x4aca31465ff07773, 0x57e9dd55f7f8c5be
        .quad 0xb191c4fdb6e0fffe, 0xfff9ad2b7335871d
        .quad 0x1cb60b9d1b7a7e0f, 0xcb478366afec2da3
        .quad 0x81bb3401abcd57bb, 0x2c5b764b18665c6d
        .quad 0x504de48d1d1055af, 0x5c6c2c277d3d777e
        .quad 0x398bf649ed95fbd7, 0x0018b01ad8fd2a0f
        .quad 0xc4747de5f8fa3fca, 0xf48039dc69296af6
        .quad 0xd286b4a5a71ecaa2, 0x4aed10c2b03e455f
        .quad 0xad8bd58d50ddfb1c, 0x46028337b25054f1
        .quad 0xa9e1837a807abf82, 0xebd2a2f5eb174ec6
        .quad 0x6f5ebadbe5eb9021, 0xfe15f2568b67c67a
        .quad 0x68356fc2071662b0, 0x89535d14dda480f8
        .quad 0x40f1fc581ce4b511, 0x4c437a3e827c8ec9
        .quad 0xcc84667609710ded, 0xcc55555ca04ea553
        .quad 0x17dba2d5879e26a5, 0xf148299c5815e748
        .quad 0x8bbf18e2d45e400d, 0x9d0b400ced997143
        .quad 0xf603ce14a9394ac5, 0xe6d0fd51fa844005
        .quad 0x26953b53045c11cd, 0xe9da4acb8f0c6682
        .quad 0x030fc9f00c346e3d, 0x9b46d5f4a098fdf4
        .quad 0x6c563e72c0ed31ca, 0xa97953a92ba1be5f
        .quad 0x92539374eed336ac, 0xc8449c791e395614
        .quad 0xe6eacb9fb2b6152e, 0xed0dadb1e41763fd
        .quad 0xdcf8e7671849026a, 0x271fb46610dc1b7c
        .quad 0x09d03e2ff7b93537, 0x663bf770c8386d5e
        .quad 0xca15bf47f41ef9bd, 0xbf446eb7f41e2549
        .quad 0xffab10988e8cea31, 0x1e1ef50b5a9dcfb6
        .quad 0x061b606683fb4a45, 0x9365687a759f899f
        .quad 0xf585b44c5c8bb5ba, 0x047da265604f1bb9
        .quad 0x642adfd1468d0f6c, 0x47a1c0c918915654
        .quad 0x2c38ef62a169c38a, 0x68aeba42af496ed8
        .quad 0x03c52c2478e20636, 0x3b54d0f3308526b4
        .quad 0x57249da9881f479c, 0x9c2b1b8e1f8f8b1e
        .quad 0x6e655a1670658a76, 0xc5f6fbfb8e397033
        .quad 0x74d99f6075e319d0, 0xc72e0565d8f1dcf1
        .quad 0xd78b030fbd3bc2c1, 0x3061aae005fd1c50
        .quad 0xabf85da0e2d06804, 0x5f7871369481c651
        .quad 0x1f3d845684b45144, 0x9c26b2ffe1daa0f8
        .quad 0xe63323da03c639bf, 0x552214ea94ff49cd
        .quad 0xbad92838b844081a, 0x52fcf61435d7219c
        .quad 0xf3de007de61d9a55, 0x4984394fd84b5f5b
        .quad 0xde5d066ee62ea8c1, 0x04aadde8c13aaee9
        .quad 0xa776e4da6eada4e3, 0xbd8ecadf32c15bbb
        .quad 0x23b1886da0c4cb39, 0xf55145006f9edf8a
        .quad 0xbb187110a5f3476f, 0x7ae2ea73f4c8750d
        .quad 0xc54f59f67a47f5a7, 0x17dbd451fc3e55f3
        .quad 0xaa32430d0b36cd92, 0x2213b5ddc7dbf248
        .quad 0x5d15d2b528c345b0, 0xbfbad204c2fc99a7
        .quad 0x2ac108f1c571de5b, 0xc694384e82939bca
        .quad 0x3c59722bbbcbf862, 0x8e094dfc47167433
        .quad 0x4cccc59c4ea87a97, 0x6f2a89498ead31db
        .quad 0x292ec56614ab318a, 0x0039c6c7e406283c
        .quad 0x45f03554f946bde4, 0xb54a211e103f0b76
        .quad 0xc8a28bfccee000eb, 0x55a56b4c1a197d4e
        .quad 0x64ea88251ebb6e63, 0xcc4c99d166ae2835
        .quad 0x8fba2977e0be06f8, 0xf0fc519202023377
        .quad 0x283ff14cea8d2588, 0x61e3b81f7849993f
        .quad 0xf801dfbe24e7fc44, 0x7768a4861cd86a0f
        .quad 0x5f9cb47bc490966f, 0x0f5e907e6141dd8d
        .quad 0x33dff196f6b7963a, 0x4999507b613677a3
        .quad 0xfa04d78366a855d3, 0x17f484e201b468e6
        .quad 0xe484b7dc275cdf94, 0x6170cbd0b93fc210
        .quad 0xa7868332b9c26fcd, 0x5da6bb17c12807fb
        .quad 0x4d6dbed71bb4bd6b, 0xf38835d6a5fd023d
        .quad 0x3196f496ebea9e9a, 0xeb491d7c6076e3e8
        .quad 0xb8bfdcda3ad01b7b, 0x3b55bc2aa1d638d0
        .quad 0x2e6e8f68056c8c9e, 0xb0e32f230afb1ace
        .quad 0x28bcbf4718599915, 0xad27926c0889a4eb
        .quad 0x91934b0beea39361, 0xbef633bf80aa083f
        .quad 0x76e1657c86ff154c, 0xe2aefc34da65ae83
        .quad 0xa0880bdf44c2071d, 0x34d98ebae42cc35b
        .quad 0xc94428e32fea0de9, 0xfa2d57f5a42922ee
        .quad 0x73cf86987442f62c, 0x9ad5992292b6ef80
        .quad 0x6be6587f60fdc48e, 0xa06c28ecb4591c1c
        .quad 0xe3bf95dc4d4baefd, 0x8c07f5bbb445362b
        .quad 0x8e34ea92d670a96c, 0x47852ed95883acd3
        .quad 0x8fdcb40719280e21, 0x17def1e3dbd15d82
        .quad 0x38288def804a3047, 0x9fba6c0bc5cb959e
        .quad 0x7b14d5d4676ad997, 0x5df827bb1aeb4875
        .quad 0x3375d34ef782e7b4, 0x93fd9ef7d6cc24c5
        .quad 0x67c744d930afc232, 0x18edcc497772c080
        .quad 0x0b02288a5d72f205, 0x7ab2590b1f2d733c
        .quad 0xe23741804b5085d6, 0xb68358a2c6ba52f8
        .quad 0x743d69f6125d8042, 0x4c8967aa681ce088
        .quad 0xbfc4ff01d2f9885c, 0xcee573c0184ad786
        .quad 0x725c84e1f0ae2ca7, 0x8f4cdf5f5c18bf0d
        .quad 0x02c244f1e9c25d59, 0x79f9456ab2b9a9f6
        .quad 0xf32895465e5efa74, 0x4edce10ae3a21362
        .quad 0xe72f847d9c9eea42, 0xc096bb5bd6bbe933
        .quad 0x021f72acf17ac3b0, 0x9f39690c038b9088
        .quad 0x67e3ad90735dc16a, 0xd9afe9f231623cc2
        .quad 0x402a4cf32c6b2a39, 0xc72c5727d397f063
        .quad 0xba1ad667b75b52b5, 0xfd52b48db0b7db10
        .quad 0x1439a1944d8c5080, 0x00dd97785bb217fe
        .quad 0x5b76bdaa16fa016c, 0xe4f31bc118448c01
        .quad 0xc25b7d64657d9d7f, 0xe50293ae324141dd
        .quad 0xae89b51e7ac97811, 0x17426aa7c95ddec3
        .quad 0x33ad2108e67ad389, 0x6e0f2e08f88ada30
        .quad 0x94a55bf63f147d9a, 0xcb6226337f32fb68
        .quad 0x53a89e52cafa364d, 0x5126380006618b61
        .quad 0x9f2d66a08cfc6632, 0x9eecaf09dee9485c
        .quad 0x869e5df8fc9dfb8d, 0x4ab7e02391507f06
        .quad 0x7cdfcc4ad5c49ca1, 0xca978c122be76a58
        .quad 0x4353c805d458f77f, 0x9f0de1ebd9a92286
        .quad 0x9abd34dacb2ef741, 0xff6e05c2a4ffd67f
        .quad 0xf88e1d54b4f158d6, 0x0cbe770902465f8b
        .quad 0x63b9dc07fc6b6a73, 0x1326ab22a8706f48
        .quad 0xe03950a7284fe447, 0xb934d98ab274db12
        .quad 0x1fbb2eb2febc60de, 0xc5b1f7d254ecd08e
        .quad 0xe30ec4bbdd2b96b8, 0x1b1d34cc0d9cbff5
        .quad 0x6bd58b414bfab8df, 0xc1480943071e284b
        .quad 0xbf7237e1b8e5c18d, 0xdb6ce6bff75e36ce
        .quad 0x27cce772206df507, 0xbc9e20fb9201037d
        .quad 0xfcd59caa881c19b5, 0xe51c163643790b3c
        .quad 0xf29b3454b7bd6105, 0xa3a72ce02168fd5f
        .quad 0xc5ce3a8db9c4e0f0, 0xe5478d76cfe51875
        .quad 0x277e8318ffda854c, 0xbe9f9a0ba33e8ca7
        .quad 0xcc2f9cf4b6971e7a, 0xfe76e66615485ae4
        .quad 0xbc1b4ad2ec85a802, 0x74dc21b2866a6427
        .quad 0x9a57b139200a7e5c, 0xfc7b6c8b2c0d8a8e
        .quad 0xe47b1a7efe25fb55, 0x45e195cc0431f587
        .quad 0x69cf51424f1364d7, 0x9603e033aa7629e9
        .quad 0x846610f9fd1ba824, 0x6f22779314ae9bcc
        .quad 0x2264c9d48d3f5b82, 0x47d83165f8350015
        .quad 0x48d9117020517d81, 0x8fa506350b31e0a6
        .quad 0xb203bbfc45e8cbdc, 0xf05266809757ba0b
        .quad 0x3b10ae5b895ddb4e, 0x24dc3e67174a4242
        .quad 0x3ae2beece758658b, 0x1d01e523973a8a0c
        .quad 0x7db2370217251027, 0x140bad8ea5e88502
        .quad 0x35d0209d66749e3f, 0xcbc5264347e4f93b
        .quad 0x8eb739d936e7392d, 0xc0b71c134e0dad0e
        .quad 0xe46580bd3312256e, 0xb5bb6e70f3641011
        .quad 0x440b9aea65b6cb91, 0xdee6d1cfbf3ffe6d
        .quad 0x197d4421306418b6, 0x8e4c0c27635c2873
        .quad 0x15bcbbc57ca51990, 0x3544b1bb97621842
        .quad 0x6955cfc7de325e2e, 0xe15b04e38b9bdf8b
        .quad 0xa5208e5631dd7279, 0x3860a47b78b65d09
        .quad 0x7e716a063ba3f083, 0x8ae73d80f19a8e12
        .quad 0xa340c71b99fe2b08, 0x645469a098aefea5
        .quad 0x0d96049f13bce9a4, 0xabc57fdd249b87a7
        .quad 0x2501fae4c71ea4c1, 0x679eda89c4fc4a5f
        .quad 0xa8f05b726ba81ec9, 0x396ab37053ef1daa
        .quad 0xd88c46aa40317247, 0x7f3f6839b2251a1c
        .quad 0x86b8fd18599cf719, 0x8701795248e815ce
        .quad 0x97240b1cbe9f238e, 0xebfd7c0006010e75
        .quad 0x7a0cd77de3bf9633, 0xaa56c9494c868899
        .quad 0x268fcca1719b2028, 0x0e0b3df9ea2641b4
        .quad 0x06aeacc467efce0a, 0xd1804d172fcfaac7
        .quad 0x5ed11e4718c130f1, 0x0add656d958ce508
        .quad 0xc395f5fbe6f6adf0, 0x82ebc9f82ebc7599
        .quad 0xe61d13c69c5cb571, 0xc5fe7324d9c8d2fa
        .quad 0x48ef1e2c960bbae8, 0x82914c8d24c19167
        .quad 0x72713f0307638ffa, 0x1384963573aff832
        .quad 0x686a3422e32a50e6, 0x0669c7bbc39f7907
        .quad 0xd9a7d1da1e60ae7b, 0xd9718b8313ebcb31
        .quad 0x6c5c26b426bd4f6b, 0xd081485ef45a73c1

// Table 2

        .quad 0x1a30d8f80cd9d714, 0x02807de8c446b3f0
        .quad 0x9680b31bfff413ba, 0x6e4ec9bd76c3b3f0
        .quad 0x401dba5fb01b5c7e, 0x69a840fc557946d1
        .quad 0xbdfbf00fd625638c, 0x9bc69f2e80f0379c
        .quad 0x434d668cbef10dcd, 0xfa8fd1e3a7b977de
        .quad 0xb4ca3f5a418a6715, 0x91c6699bd650bb75
        .quad 0x2480e001b24cd24b, 0x4796e5e7b3a2154a
        .quad 0xc5e746a25a61fa11, 0x25ce706692063793
        .quad 0x7609af4c4d49112d, 0x25be5ca75a19efe7
        .quad 0x4cf7e3041abceb44, 0xbd79228d8d79fa6a
        .quad 0x4fd272dd52bfa651, 0xd75acb35b36fba1a
        .quad 0xc38e2e25c7c0184a, 0x76687e1d32c934d7
        .quad 0x0e885d2af358096e, 0x27c38623051ab857
        .quad 0x1f657948673ea0d4, 0x887afdb2adab368f
        .quad 0x3a7a910b2e95399c, 0x11f990a3c9685744
        .quad 0xc3bc6d113e10516e, 0xc6b091be6b3c8fb4
        .quad 0x3197644955822634, 0x6971dbfce6c773a8
        .quad 0x1bbebe0fa3ac4b36, 0xf5a424a575e38463
        .quad 0xdb6f84d8cd6c330b, 0x357e7e6681a862d8
        .quad 0x48b1289ecf9dc04b, 0x369c36a9700a9d9e
        .quad 0x19bce7c7cce018e1, 0x5706084d731ca0c0
        .quad 0xaff594979e5d97c9, 0xeb265c0c2da8813b
        .quad 0xc45b5eefb75e4324, 0xd427f19424eeee3a
        .quad 0xbee0c9905cf25128, 0x0c37dbc454197713
        .quad 0x412f973c0c1d8b11, 0x7dd8c922f4753e64
        .quad 0x2e3389f0e1453e0f, 0x5c9d39bcbb9b89b4
        .quad 0xc9e1e65b78464c12, 0xf75002aefa5a0f53
        .quad 0x0ff17f6f986020a3, 0x84bd2d5730bafc42
        .quad 0x123ed016924ea9d6, 0xc21415f52ccccb37
        .quad 0xd675b11c41ca9073, 0x1afef0883c870410
        .quad 0xc9bef91926624bc6, 0xbc8abf8235099aa3
        .quad 0xb2fa29b53d03b29e, 0xe2d12d22f7b51aff
        .quad 0x6abd9e84e1902657, 0x3ea5a79404a57316
        .quad 0xcd5a312278d9bb50, 0x432339366f76823d
        .quad 0xb544dbc9551024e9, 0x861e07fd92700872
        .quad 0x03ad2e2f8734a5ae, 0x7e3e9acfefabf483
        .quad 0x0167173d97087ea7, 0xf0994229771dc511
        .quad 0x39b5a90bd022065b, 0xafa5192ee37e7d67
        .quad 0x11ac3a98f273f45a, 0x4307370121fbeba0
        .quad 0xffdee6636f01aa7e, 0xc16ab4db35e974de
        .quad 0x0e2455a661222501, 0x7bbe86f682e0bf5b
        .quad 0xe2436b0ac82b624a, 0xeabf1bc7e33d6813
        .quad 0x3c9a23561a605a25, 0xb075ceed37dcf1e1
        .quad 0x90dfdab4ae02db80, 0x4dc3960e90a645ce
        .quad 0xd0d4c6a97597bfb7, 0xf80e4232f531d57b
        .quad 0x15a325d55f543ff6, 0x62450300c38a5445
        .quad 0x729443e58a3dc11c, 0x2da152d9c183f438
        .quad 0x522932fa1237e6f9, 0x482163a2d1c080aa
        .quad 0xdadce7c98418f064, 0x68a3c54635d9c5c6
        .quad 0x10d9549bb96bca5f, 0xcf83bc70645c2ed7
        .quad 0x69867509a1ebb092, 0x6f1751283ce7467c
        .quad 0x1d9735158d971b1d, 0x7d87739d6b6de038
        .quad 0x49372bd70e693ba0, 0xd16ae6c609d7f746
        .quad 0xb9c62c520bf0c000, 0xe42c1a2a2ec1750e
        .quad 0x9b49b5f901323f3b, 0xea14e27d55aaa864
        .quad 0x680b7d6bc4d4f687, 0x9638dd28e3489bf2
        .quad 0x89d579d5e854f48e, 0xa9c7af9556cd7e39
        .quad 0xdf1e4564609bd15c, 0xe460fbd74ca39f6a
        .quad 0x17092e15fe2bdab7, 0x94d3bed7b4e6f93c
        .quad 0x51dda6ec09e10ecb, 0xd4ae7f22a3c022a8
        .quad 0x023aaec5f65f40a9, 0x33a4bb2dfd9b49f6
        .quad 0x5f2a6bade1e35bb4, 0xeebd23784e28c3cf
        .quad 0x45fd2d5f59897a81, 0x6f18c71fd3de833e
        .quad 0x22a02618d5ae716e, 0xedc37489b854b701
        .quad 0x1751956ac2f99985, 0xee38a982833191a5
        .quad 0x1357397984d7550f, 0x6cf2b0f2c27376f9
        .quad 0x749159efd64adbad, 0xdb831d86c8e8f794
        .quad 0x5e84da6159072c30, 0x7ddcf749cb58e546
        .quad 0x28d9e27a36a1ebb4, 0xef8b524d252211c2
        .quad 0xd72697aa1553b380, 0x0d447363a3817571
        .quad 0x5446db9fc53e6458, 0x673905c0b157d24d
        .quad 0xea3f1862ec07d0c8, 0x379b69dc685c9dcd
        .quad 0xb0df981c148b317d, 0x0ecd8dc1f0aa0ffa
        .quad 0x07a984495b26e25b, 0xeff21f3fff6fa8ab
        .quad 0x8f14e85d5d1efdcd, 0xbfd9b78c5f34bf9f
        .quad 0x4f9702fc4220b642, 0xf8420bfd2c6d4696
        .quad 0x6c77a3c4392922bb, 0x38db7eb752901e58
        .quad 0x887921ea735467ec, 0x2e0e3a7cb9940d6e
        .quad 0xa3177c2529486fbc, 0x4260a605005357ac
        .quad 0xb18c5840bb810e0e, 0x29b3a2317d084406
        .quad 0xfc73734b531652e7, 0xe39502c7d10f4c68
        .quad 0xd72b0706779f16a0, 0x927a269e7e9ee681
        .quad 0xd2ef35a30272abb9, 0x62a7a1933dcd5348
        .quad 0x74030aaaaee09be3, 0xf98316c253f8276b
        .quad 0xfe4e70fb06ae4cd8, 0xa3111408c54b9474
        .quad 0xb2928899932e2fa0, 0x84b712b977316d23
        .quad 0x9eb5e142f25fb8f7, 0xc2738fc8701eb83e
        .quad 0x5511356e1685466a, 0x0b8bbadd66218973
        .quad 0xebe1039b472a2bc2, 0x26e4844c5428daa3
        .quad 0x22a278bd62e0d307, 0x5752a0eff2ea4c7e
        .quad 0x41bba8304ac20f1a, 0xfa98fa2393814a99
        .quad 0xee52c3d959592067, 0xaa4f1a05fcbc34be
        .quad 0x108b5d558d4e1464, 0x97e2b21f52096f69
        .quad 0x20981a070bf6a32d, 0x1b617607df3600ac
        .quad 0x9e0bfc6f31312f67, 0x2a6ea03252e2d483
        .quad 0x12025fd4e99e538a, 0x137e5920dd113e52
        .quad 0xffd5b7a1b30cef9c, 0x56ed792dc0c4ad32
        .quad 0x49a8f49f97bd4346, 0x048a6ad3f2e28acf
        .quad 0x758d25ac71a8de83, 0xe782410dbf587d17
        .quad 0x2547e86333f546cd, 0x4102ff2b7e21e856
        .quad 0x284b8057a15fee97, 0x66a64886ad89b08e
        .quad 0x681b1a97d5073a3f, 0x8b1d08d420bca862
        .quad 0x5861605cb1ef142c, 0x3c5607b3708e2a0e
        .quad 0x3f542e1a515f5e14, 0x8fc95eecaa49ab0b
        .quad 0x2b59ebbc0f1a9534, 0xb69df7bb34987329
        .quad 0xa91a8220988d8241, 0x323c86e32d4acf65
        .quad 0x560447061f7ac54b, 0xf1dfe68ea92cdf5f
        .quad 0x54ed913183278f46, 0xf17248c52c1f20c5
        .quad 0x08243c7a32d2d809, 0x0f81d9490db4e62a
        .quad 0x4abd13ec61ba1461, 0x0d6a376d0d0478d3
        .quad 0xb6ba4ad8d66e2402, 0x84f69496f4d015c5
        .quad 0xe66e7180e9f125e5, 0x5b3dd60dfa6b0ad0
        .quad 0xd01538da59899206, 0x5fcc89a90858daf5
        .quad 0xbfd5303e72553a1c, 0xaf7ccbe73d085a06
        .quad 0xa05784f36d3f1496, 0x283a1244e22951e6
        .quad 0xcdc0e3b736c599f3, 0x6a1033a5555c1141
        .quad 0x923ad65b27099cf5, 0xb3c34d98fa1ad431
        .quad 0xe1b689adf2dfefc8, 0x8d0ffbae26ca1919
        .quad 0xb6ae88fbd4f4b4a7, 0x046b21524da88eb7
        .quad 0xc4ea0173d62b2d41, 0x90a1d232450327af
        .quad 0xea23004b2459e9a2, 0x1075e6bbecaf23ec
        .quad 0xff02db6e0f795ba8, 0xe879aece1f61a71c
        .quad 0xbabb64442ce02fbf, 0x8cf11cf4d7fafb76
        .quad 0xe47e7b9ba30d18a4, 0xdb9a42ed7e7afa5f
        .quad 0x1445cb254200a789, 0x1005f63abc6a4c01
        .quad 0xdf4dc0efd90653ae, 0xdc02473c6022835e
        .quad 0xe63617255b28792a, 0xc8172ccf2bcf126e
        .quad 0x086fc2a7a3d2a756, 0x3d80fdd9131cc094
        .quad 0x5cf328317f114984, 0xc637022e1e8385eb
        .quad 0x4758007de80f01cb, 0x52cba1f21bec94e3
        .quad 0xe58dc32a5803305b, 0x150a1ae381c32ca5
        .quad 0xe01f3f6bce1051f4, 0x949f00adfa687dd4
        .quad 0xc7c9521254d3b781, 0xfb97506fd96ca21c
        .quad 0x12b97ce124c28049, 0x1be2d4165766c20b
        .quad 0x6a86c7c17afdf1ca, 0x916c8b7a26c0d1bc
        .quad 0x3000f1d4c4bc0462, 0xef99bbfb6626a3bd
        .quad 0x666f64522a3c4d1d, 0x42a9dea65d1017bd
        .quad 0xf6d05dfc504ab92e, 0x1c2a8b3c9fa6644d
        .quad 0x0a3d40bbc1f99921, 0x1c2bfcddfca7172b
        .quad 0x8a4134eb0d447d84, 0xe0fd1cd09a223fd1
        .quad 0x7c723e4113a1a3ba, 0x9f0022df31d25c76
        .quad 0x14c557c28929d5b8, 0x4c8be3d4f235ec48
        .quad 0x8a1d4bbb23d849c7, 0xcf44fdcfbbdbb391
        .quad 0xc76b0dc3b79647a4, 0x97071639329eb2ff
        .quad 0x8b4fc458cec54b0b, 0xf0051123759e69d6
        .quad 0x12c171aa33485704, 0x1eae3dd3235b6ce5
        .quad 0x2112d228da34bee5, 0xaaafa37137d39ca4
        .quad 0xa11ecb65db511d20, 0xdcdfce49ddc0df39
        .quad 0x25e98634366aba1e, 0xd854a00ad0656cca
        .quad 0xab12efcd47ee3bbd, 0x074b0186b48a8a8b
        .quad 0xefc706c1630ed14f, 0x3fdba96ccef02019
        .quad 0xe3e2c4224d7a1bdb, 0x7972b98fc8d9cc58
        .quad 0xcb078f72eab9e19f, 0x707b5277670aad19
        .quad 0xc2cce80e3293a6e3, 0x79b559356b75936c
        .quad 0x777d8e22f19eec17, 0x51fa3cad067f9f49
        .quad 0x4a29ad7904f2f8f4, 0x95dcb5e053858b02
        .quad 0x1b213bfed7f950bf, 0xed0a13192956d1d7
        .quad 0x22608dfebc51cb02, 0x04d9f877fbe3a2c9
        .quad 0xd535c10d6aad3580, 0x40935dad9c17d04a
        .quad 0x52bfdcc016d15e66, 0xd0490ff9817ec4be
        .quad 0xd7ef5a8e2804b4c9, 0x14c4ac4b9e99467a
        .quad 0x57f6915643b62779, 0x9911ab30caa94221
        .quad 0xcfc08c7c0b029444, 0xe062b2a85fa85762
        .quad 0x95960027a6c3f453, 0x87680e7fc42f16e6
        .quad 0xdd0ba5fecace90d2, 0x150100c9f0f21668
        .quad 0x66dc89f95e6d9de3, 0x8b1145bef1273d8d
        .quad 0x4bc54801371f2a2f, 0x93da808589cb030b
        .quad 0x74889bb2f5fd8ce0, 0x663876796188ce15
        .quad 0x9bb404f0163820cc, 0x96a8834415c9dd80
        .quad 0x38afea92d4364211, 0x868a3e1cbe026fa4
        .quad 0x9c3f3fe4b07dd8ab, 0x2b0e04517c171a2d
        .quad 0xd4ee249aa069a564, 0x92e1ea29a5fc20ec
        .quad 0x013f813b3e3324b4, 0xd0e1254e7a96265e
        .quad 0x995dc04f3bda3e02, 0x79ec20a7e7ea0971
        .quad 0x240550dd852370ed, 0x78a0c1c2df6c856a
        .quad 0x23f4b04210cdc585, 0xec3bfedbe1dbd33b
        .quad 0xccc132b2aef2bda0, 0xe4b458acf314b903
        .quad 0x934e2349617fc7b6, 0xc86fed30157fec95
        .quad 0xcea5dd46a8838d9b, 0xe5b19792bba8d270
        .quad 0xcfd79852efb848aa, 0x604c565a89ec8be7
        .quad 0x9b6bae455dfa8a6e, 0x6e4bd6866706d76a
        .quad 0xb71129eef78ea437, 0xb32f641d03991b08
        .quad 0x6f34e59db993cd5d, 0x1bb92d72d129f327
        .quad 0x1efb20be1c97654a, 0x168a80cb9c0a46e4
        .quad 0x534cb6cefcab0db4, 0x4284529dcca616ba
        .quad 0x62d12dcd11f82d49, 0x785528b66dde4074
        .quad 0xbff042f2a630eac3, 0x5c4f790e18fbed24
        .quad 0xb43c31f67d073f1c, 0x3d271a11597c6955
        .quad 0x81bdc9893061c813, 0x29daa05ed74100ea
        .quad 0x4f67560e320688df, 0xd1b156421a6d34f3
        .quad 0x9d3072cbccf85f95, 0xbf2d45329f563612
        .quad 0x283ba2e1f1d77b60, 0x985684b39c0e1444
        .quad 0xfd95f989a4b349dc, 0x17cd3ea8a7e7d733
        .quad 0x2d976bef4ee8f980, 0x334b74b119060664
        .quad 0x5339e45bf25a5967, 0x60d08ca215b15d18
        .quad 0xc0b000e8e49d2fc8, 0xadde3c96899d8702
        .quad 0xf7ef20ca59669c48, 0xb69992a3f002a7a5
        .quad 0x15b392e98c83366a, 0xc93fc715765c767a
        .quad 0xb40a4914cef040e8, 0xcab291bb303c31bf
        .quad 0x3865be56fd3022d8, 0x3d4ed1a845415c3b
        .quad 0xe9a4ad274d70abff, 0x0547f9b2dd237e35
        .quad 0xfee93610d4519788, 0xb86ae3d913867988
        .quad 0x9021c23270fb8074, 0xdbff5134cb3a138f
        .quad 0x8bce7242fabe11c3, 0x178d6344c73553cf
        .quad 0x8a82afe99e279c68, 0x3008245bcc4f5dbc
        .quad 0xb1e5b0b07d48e079, 0x42be818742ba31ce
        .quad 0xb4c2fab2fec474da, 0x77434310383de5a5
        .quad 0x617e3ff8c70e2320, 0xb2fdaeacf77d015b
        .quad 0x5b3838a2b8f41c6a, 0xc2032ec186f2d08a
        .quad 0x24bb00146f5038aa, 0xf8ad27e5d4dcb1c8
        .quad 0x143b338de536d7e1, 0xce800447b9312759
        .quad 0x7660218bec30ec61, 0x95d91ac12ff0bf98
        .quad 0x254cbcdfcd0a7744, 0x9441a570eb773434
        .quad 0x64aa754ecbeba6bf, 0xb7625da4c55dc147
        .quad 0x2d7be0721555515a, 0xde846e1b746a90a1
        .quad 0xe0a3f832f28c1e16, 0xa8e2d161f8c69684
        .quad 0xafc5c6eef2ad31ac, 0x033225886d229a48
        .quad 0x17bef45ca3795160, 0xc6bbcf249e007ca5
        .quad 0xebf4105d3624237f, 0xa0aa58dfa9e4ea5b
        .quad 0x89057033e434f1fc, 0xdaa810a427509b83
        .quad 0xef54b7e41a2b985f, 0xff591407c6c0cdb3
        .quad 0xe65a1eb514784983, 0x4c4b204a69a94d63
        .quad 0xc8655b0a1c540c9d, 0xd4b33568942e1423
        .quad 0xcaecb0ada40c9c72, 0x11a10d4655d11998
        .quad 0xbbbba6235749d1ae, 0x9ea45a19c180d82d
        .quad 0x30a9d2a36ed29475, 0x7bb501f920731821
        .quad 0xdb9aa8c431afe151, 0x3df710f26c332560
        .quad 0xe7cf069c03a0d365, 0xfc69f35e745c21de
        .quad 0x73285a15098d3f8e, 0xb4a422c5d0621549
        .quad 0x2b46564f163f419d, 0xddec87f88002a772
        .quad 0x52317589ba5917c9, 0x7a0fce6899bde56b
        .quad 0x5f15fd2153e11b0e, 0xcc93a633437e4c97
        .quad 0x183f9b81d1807136, 0x93a8a93c61665690
        .quad 0x404c1e7f220b5bc7, 0x64b83025c170064a
        .quad 0xa67491dbcff2fa35, 0x9b38cda5639a02db
        .quad 0xca0fc171a7e789f7, 0xf718b95667434c5c
        .quad 0x98f2ef37e2d33f79, 0x38628ec84f69bac1
        .quad 0x0818286cc96e4437, 0x9ae43c9f2bf97577
        .quad 0xda665d8ebc23e0c9, 0x50080ac0d2966885
        .quad 0xdf8cbf4c1cb9de75, 0x735bb28a1a987abc
        .quad 0x8e65133844753457, 0x2ecbcef450c5366b
        .quad 0x20c1206b8bbd5bab, 0x897e3109302c6d3d
        .quad 0xd46953cc1fa72013, 0xac5f112ff5fa5f1c
        .quad 0x2ec0bdcf68f25a2d, 0xfa1ff1a2b184eaea
        .quad 0xd0692ac11f9e34c2, 0x27b995cec523b807
        .quad 0x5410ffe5134df542, 0xc10ed3530849fe65
        .quad 0xcbd0a65f73312a04, 0xcdd60b631afa68c2
        .quad 0x9ceb18254f99d091, 0x78639e255f871a95
        .quad 0xbcc4e9106318e61f, 0x70e608a1879cf091
        .quad 0xa25a3c28249ec474, 0x2e5dbf55e3d9a511
        .quad 0x76d08bf922ebff3a, 0x84abcd45e47ba220
        .quad 0x249d12c3db351a1e, 0x507196494c7b8c50
        .quad 0x9d6b087f8e4b9341, 0x07f8b85fd436ffb0
        .quad 0x2b571ab3fed3a442, 0xe4b907d9458621ae
        .quad 0xb26d4e27e65c0ff3, 0xf8679088410fd86d
        .quad 0x8aaff604c33f03d3, 0x0382f03da5c472c7
        .quad 0x9429787bb436e3b3, 0x2743001f53e1ebdb
        .quad 0xa02d3842f267e5d9, 0x213d3bcbbe2e3a40
        .quad 0x91af12eb64c27230, 0xc3178a09f27eb6f0
        .quad 0x2907b1ae88852769, 0x4875113b03da5b0a
        .quad 0x5985bbd5501f71c4, 0x53546997e748a09d
        .quad 0x5b02ed01cdb5c875, 0x8299be0444833389
        .quad 0xc356c903252924b8, 0x74603fc5727b8858
        .quad 0xb12acc49da8d3b31, 0x64bbb9ee939b342c
        .quad 0x99ff09b4fd9dd119, 0x19de9a5653eb6c00
        .quad 0x66f659c097869079, 0x4901d4792d963468
        .quad 0x748ae530e032bceb, 0xfbed735c8b01b2d4
        .quad 0x78b088bd6945ca1c, 0xbcf2594222e0187b
        .quad 0x83b481e2562f743f, 0xb5201919c1e65d30
        .quad 0x372c219b32cd3cfb, 0x916cb37c68a81be9
        .quad 0xd2d1cfb50e2519e9, 0x61861d631a86a9a0
        .quad 0x11656acd1466261a, 0x80d90769f923555f
        .quad 0xc837d432bec3df9d, 0xbe9bc03687ae38ab
        .quad 0xf517af8faa6e3928, 0x68fb9d9a6198c515
        .quad 0x09481c17f9975b1d, 0x8cda021d0b95a21c
        .quad 0xd92e692e97dd7d3a, 0x3d730982760ab67e
        .quad 0x1dbce95ea16d8639, 0x92ac9e952482be75
        .quad 0xb235f0a2e82d6ace, 0x742198342149cbc2
        .quad 0x656d330f9bcfeb79, 0xcb10fc57c2303ea2
        .quad 0x1e457d8766e8226e, 0xba9e2697d9081bcd
        .quad 0x12077f4bd606e23c, 0x5666a0d8735265bb
        .quad 0x419ad2bcd891333e, 0x9c23ed852bb27453
        .quad 0xcc5ef541d4f75f66, 0x06f96760883b3cbf
        .quad 0x9cb35ef7b13245cc, 0x6c242e681c17d32a
        .quad 0x10b6c82e993c4ac0, 0x8e27aea699500440
        .quad 0x59520305bae441b2, 0x8fccb9b7e3f4a9ec
        .quad 0xe0b8b1403e77e37f, 0x091147fd67a4d146
        .quad 0x21497d4f04dc6d65, 0xd9d99ffcb59c189d
        .quad 0x33569efbd512fc53, 0xbfce21869a208342
        .quad 0xfaa48e562e57726e, 0x12adbbf7fff7bc09
        .quad 0xff94dd917d49ae7f, 0x7f7bed180c7d0baa
        .quad 0x93ed18bf79ed6823, 0xc135f0e277900b73
        .quad 0x858d9f48c18aa91c, 0x9603261cc110b13f
        .quad 0x61a4ce29b302edcb, 0x42db5075f1c875bd
        .quad 0x261f75d02fb4c510, 0x76e4402436ffb938
        .quad 0x2196823859865944, 0x0c8a51522619896e
        .quad 0xfdbcc34be44e15a1, 0xf3a662f7c0b25a3c
        .quad 0x6506bd1774823d2c, 0xb5f82e8435ff1292
        .quad 0x1138b8128321e88c, 0xe0fe774bc02eb23f
        .quad 0x68f92f6e47d9711b, 0xc3193cf1378ba803
        .quad 0xbb08ba26aaea57ee, 0x248a7407f1e04daf
        .quad 0xe08597966774b9c3, 0x1c5528863d3439c2
        .quad 0x699fba68282f7785, 0x284fc6a5d1c12b7b
        .quad 0xb227175aec7c85dd, 0xa85162eb0f8f5d65
        .quad 0x2b3816c07d500bfa, 0x51f10a029b29b99d
        .quad 0xd7b2c864d1a2358b, 0xbdeb8475b9fb80d6
        .quad 0xb632a22f820925f2, 0x50dcc278bbc2b051
        .quad 0xe3ba410ae4f45828, 0x99448620b6411568
        .quad 0x4df1b8e066387dbe, 0x2a8e6c13284fb71d
        .quad 0x14a27d511f4fcd38, 0x6fbaca5323e173c3
        .quad 0x36769eb2fb143a77, 0xfbd226dfc40440e7
        .quad 0xdd115726c10f1db1, 0x6b32fc8a83218202
        .quad 0x1e1aaf3752610a8d, 0x7986e0cb9bd56322
        .quad 0xb3b392601a9769dd, 0x6b0994dc8310e76f
        .quad 0x9cb6984408b26ffc, 0x6cec2309941c79c9
        .quad 0x0aece9e9cc11ce94, 0x1da224f216e4f444
        .quad 0x8e8d4e415e6b5d05, 0x4e6be354f986a916
        .quad 0x4422e7c199509bbd, 0xfc1cba22289e7a91
        .quad 0x8a7da16458be45ec, 0x30f5099952b596ed
        .quad 0x9d5cb3ef367ca018, 0x0f060e68daecf377
        .quad 0x7908be0119c5da90, 0x635b1e7ef411b85d
        .quad 0xc95da02c81ca3588, 0x68905e5b5bf2b036
        .quad 0x2efedb5fbfc314e3, 0xb06fd77c59854b9e
        .quad 0xef41bf24b77e4ae5, 0x32daf07802710cdb
        .quad 0x179ddca78ccc4615, 0x4d73a69439c36419
        .quad 0x59fce20d68242427, 0x48f5d0eee6cb9d3b
        .quad 0xad85b5ffece8fb94, 0x16568396e65d2848
        .quad 0x1b9a747d70cb2340, 0x98192f955678e6d5
        .quad 0xad46623f09fec110, 0x876cfd29017c9168
        .quad 0x25b17cd4c5c12cdc, 0x997e7f4240783169
        .quad 0x3a17d33dc40e1135, 0xceef32fa887c19ce
        .quad 0xba7d418a316bd9fe, 0xa53398ca07da904c
        .quad 0xcd301533d0644355, 0x65690db135970bc6
        .quad 0x69f869d4c1c47096, 0xbaf6cb210379cb3b
        .quad 0x8734fe49a2b12e7a, 0x8b7c7fc62f440602
        .quad 0x17379ec2bb37286f, 0x1de60e345996ffd5
        .quad 0xded773d54f95d004, 0x33575c97a0518595
        .quad 0xfbdbbe9e33e584ca, 0xad05feddb6b779c5
        .quad 0xaf6d84b8e9ec3624, 0x34125638d5854415
        .quad 0xb2e826ad505d1ed9, 0x9ff19c9d3e7144f2
        .quad 0x4c65481027081a4c, 0x64fe4e50e7795183
        .quad 0x1efae1f10ee338a6, 0x7e386ded1b828049
        .quad 0xf9a131482aab6e86, 0xfeacd4482035d00f
        .quad 0x7fe2d6642306b4a5, 0xbebaf4be31c620f8
        .quad 0xeffe8efca5678796, 0x01e9b74890347ddc
        .quad 0x2dd95f6fc56d0757, 0xc194b29e061795da
        .quad 0xf90696d7d3fd49e5, 0x0dbd5e5c23196570
        .quad 0x599bf368176752aa, 0xba33394f0118095c
        .quad 0xb5dc4f7f809f7322, 0xa8ea034b8e75b02b
        .quad 0x62ae9f06996b7742, 0xf02671fd928bccdc
        .quad 0x5b423786defb220e, 0xc78a3cc4f276fe70
        .quad 0xb40480dff0de0267, 0xbda3b6351fff442b
        .quad 0x129a5332df89a38f, 0xaedae09baf4d8ba7
        .quad 0xa1a0acea1562aff7, 0xb997150504b910fd
        .quad 0x7c22747375f117d6, 0xbd59cbfb766a13c9
        .quad 0x80803cf423ac7bd2, 0x1cba319e2d38c05f
        .quad 0x556e25b896ff302b, 0xaa73641481fcaf7d
        .quad 0xbefd22efb401647d, 0xb374061b310b28f5
        .quad 0xdf5102f591fa13d8, 0xa683d0c2ab08d891
        .quad 0x81772b3892bcea73, 0x9318c3ae73a5a22f
        .quad 0x4d7c25c77e50bc0a, 0x74970ad7aaffb654
        .quad 0x7951da238fa28550, 0x60e480497190848b
        .quad 0x1b4369e78c21f413, 0x0ec6e04d10234e21
        .quad 0x7fc2b37ade65266d, 0x2fe9607ed1aa46f2
        .quad 0x7962de60c82273f0, 0xd28391ee0df7067c
        .quad 0x892214c7975faada, 0xa17c7a09a41e30ee
        .quad 0x6c76bf5a14f49e84, 0xab384c2488748630
        .quad 0x67329fd3e7f27a63, 0x5950082060ee132c
        .quad 0x390698456c6f6bf3, 0xdf63727891db62a1
        .quad 0xe4452a102a920d7d, 0x8439c593f29bc9c2
        .quad 0xf98e45d4e74eec67, 0x1717f7c51e1c2ed2
        .quad 0x2190d0915b70c62d, 0x49f09e8b7f0b9fbe
        .quad 0xa3989e2881f58b43, 0x4c2cdb45383bb1a5
        .quad 0x6b49a396fed32648, 0xf1f2ca22cd39ce48
        .quad 0xcddc31924df3e65f, 0x7ce591fd179790fd
        .quad 0xa6be1ed94ea35ac9, 0x06d9feb76ffdef94
        .quad 0xd94663e880a5c55f, 0xaae35678b1d4093b
        .quad 0x2b31a00d113056f7, 0x1efacd818c372dbc
        .quad 0x138350e69be2b26a, 0x5d561ac7cd5ff7f8
        .quad 0x39c251d292a493c1, 0x95c5540534de64af
        .quad 0xc9edda43777c8b16, 0x462b8658917062c7
        .quad 0x1951685498c6ce1f, 0x485231e100d250cd
        .quad 0x37bbc085a83a2bbd, 0x01cb85c38653783c
        .quad 0x42b61eebcfa1e0dd, 0x764ddfafeaecadb6
        .quad 0xe568cb772c9a6aef, 0xc783031c3624e268
        .quad 0xf1a163de4e8e5fdf, 0xc60a43a8a7d75398
        .quad 0xd96d25b917b3f2db, 0xeda34ed58c4b1b42
        .quad 0x0c5d4b9c1fa7e72e, 0x1be7c58356015dd1
        .quad 0x701bb0aff932702a, 0xd297d2baed4f331a
        .quad 0xb4546709336e93fe, 0xabc4bb8937aa6ed1
        .quad 0x153719e0ea6bcdd8, 0x238dd004ad5d1eea
        .quad 0x767ada02626353ae, 0x199329fea557690c
        .quad 0x3aceee5d0e16a336, 0x474b9009146f9fc7
        .quad 0xdaf8719599e1ffee, 0x52d8777ecd22389e
        .quad 0xa60790e75b011ee2, 0xd70d740f2ffb1b74
        .quad 0x7b322fe761da810e, 0xbebf8cfb6e94d069
        .quad 0x0284365c3a767c01, 0xd7191159c12840bf
        .quad 0x946dc114dd4c9637, 0x679f0200d99ede76
        .quad 0x7c5d0f805a0af337, 0xc5b7a100ed49c144
        .quad 0x8425e3457ab469c5, 0x18ac03a270fa8415
        .quad 0x9a30d15d5548d939, 0xe3e7ba2264639ff2
        .quad 0xa41a5bc4fc93af84, 0x85447847f5fcd8b4
        .quad 0xd66fdfac497ad5b2, 0x7aa2e65d2bf64a31
        .quad 0x80009c9bf9c3bb58, 0x33955c720d222545
        .quad 0x914e6acc4a71c9f3, 0xfc489cab8f11662a
        .quad 0x42ef24f3866e8965, 0xf8591b8fe42775a0
        .quad 0x7fceff7c4c5587f8, 0x98fd97a82b026aad
        .quad 0x883512397aa91eaa, 0xad3960496e116b84
        .quad 0x851d5ef4b306447b, 0xb68ffe279f84cddb
        .quad 0x5a9bc50bac4020aa, 0xd5771abed931e732
        .quad 0x5fc80ea72c84214d, 0xbe3011de692c9dc0
        .quad 0x1579d2756000c5cc, 0xd32e7896ff2dad66
        .quad 0x10936d2088809073, 0x866fff24cbe0c630
        .quad 0x183d5b75ba620be4, 0xc000f67e5d63fe19
        .quad 0x13dc919d1f83940c, 0x2a838a89fbeea39f
        .quad 0xf72f0ba43cbb5665, 0xd54cb9c52acf3073
        .quad 0x2ca2461c0d44a626, 0xaa20d08657c0b1bf
        .quad 0xb7dcb66248678b6b, 0x7a5b9e5fe5ff0208
        .quad 0x4a804e2c23d5511d, 0xa196783e3ecfd112
        .quad 0x0390b96a43e67df2, 0xbd12c22920ba4fec
        .quad 0x98f17ca6430b8a06, 0x336c74b6364fd770
        .quad 0x20a35e6fc5704ffd, 0x4e1a4edeecac31df
        .quad 0x80f5fe62264ed320, 0x87b0ab32033c5454
        .quad 0x4d25b7f353c892e2, 0xcff76e8f769fc57a
        .quad 0x47fb18f2daa2a12f, 0x87dad30367fbe7bf
        .quad 0x2f61bd5ae2fe9b31, 0x67af6817f13b1503
        .quad 0x2dadf2c9b28532db, 0x4bb958396a2cec3e
        .quad 0x6a2568ac685305c4, 0x59d65d0275a44f13
        .quad 0xdb05ba84a64a6244, 0x68d3524eee45686e
        .quad 0x2685f4bd36995cec, 0xbebfaafe1ec1924e
        .quad 0x3574b10fd27bf61a, 0x347b0062b6beaa6f
        .quad 0xf2c5b09edc47609b, 0x3e19691835c20ac7
        .quad 0x347163f8a10e1d7f, 0xe97124824752fc14
        .quad 0xbea412f74363214b, 0x27f9bd4186b6b7a6
        .quad 0xd794bde78c273c67, 0x802cc8ae0b4a18f5
        .quad 0xb286e4340306a466, 0x86f1265583410a8c
        .quad 0xd1f0a850c2128847, 0x52f71e2653947122
        .quad 0x63a154e0356f6bfc, 0xc5e91176f3710470
        .quad 0x86b9bdb987d6516e, 0xef55ac75420634f5
        .quad 0x45a5befeab5fd43c, 0xd3736c763d6b9f3f
        .quad 0x3d3e61e6d3cfdc9c, 0x8da2f7acae1c0848
        .quad 0x08e582d6eb5680e7, 0x9c7d1e680ae891da
        .quad 0xa1e7913a86b6e042, 0x9cca4b1482c3211b
        .quad 0x63436384942adc10, 0x08f4bfd57c2d6657
        .quad 0x7c0c974c1ca29a63, 0x4ff95781fdd69a62
        .quad 0x534842e1df0d5fb9, 0xdcaeea4c0146c369
        .quad 0xe1a75638031587de, 0xf7ad4e74abe87dd8
        .quad 0x0cb00d1ba5da01c5, 0xa7423c56e25a5541
        .quad 0x28c465a13c58a7a0, 0x30c82c82a492e230
        .quad 0xd3ad7053fa5a09ea, 0xd0ba10728722751b
        .quad 0x08d3a9bc51d93541, 0x65cedf284bfc0a54
        .quad 0x486461ba31eaebfc, 0x0918df844e7f055d
        .quad 0x8ce0ba11c7dcbcdb, 0xe5a486dfe41a56b7
        .quad 0x970b23a7ecf96719, 0xe216cbdfb3776489
        .quad 0x2a83dd02f87213bf, 0x6d4d86073587754e
        .quad 0xa43edec1331d6303, 0xeeac30282e8367ff
        .quad 0xa8ceb4b794a42ac6, 0x4abaec55662586d2
        .quad 0xb42cfe751a16c077, 0xaf76c8b86e1fb3fe
        .quad 0x93125552773c5854, 0xc122a054d8446221
        .quad 0xc5f835a561ed6aca, 0x68fbccc9eeb4f27b
        .quad 0xbb857b1d8b41d03d, 0x70f205b525625ad1
        .quad 0xc31ea063815f788b, 0x711a33cb4a0c71b5
        .quad 0x4e93e6a422f1e288, 0x7e12144b8a0964bd
        .quad 0x250f5cb481ef5f21, 0xc204be21d65694e1
        .quad 0x0b9b88ca2af5c99d, 0xfef86d7662b2a747
        .quad 0x3abf7b26e1380988, 0x54c1d0a874e74d03
        .quad 0xc5c3846687f6750f, 0xd0867e90a8d41d80
        .quad 0xd3d13fed349aab9d, 0xe813102666e5c103
        .quad 0xc4768acba568faa4, 0x4a789f68b461438d
        .quad 0x2d0b710ef1cf542b, 0xeca959d6df8d4f0c
        .quad 0xeb5ac1dc6192bab0, 0xf02c6a9b2a184409
        .quad 0x463276633d0c7963, 0xde3391a1e9c513d7
        .quad 0xc010ebdbbebcc556, 0xcf2990d275803a45
        .quad 0xfe2de147a5c6a687, 0x2cf8fc33ed5830f9
        .quad 0x1d82e8324fe31726, 0x884eaab0e6f7d1a5
        .quad 0x7e0ea38abf7962a2, 0x5ca22950eee54752
        .quad 0x7f45ac15017bb620, 0x6f56bebc4fcda023
        .quad 0xd5fcad4987c9e218, 0xb62ae431263d8ca7
        .quad 0xa37603d4d8b0c7ef, 0x36463571f80522b8
        .quad 0xa3a8d250aaba2125, 0x0158b942befcdfa5
        .quad 0x8d74125043332cfe, 0xb2de54fb111a8002
        .quad 0xbcec7fd9f697dbdb, 0xa706cb14de1eabf5
        .quad 0x0a1a9893f694f8c4, 0x3458a48e315a5bae
        .quad 0x289206ac5b2ceeb1, 0x8959d5548844fd8b
        .quad 0xaa6fd4d11c97a009, 0x7db12638e884e96e
        .quad 0xfb30e42564f1292a, 0xf0f4fea4bbe7e8b4
        .quad 0x519cd53fa43cef37, 0x194138e3ab93a080
        .quad 0x6446633ed1ef891c, 0xb03fb56881caee8e
        .quad 0xcdc42093d4ebc850, 0xf230daeb4996b678
        .quad 0x5e08a736563c87b8, 0x7f4530afa1518e6d
        .quad 0xc3b9e350cac8de31, 0x2c00619b8cfa882f
        .quad 0x4995dff0b1d22211, 0x33a9a3f3ab4ff477
        .quad 0x1513ff365259bf16, 0xb079e7bf514b4830
        .quad 0x95f1217b6383f052, 0x5b7326a6d58cddd4
        .quad 0x269e874044d87738, 0x43318bb463e09a13
        .quad 0xb8d7dff0d296ad81, 0x97b922e8771fa1d5
        .quad 0xca1ecb83c384a3b1, 0x9ab84a4ba219c5ef
        .quad 0x4dbf1485a7c6e21a, 0x82b638bd9751d154
        .quad 0x811a874a7a37a437, 0xf21fbd1bfc7cbc19
        .quad 0x88d605e90a16cbe5, 0x9232840bff775970
        .quad 0x5e666052cbeacc8b, 0x8072ea9f70112ce1
        .quad 0xecf017dd2385b7a7, 0xbfc37607f3dcbaf0
        .quad 0x853beb52434c3ed9, 0xbfb660a3ec097c7d
        .quad 0x3a8653736f289457, 0x3666ad71e9bb6d4c
        .quad 0xdccb67dd01e9a04e, 0x224de36d9026beae
        .quad 0xb7bcd60c466fdb26, 0x656cdfe1541dc65a
        .quad 0xddeac0f2141565f5, 0x1ca1728d236c2853
        .quad 0x04839b8d007ca0ec, 0x8bade3912f65947c
        .quad 0x76c004ba9b95465c, 0xb66e08be5274ef3c
        .quad 0xfaf4445ad17fe2e5, 0x02ee5d4b610270f6
        .quad 0xe241e70dfa6a5f5b, 0xcd85f7d59684bfb4
        .quad 0xec81c8ad61d46583, 0x206dd9bb7dd5ea9d

// Table 3

        .quad 0x160eb266665dfd62, 0x0ad193459b6ca6c1
        .quad 0x6766f68d9f4a8d70, 0x04cae314fb3d75e2
        .quad 0x2e8d6ec9cf9aa064, 0x6950fe3905fde70d
        .quad 0x65b0f9ac8a0224dc, 0x18f0fbb2e71300ea
        .quad 0xc677c1606f81a08c, 0xda730918ed9c8384
        .quad 0x1d48526cf886f10c, 0x5c53b5ecde216e80
        .quad 0x80710d938026b33b, 0xa5570356db1b45cc
        .quad 0x7b5ff8041ff708e5, 0xc9f0c64547070e74
        .quad 0x45fb6351d31cd207, 0x88fde3fb0e3c5da8
        .quad 0x8249187f37dbd2ce, 0x626363436e59da3e
        .quad 0x9f4ba2f574bcd33f, 0xbf923018a48362df
        .quad 0x58451c4bce2774dd, 0xf5659941137b0671
        .quad 0xe37b052e1e5bf7d2, 0x811c92263788b67a
        .quad 0x0414bd1eb9c53b15, 0x4103e7422a1488e8
        .quad 0xb968423a76ddd239, 0xd68e7d6d3a458632
        .quad 0x91f2a4a8bbd8fb30, 0xc6f49e0b6d2590b5
        .quad 0x7ba583161d8d5d57, 0xca01403c8044980c
        .quad 0x34f1403eeafa227f, 0xb56f8d26ea67c158
        .quad 0x6f58906a28414acb, 0xc2a2e383d7432df9
        .quad 0x601341e89a980fc9, 0x1ce526013b4dace0
        .quad 0xe539d86d9c1993ef, 0xe99b38c2d0cc1be8
        .quad 0xbecaf7fd46a81f86, 0xd6fdac1f7fba48f4
        .quad 0x3d7de2bf3a3bbdca, 0x0bfcb9d4f2243264
        .quad 0x5bca6a1c5e492355, 0x7978e1e5851d9e5d
        .quad 0x7f2c89834711dc61, 0x52386f108473ff30
        .quad 0x869ce5d322477762, 0xdb452a37434e59a8
        .quad 0x52b7d09f56d12143, 0xfd70bfd529006ffe
        .quad 0xe9bb48f62cda6d8c, 0x22621302bed041c1
        .quad 0xa8a586b51e30c511, 0x560f59957c8df7a1
        .quad 0xbc71f752f4a5eb71, 0x7cf3c162d169a414
        .quad 0x25b48d8618c0463e, 0x9eed216eff59f85b
        .quad 0xc426b50e3b66fdac, 0x4721347fd6c97305
        .quad 0x51198a2415f8ed54, 0xd2e8b5e37da4a69f
        .quad 0x3c9fab0cbccb5eff, 0xfe936f140cee1c22
        .quad 0xe739385cfa9fd5b1, 0xcc9c1319d51265da
        .quad 0x4bc760fbee44e36b, 0x4eb4a1093ff4c580
        .quad 0x7de87154001e2143, 0x1b41afc6f1b90546
        .quad 0xa1276adbd380d559, 0x26e5ff95bd308ad7
        .quad 0x5ea94b62f51cf050, 0x56f4401c5a83e05b
        .quad 0x0b8844507b50f860, 0x3b6b8e42cb1592a1
        .quad 0xdd3d95bd8129dbe9, 0x388d2ea1d71f038c
        .quad 0xeca660a6fb23d2de, 0xbfac284342e03d87
        .quad 0x3a60712710b57876, 0xcf19314338a49867
        .quad 0x4d373ebfe7ada92d, 0xc79b488711afb5c9
        .quad 0xebd57de68f035583, 0xcd56a3d34812caba
        .quad 0xc134b641b86aa8c0, 0x3c01aeec64327fc2
        .quad 0xe3b947222542ba72, 0x28efb90d9d24bc85
        .quad 0x4fcb627d6dae08e0, 0x000816dbd9f1496a
        .quad 0x0fd4b08f97772555, 0xe74d6a6713f2799e
        .quad 0xbadeb723efc6b21e, 0xcc9d0e2812112e99
        .quad 0x7679e03ab61cbb6d, 0x30b1e1eb0a6aead9
        .quad 0xbc5a63cadf6fe3a2, 0x19f314138e01b2aa
        .quad 0xb29e96fd29eb92e3, 0x3da0b2045180a900
        .quad 0x120a18aeeda1020e, 0xd97dab19cd64fceb
        .quad 0x602515cd883ecbcc, 0xa5c76fbf2a0257a1
        .quad 0x5f4b4e1cd7a58bba, 0x6f07e75644fa7d3a
        .quad 0x747451fe2bd86c52, 0x85de71ce9302db5b
        .quad 0xcef5623950a9e80d, 0x41ccbe23750da8f9
        .quad 0x985ef3253cbae61e, 0x4ad6c88a09108f76
        .quad 0x18a8cc99d09a3de9, 0xf49e4817b3bdee02
        .quad 0x0383152e2613fe0e, 0x7381aad7ec1f3966
        .quad 0x7cdac2075ffbc210, 0xc233a3fb6ae1ac04
        .quad 0x59859cfcba7107bc, 0xb46d766355edb4ae
        .quad 0x2f8585ef374bfce5, 0x82189bc92da4ead9
        .quad 0xf097cd62cc5c06e1, 0x5df70dcebcfadbb8
        .quad 0xd6721da473617141, 0x109ae3e5833d0bbd
        .quad 0x17ca10a28ddddb0e, 0xe92600b890e5e0dc
        .quad 0x8994cfabbd2ea023, 0x98d554ffa9352584
        .quad 0xd2e2bf08dac33983, 0x2f0481b41d197e29
        .quad 0xad33ed83d5b065c6, 0x3bab2d9bf3e7b73b
        .quad 0x44e6d04ccf465c1a, 0x4deb96c973ae9fb4
        .quad 0x7f63bb356106c621, 0x2d01589bd8cc04cc
        .quad 0x27463026a1cb3284, 0x60b8576942acc051
        .quad 0x8166a2e9619ac0af, 0x3c1ba637fe903e31
        .quad 0x740b6e5982149ab2, 0x40727c8404558f11
        .quad 0x864340a28751844c, 0xa2288e3e59f64848
        .quad 0x88c080fd7a2d5a2e, 0x60191ba7f86d819c
        .quad 0xc8cf1b34e5d05377, 0x8edc5e23d4ffb4c1
        .quad 0x260131d2fe96a6a2, 0x391a8bacbed8e769
        .quad 0x94784e7aaa53e558, 0x1ab7379a4a9b85f0
        .quad 0x8e8d104b88d26a8e, 0x945647db9569353f
        .quad 0xd2ba3b2bc45a0cec, 0xbaa6ae12aa1aed01
        .quad 0x84864d3473a6f27d, 0x0d99d71ec85305e1
        .quad 0xd191b1987ecc844c, 0xd633322b0add6989
        .quad 0x0bc738a8522ce677, 0xd2bdefa54ab49378
        .quad 0x7b6d62aebba3fd62, 0x051cf2d382a669fa
        .quad 0xecf86231a7b0f5a6, 0xdb7cf08425912f9a
        .quad 0xbc79f57eced3929d, 0xa0379bc3a9ec5a1c
        .quad 0xd7ce9330580faa5f, 0xbdbbd9f5903e4c34
        .quad 0x4ec49fd496773b21, 0x9cc4b87f03b267e7
        .quad 0x2a515d17f97b53f6, 0x2b5dc7317029992d
        .quad 0xdc026c93dfe18e78, 0x4fedfd6f1fd09473
        .quad 0x2bde31cfdb5503c2, 0x37fbf90ab691a1ff
        .quad 0xdb806071daddf83b, 0xfecff2887c1411dc
        .quad 0x89e4bd7f4faa109d, 0x2294a481588225ed
        .quad 0xc0b33345fca13170, 0xc49a357f3167f962
        .quad 0x446db5bb5c962f30, 0x209456df32d682be
        .quad 0x1793def6368dbc1e, 0x609342b202ada027
        .quad 0x6ea782f370599413, 0xd111365a820d8dbf
        .quad 0x52d83cc866492095, 0x2d1931be343b88a8
        .quad 0xb7a9b8712b0cabc8, 0xfa02bf468492f5df
        .quad 0x73887178476dd827, 0x0555b342b434688c
        .quad 0x1110412ceff57094, 0x13dfec8507bb87da
        .quad 0x594802db5bbb3f34, 0x7f3342912d5cb296
        .quad 0x9faef013aa31a126, 0xd28b84f4ebbe0d0c
        .quad 0x5c26419568e4102a, 0x4c5f003e9f2a5f29
        .quad 0xb5876e8d98deffea, 0x5891f1f8fec0ea85
        .quad 0x01398cc93647706f, 0xef69dd796d960305
        .quad 0x361dfd90376e4a51, 0x2f16f95f8857fcca
        .quad 0x57b10504d6d554a2, 0x6144d85e0ac3fca4
        .quad 0x0a2784a669736265, 0x0553386c52e18f21
        .quad 0xabb8f5ffd983a7f0, 0x0c4397f8706d2fdd
        .quad 0x3590744936f0297c, 0x995c5b346ae99725
        .quad 0x088fc11cdb1d4e29, 0xda8bbe9d14d29756
        .quad 0x1874167f94cb9c7b, 0xe34dbb04c2f4c11b
        .quad 0x874580f23ca3624e, 0x5a00d449b8c64e31
        .quad 0xb7da2d076a76a060, 0x709b6c54f576527b
        .quad 0x35d24cc9382e04bf, 0x1e69a59f351c9d4e
        .quad 0xf6769b5fbd6e9fca, 0xe61038e8618fe473
        .quad 0x2682eb7bd4234fb5, 0x700dc1e8276ad0c3
        .quad 0xa5ada99ff3d71964, 0x9b533e1b86d2709c
        .quad 0x8c7d7510cb3201a3, 0xe45262705cc4e01e
        .quad 0x43fde1de116ae7ab, 0x02286dbbfc734cad
        .quad 0x00e39a6ce09d6ed0, 0xeb08821d306caa63
        .quad 0x8f1870fb1318d64a, 0xc8fddf7c3093df90
        .quad 0xf2150339a98ae9a7, 0xc02f2774c4b525eb
        .quad 0x983e6e3310e581c0, 0x93a65474bfbdee75
        .quad 0x4867fd8572d0cef6, 0xb7bea29fb7a544f0
        .quad 0x507d8cb11d6b1f05, 0x236805234a1659c6
        .quad 0x8f3c4d33f7568342, 0x13f520de0f359cdb
        .quad 0xa6c3e7895e9f4816, 0x13ff28569677bb26
        .quad 0xe584c46f2db77514, 0xae9e813dee399de6
        .quad 0x4eb5714359d66a34, 0xbfb89922b73dd86c
        .quad 0xb0f0fd1faa9442ea, 0xf2883a1ec3d18d3e
        .quad 0xbeec1cb12cfad78a, 0x15f5253cb514f3c9
        .quad 0xdd003d06f263cab9, 0xfd009c20c92e5ab9
        .quad 0x0fd8014ad0442bf5, 0x4c0ced843dcdeebf
        .quad 0x0a212ed6da192296, 0xc179f704c56d77a0
        .quad 0x378c516a1aa0cab5, 0x74818c58eef0bd26
        .quad 0x58892c8a7cee50ca, 0x0c49bb656a8b9c40
        .quad 0x2c0953f1ab5cab18, 0x6ab03c888ed65761
        .quad 0xc1fd74b21c11877c, 0x8461eaf590a2c0b5
        .quad 0x68f061c9a71ec785, 0xae5431fa70b3b563
        .quad 0x6db1b60c17d2d997, 0x4cae605c6e6550b4
        .quad 0xb4a5474d36a0b7b3, 0x5ae4ef45106b94a9
        .quad 0xd53fbc2ecc27f4a4, 0xe2f356c58834370e
        .quad 0x43b1831093029110, 0x035cbc829ea30450
        .quad 0x17b2ddbddd596caa, 0xe88162452cc59450
        .quad 0xb8c613f73c6e11ba, 0x4082b4b621d2dd65
        .quad 0xce053582e1b19199, 0xe452e4dac7de42d9
        .quad 0x5c4d1e98c67e589d, 0x0996cd98c3121b4a
        .quad 0xe92254e1b1e56558, 0xacf9b17ba7132490
        .quad 0x150c575183f178b7, 0x8a3e296b381c03d8
        .quad 0x1702e3072dcffea8, 0x4a34935c30e5f547
        .quad 0xacf4beee18d85294, 0x5d611f630a64d4c7
        .quad 0x63d25a67ad7a8685, 0x1a5aae92404d2cc1
        .quad 0x1eb5fa91d527572e, 0xa762776e30bbcc93
        .quad 0xf4d21bd4bdec6cf2, 0xe6f15383da5bac8c
        .quad 0x8b4da7d5a2bb6822, 0xd05213cc553167ce
        .quad 0x14330bd21223f552, 0x1ac92b2038100d28
        .quad 0x930cd10aaed93c19, 0x0e105c5aa060f245
        .quad 0x617196e57b6208cb, 0xd98bc100f23c7dc8
        .quad 0x272d6aa44f3e077d, 0x5419c09bd3b3b8be
        .quad 0x2057afdc9879653e, 0xc677a9e8ba8c976f
        .quad 0x446874597651af0d, 0xcbaa7e3a3e2c2798
        .quad 0x0c07efb82944c737, 0xd7b6a6be60cf4d95
        .quad 0x4e3f16ea4102390d, 0xb8893775fe04161e
        .quad 0xe8468528ac5861e3, 0x0ec4b090424e3997
        .quad 0xe8f859bed153c8d2, 0xf0829e12fc21d7e8
        .quad 0x9be90a1b83249df0, 0xd662224775087b31
        .quad 0xcf40a8c48e7edd8e, 0xb825419dfabcf18f
        .quad 0x385d8210b88e9481, 0x1d5669b17c667484
        .quad 0xd7bb8eeb639062af, 0x347bbbf7207d240a
        .quad 0xbde2fe0cc8f20825, 0xd0ec51d1b56bed55
        .quad 0xcddeb9dec6ececcc, 0xf9c3f8797eb4b4f5
        .quad 0xa8af36ee3ee0709e, 0x5d1b913741c90078
        .quad 0xcc9ab46ea971a977, 0xe6586b3018ac9a58
        .quad 0x8f970f6761eb4467, 0x743baabc3a990ffb
        .quad 0x1d0616ad281ea0e0, 0xa09ffd16c6bf6cd3
        .quad 0x96fb6f4e4b5f2ed6, 0x3d9e62332f0192ef
        .quad 0xe321b10c042f1859, 0x3e2b16ef9fa155fd
        .quad 0xa923c444bf6ba735, 0x7566887837e02730
        .quad 0x4528e78829caf161, 0x5c1554480d87529e
        .quad 0xaba58d542939f3e3, 0x6c38f0f0583c7c16
        .quad 0xffb5183dd40cfed8, 0x9231313fddf3fb93
        .quad 0x1923b14776b1d5a3, 0x43d6a3a44bd11aeb
        .quad 0x75c887d7d200df5e, 0xd433829bc5269591
        .quad 0xcd74d9f8020a9964, 0xd53370d70e27ea12
        .quad 0xcd92d2bb99547df8, 0x1558a8b93fdd3bcd
        .quad 0x3fd0489f83ad9bc2, 0x31f76be207438827
        .quad 0x24ab346898f9aa43, 0xaabede82da7c087b
        .quad 0xc09bcc042f07d269, 0x093baf21cafae7e3
        .quad 0xb0e7222d33f3c290, 0x3be213caa29d59e1
        .quad 0x36b9d1430aa3aa0d, 0x8edbf193b721141c
        .quad 0xcf713d3829a18dbd, 0x5853402f0ba767d8
        .quad 0xdf086d8f09310f80, 0x93c7f51cad231266
        .quad 0x83923a3cd8333eaf, 0xc57d3c8061808b8a
        .quad 0x1dda88843939edef, 0x99a3cd84c20c4a0d
        .quad 0xd4c878100eee1fa2, 0xa2a275b30de307e6
        .quad 0xa3d9802b960c0dae, 0x45c979f2aa35e1f8
        .quad 0xff7ec62a42fe0974, 0x43cd7065f20385f7
        .quad 0x5b74ac6a6c60b59e, 0x0b6e9c40cb2239e7
        .quad 0x921d3df0a71dc6b6, 0xb47b53d60409651d
        .quad 0x2cef3beb025c13d4, 0xbfef9b19ced532ad
        .quad 0x08c76a9b2711ba56, 0x6e5b113357288cc7
        .quad 0x6a6fe2984bf7ed18, 0x27440baab5f66da7
        .quad 0x9ffaa5fc21e5d18f, 0x659ee8dea8cf0aff
        .quad 0xb6b9d41c4cc7e12e, 0x6e01b83610edca37
        .quad 0xc08e1c2898f70dfe, 0x5d82b2e59b17dd24
        .quad 0xaf3ec9e8dc05e135, 0xad8a64480a92bdfe
        .quad 0xf3db902283db4acb, 0xdd6517e9d7f50d16
        .quad 0xb622505b38df4a0c, 0xdefaa56129e02e61
        .quad 0x939319ddb2c24205, 0xec2dd62739383ed2
        .quad 0x8b38cca918381547, 0xcdbbb591bd095ab4
        .quad 0x6e3ac4b3d728a55d, 0xa96c4c2a5932072e
        .quad 0x0afcb199b0c80a3d, 0x6eb1c7660a7fe623
        .quad 0x1ffb9b07ccdd1d42, 0x7c4d1c00c86395d6
        .quad 0xb50d5bdb92e134cb, 0x1b525935658d6015
        .quad 0xc061a06c59cf0614, 0x26a934ade63fbf2a
        .quad 0xbf43a35e5ad726e5, 0x3ab179557cb0b207
        .quad 0xc4b10efd3fdeea44, 0x43fcc6516367389d
        .quad 0x6ee9786a0dd6270f, 0xea8d69829a0c0684
        .quad 0x5ca4ce55fde5db5d, 0x315fd690242ea74c
        .quad 0x3f27cd525764c4ce, 0xa7bb433107bd8a24
        .quad 0x0ff77d1bde3d257d, 0xec9d5f81556301ad
        .quad 0x0d3b426b9abbc1da, 0x3374c09544e2043b
        .quad 0xcf6bc2b714a940c0, 0x5dd8ae4311d898ae
        .quad 0x1ff0d8bbb6edb094, 0xae3b68cad20ef22c
        .quad 0xdb0884e2b167c166, 0xed8c1b027a015bc3
        .quad 0x1e378102780c4ffd, 0xec512955704b1d3d
        .quad 0xe364cb31524c472e, 0x976bf8f7c2f501e8
        .quad 0x2ac0c26185e6d13b, 0xe3e45413318e1f15
        .quad 0x5f0a054f2f332f23, 0xedf11647264b471d
        .quad 0x20eca36264541591, 0x03d65ad816c37b4f
        .quad 0xa7511621d1425c33, 0x6801935d299b3b5a
        .quad 0x7ca082cfc7ff5431, 0x2778dd603b5fb7ff
        .quad 0x59950aa026a6bd5f, 0x2bda958c4fb172d9
        .quad 0x0062ff87a130d6a9, 0x8587192a9c33d6b7
        .quad 0x7b2755d0c769859c, 0x6b1b5d8ad5fdc606
        .quad 0x3311ad349478595d, 0xdcdbfa24d8dca7f4
        .quad 0x313a08a6ec33e1a5, 0x504a60f525cd63b4
        .quad 0xa2d8b54690dfc668, 0x8abb9ea771fedc10
        .quad 0xbb0716a024cb7777, 0xdf706e5c8c5fd604
        .quad 0x3122c9f1d24b5e2f, 0x944ca12ad1b68c27
        .quad 0x4585f0fd1f38f72c, 0xe1e174a393cf125a
        .quad 0x12eb8f4f8f732c1a, 0x4fcbf73c0a58932b
        .quad 0x1c2af9676954662a, 0xc442fce33193bfc2
        .quad 0x490826bacc65947d, 0x7e2353be48a054bd
        .quad 0xb781e13096798aed, 0x40bb57932e3d5f7e
        .quad 0x6a703ea05b7d4137, 0x00d510782606df91
        .quad 0x93045ea0c6c47b2c, 0xa202c6481b5013e1
        .quad 0xbe56a401ab276523, 0xd26e7f23fb566f0d
        .quad 0x1dc049763ad4e968, 0x4b2c5c5e3ac9b43b
        .quad 0xf2fb1e8edcf134ad, 0x768e7adb246c8bb3
        .quad 0xcc5caba2d658811c, 0x647d3f5175d9ab28
        .quad 0x98401ac944f2a7ca, 0x11c997bb33169192
        .quad 0xaac403dcbb91111c, 0xd1ba9ad8afc2f716
        .quad 0x5534680ff260d882, 0x0e8282c119065c8e
        .quad 0x44e7004da699c4c4, 0x3ea399eecb3a04b1
        .quad 0x7dac40d78f2511d5, 0xc28c5f08be33a830
        .quad 0xe50ca919e11bd19f, 0xaf02db1a4ca8dcef
        .quad 0x99ac189bcf4fbb60, 0x96b785cee35c6b22
        .quad 0x12da0958555bc8dc, 0xe7c6c6a1dcf38096
        .quad 0xa2de26edd894b7e2, 0x440a554065a88a9a
        .quad 0x26c9f18bc1662bbf, 0x4a93d77c71fac4cf
        .quad 0x35c1dcbc09ff5f76, 0x45ba62d0acc4173c
        .quad 0x2da60084049f9236, 0x22c5a57c81d8020a
        .quad 0xf994d3aab541a244, 0xa6d3b88265cfd6b8
        .quad 0x0c614209e8467c30, 0xc39822c56968120b
        .quad 0x3e00b717e71cfa89, 0xf85a0b53e60b8796
        .quad 0x4109b3e5dcec94a0, 0x346b0a0e221f3fbc
        .quad 0x02989b48f73ac8bd, 0xfe698684dbfceec1
        .quad 0x9dbbff1ca13d8946, 0xb8739912bec5f070
        .quad 0xe5acd5d76c608c51, 0xa5a6e0b790900d3d
        .quad 0x18e71a08d5079ece, 0x6bba6af741c2045b
        .quad 0x83ca11854eec553d, 0xfdef0599acdfa922
        .quad 0xa78d3dd10ef31700, 0xe0d8fda338436963
        .quad 0xcca6a9d976fb7441, 0xa4df5a02fec7623b
        .quad 0x1ef5e020cc07a981, 0x6fadf8fd14cb718a
        .quad 0x8235984ca4874cc4, 0xd56a09fc4d98d8b9
        .quad 0x9151c26bf10128ad, 0xd5798573032222eb
        .quad 0x3f995dfa4b1fc7f6, 0x406a02cee0fa1e88
        .quad 0xb74e5052d65c2237, 0x22904a81bf3dbc12
        .quad 0x5b3ea99f8971618c, 0xf40bf0573b425554
        .quad 0x30d1c39d641afb8c, 0xa947f44efe568dce
        .quad 0x3bbb844d643a075b, 0x5468a163530c2861
        .quad 0xbb39535fd2c4f7f0, 0x76fd309cf3a01add
        .quad 0xef11c0c13b77cd18, 0xa92815daae147b3f
        .quad 0x057deeb697b50fe8, 0x54639a188445c477
        .quad 0xe9e28022a4f7509e, 0x86bb1909c10fbdbd
        .quad 0x722938a9880e58c2, 0x904e45aca245ca44
        .quad 0xa8bca08f7ddcf1d4, 0x9af489336130e221
        .quad 0xbfe52a955c4195b8, 0x088c84b9140140a3
        .quad 0xdc4f3de4ca50528c, 0xea41c98177bec15b
        .quad 0x79e03614f16e682b, 0x74f21c74b0570897
        .quad 0xb3f06c20ac96a2f8, 0xf4f11dcca0742fe6
        .quad 0x0603eb5c70d74522, 0xd80f873b64636140
        .quad 0x0cd876dc1863adf5, 0x282db95ce4ef06db
        .quad 0x72153a29c133a3da, 0x00c48f712e6e00c1
        .quad 0x766ead7d122a8457, 0xdc3f1c02d890ee8a
        .quad 0x13f4a8abad4ad078, 0x6186f1cdf725b72e
        .quad 0xa2a08c4285fb91c0, 0x977229810c31b7d6
        .quad 0x1064c22617cc04e0, 0x99d5928676b16552
        .quad 0x3e9f411c1de7362f, 0x1700010a8b76bb94
        .quad 0x11abec1b0185fda7, 0x697d29d6ea62df82
        .quad 0xfd577ec334981894, 0xae388e8aa149557f
        .quad 0xc3ff71225a4d6854, 0xd5af1d8d6e287dd0
        .quad 0x4e95295dfd710ee6, 0x4212ede02a20b043
        .quad 0x4b60c983104ea1d4, 0x8b8eb3c734825ab7
        .quad 0xebc5649125afaae8, 0x9885d0fda73df366
        .quad 0x2c4a3b4ee5dd7b97, 0x07941bedc2f9e6ee
        .quad 0x89ede318ad36fb49, 0xeaa4993faedc1262
        .quad 0xc41b80d85438d201, 0xfec3fd3f611b4b3c
        .quad 0x94087753775e7bd4, 0x518923b90bd9c154
        .quad 0x8cd4d75c9b523e10, 0xe21c4e7a1b268e55
        .quad 0x3b8225df09ed9cd6, 0x0d5ebd23450aedf1
        .quad 0x4e84a34a6bbb3dd6, 0x42791814af217b04
        .quad 0x8f905fd3a98d7ac9, 0x2bbd59cee7b85e2c
        .quad 0x992e1968f212829d, 0x5ae5a7dde920506e
        .quad 0xaeb67e6f7f31a209, 0x1559eb6fdb6c9132
        .quad 0xccfd5b53c6baa02f, 0x0c4a0e55891ebf0e
        .quad 0x120eb06e337523e6, 0x72940dd9697b2b90
        .quad 0xf3e998b833651ed0, 0x9caf8af9eff700fa
        .quad 0x26edc227215ed300, 0xdd22bfa5b7598122
        .quad 0x02745656275d9eaf, 0xbb3d57b553fcc9c2
        .quad 0x794235a0c636a16a, 0xd67f764b5be1988c
        .quad 0x1467486150dd20a8, 0x5531209167a98988
        .quad 0x083f18bdf7f8ad09, 0x5aa1a69b37339fde
        .quad 0x101a27c439d97601, 0x718ee5fa0c8ca15d
        .quad 0x0cd8290e7938e191, 0x8689a224b6568314
        .quad 0x7998ea6f41efd33d, 0x812b4fda2cb4bf08
        .quad 0x920dffb862209eae, 0x4d3a4ef35d359afb
        .quad 0xb71c3747ad72fce3, 0x7ea9dc4fd52927a1
        .quad 0xcb61d18173b65050, 0x3ce2f2e7cdddca54
        .quad 0xe485657c7f155889, 0x5a7ccf8578c5422f
        .quad 0x200c61ecf955c9e6, 0x9c3676e684a16d8b
        .quad 0x48d739213515bec4, 0xcf9924be1dff57b3
        .quad 0xfefceba0d05c01e9, 0x2f5705e1e9eb12c8
        .quad 0x3c03a3ec94ada4d0, 0x817f385f7f2d5d74
        .quad 0x5394fd3e8295b4cd, 0xdf2640b9c871c198
        .quad 0x15cc294963684afc, 0xa77d040db41017ab
        .quad 0xb32700284c16fa64, 0x8ce65dfcb5e94bcf
        .quad 0xb82a82bdcf5ab08e, 0x22feca493f1213fd
        .quad 0x41094124e5730bcb, 0x1f30eefb5c934c4d
        .quad 0x667cc2e2177af8cc, 0xdbe8cdd93a3e3df3
        .quad 0xe39fade92db268cb, 0xefa626e454352346
        .quad 0x65142a47efe47a6c, 0xec6340dc5b318f30
        .quad 0x508ca4f8af291c48, 0xb99c04482f33f114
        .quad 0xabb0c8590d7beb5c, 0x42bcea0b1e12c1d0
        .quad 0xf73f0811ecdce2b5, 0x334cbc8579eff68f
        .quad 0xc2a63e7b5ce08e38, 0xebd849c84626ba13
        .quad 0xf7da91845c426be9, 0x9a361fa76881681a
        .quad 0xa57ed7991e9cad8c, 0x3c21ee2dd4183096
        .quad 0x9761c5707f1c869b, 0xa62c2ebf9a0dd425
        .quad 0x3645c6b094b15f3a, 0xf73f3e4b04166bc7
        .quad 0x91b0b2510a9e6d04, 0x67a26dd8bac8c998
        .quad 0x3d03ff7780578ad9, 0xd860e038f273617c
        .quad 0x5b5a1066a119e35b, 0x970d47f3ff7e3e59
        .quad 0x59fc711ce609bb97, 0x2ae75db90906317e
        .quad 0xaf0631e91eb7aca9, 0xe9eff8cfa20ca3a5
        .quad 0x3c870d709e27f100, 0x7cd5f9041e899f08
        .quad 0x66c95957a5ae4a64, 0xe6f082f3e42dfe00
        .quad 0x2f998d93c545fe49, 0x54dde8fd06631727
        .quad 0x6f0fe623b43d1588, 0xfabc9052baab8b81
        .quad 0xcc235513d3e60440, 0x90c34f93477a8569
        .quad 0x6c6174aee3c3cf48, 0xeb73f34b4f28ef59
        .quad 0x0252f8bd1b6e065f, 0x296302912450ad60
        .quad 0xeccd58b1e0c1622f, 0x298c91742cbdf35d
        .quad 0xdf9de7df1dc3fa3b, 0x3d9062e94407ba10
        .quad 0xbbc2395e8614f5f2, 0x54860481a69eea85
        .quad 0x107ab9b3b9c78133, 0x44c2a9b185d3bf18
        .quad 0xc4b1f4b6356cb16c, 0xe5772d01a417503a
        .quad 0xc1bfd070f2149d03, 0xc11eeef3f1f14296
        .quad 0x3626121534ac12d3, 0x226ec82e4c53741d
        .quad 0x0fca368e971026d8, 0x4b254fb82c2d8335
        .quad 0x4214c8367ef7adf3, 0x0578b61ceb6c3669
        .quad 0x9425afe5738f0c3f, 0x3e4198237be600fe
        .quad 0xef16918bd22d7523, 0x4aa8683b4621a49e
        .quad 0xfdffe8bc7d3bf9ea, 0x7784ec6f42c5c11d
        .quad 0x85575bb945ae4047, 0xc9a60fdedbfe60f2
        .quad 0xcade7b8a06c25456, 0x4e769dce9b692315
        .quad 0x2358e7d9a97e0bd4, 0x49fb6c44c8823131
        .quad 0x923cf288ef1cbc89, 0xff80ed43b0cfeaf9
        .quad 0xe2cf2fa46af47f24, 0x3ff12054af4ab94f
        .quad 0xc34df5bb4fcf4773, 0xdf32810102007cec
        .quad 0x61650f0c5eb03e9a, 0xaf58b771a03c0fb4
        .quad 0x114e12f41ac1412b, 0x85583157f61cd15f
        .quad 0x9a8a73f752ee0c83, 0x1daea1efb9443d90
        .quad 0x5071f17468bf18c1, 0x44c58ed074e2a4b9
        .quad 0x93217252be127c5f, 0x52e9940bfea78169
        .quad 0xb6c88b6229458e9f, 0xed54bd943bfb330e
        .quad 0x88092a050ebee761, 0xc3192ce292df9a1d
        .quad 0xffb50053f4b87b71, 0xfd257962ef021f75
        .quad 0x10126cc30ef51827, 0xc289bec3094e763b
        .quad 0x81089c73c5bcaaf2, 0xf35ddcbb55ee8de0
        .quad 0xb1b80e82db646751, 0x81fb042bc9191b66
        .quad 0x79e8a55329197801, 0xe469cd0c51f6320e
        .quad 0xdf9b63b0d4906ebb, 0xda776faa1c1ff90e
        .quad 0x7ba4efcc974a24c7, 0xfc78b6bd6156dcdc
        .quad 0x57432fbc9ad4bdf1, 0xf6b906c3fbe570ed
        .quad 0x0e9e946cfef089fd, 0xfd83b15eb39060a9
        .quad 0xb371aa652d41e024, 0x446cd3b5bbb01f20
        .quad 0x6554a49f8f9f6646, 0xd18207119ff6b03b
        .quad 0x5c49b67888cf2985, 0x841169608bb338b9
        .quad 0x96289133af3be142, 0x7cc38a5603323701
        .quad 0xad597e142306db84, 0x587c7bd7f9e5134f
        .quad 0x8dcd3fa5701a257f, 0x8b2887260417e873
        .quad 0x81ff130f8ec6d283, 0xe28cbe2dfe6ac022
        .quad 0x80ac6790409a0324, 0x945adabdb616a313
        .quad 0xd01dd8178143cf3e, 0xb832e424047bcb9a
        .quad 0x73768b4dafa65907, 0xb857093ac02252ef
        .quad 0x7adfd299e975d341, 0x44c5bc683f83fa14
        .quad 0xc0c03438da50b1c3, 0xe6ba282763118e55
        .quad 0xc2605565166b951d, 0xf9e82a867501777d
        .quad 0x8a03aa4469366468, 0x3cd57bc04aaab38f
        .quad 0x6c81d03ffd68257b, 0x92043b2f6ff918c4
        .quad 0x2336c0fa4fdefe9c, 0xa7cc886ab18a8946
        .quad 0xbb25431cbc0e2e49, 0xc8bad633922d2cb2
        .quad 0xd56a1047f571a04d, 0xa02b49aaea65fe61
        .quad 0x791ae9a96d0c9264, 0x168e41f5a83d6c1c
        .quad 0x5f56a6df318cf691, 0x29b1f3e8105d695e
        .quad 0x240a96b806551926, 0xf0d471afa0315497
        .quad 0x224518c72408eab2, 0x1a20d9e814ff0312
        .quad 0x1b4303ef5fe73816, 0x036ade564f8f9077
        .quad 0xf70086a92fc77ee0, 0x3606e820c49334e9
        .quad 0xbda4189f3bf16fd3, 0x28292882a15116b1
        .quad 0xcbe747f334390bec, 0x10da39cccd5d46c5
        .quad 0x68dbf7b7e373a5ce, 0xa5bae5775b72397e
        .quad 0xb8ba8a7440b8090f, 0xe3b7f922d7d712d7
        .quad 0x4b356d8307e236ad, 0x9a3152a0841aa470
        .quad 0xf45a80a6266c3c2e, 0xbaec15b87d3dc2fe
        .quad 0x7a122a5ba90be391, 0xe0f629ce5e705cf4
        .quad 0x2a262d94a7ed487e, 0x8facafde4bf050b7
        .quad 0xfb2dd2f644e94955, 0x08c4ba3190a6eee2
        .quad 0x46a9ad0c83f08de6, 0x4544eac349d6b8d8
        .quad 0x2c80c55a4e072674, 0xc7b605427484fe9a
        .quad 0xd941150f5523b6df, 0x5930534404a14186
        .quad 0x73317fd2db51d03e, 0xe6a03eb7d65c2700
        .quad 0x19efdcb4cea1a2a6, 0x95fb618d8b6b3787
        .quad 0xf16f7194ae8de62e, 0x5aba0287afbf24b6
        .quad 0x3d1edc0d877ecad7, 0x11439f43f5b4be8c
        .quad 0x8b5cec9ce9362060, 0xb28971ff0a1be93a
        .quad 0x0037be6e00ac9713, 0x17006990a65b23fd
        .quad 0xa6f0eb35b24b0ae1, 0x692b762b5e83150b
        .quad 0x02cd08e7a85cb5ed, 0xe3fe3c89e2fa141c
        .quad 0x322b4173101bdad3, 0x2302327cdbb3d063
        .quad 0xca383ebdefd981b7, 0xb63f54848ddee62e
        .quad 0x70ac07689ba9df75, 0xa0286e1efacfe37c
        .quad 0x7990caef620a67e8, 0xad5d924680e8285e
        .quad 0x9c51966787f531df, 0xa45a74c01a7759b2
        .quad 0xf833d872958bb94f, 0x547260e28d4e3bc6
        .quad 0x5dc233e973784f20, 0x807962d9a003f74b
        .quad 0x99973efdfc50b8a9, 0x53cdad4764d732f8
        .quad 0x85df1d497ecf01b7, 0xe0e1f56d59de2f73
        .quad 0x6ab92011343bd337, 0x20b96dc8f67dae2f
        .quad 0x3067cbadf9153763, 0xd7263f761914ac40
        .quad 0x657349b6b8200bd4, 0x5c496cfbf63c7ace
        .quad 0xf2bda77476e57141, 0xea5073311904aaf8
        .quad 0xfe7d43fd89c83c77, 0x8f73e8d8c2043355
        .quad 0x3c403f704b516bb8, 0xbde79163bd2c9280
        .quad 0x93d08b832753db4a, 0x9c79e22c2c29d405
        .quad 0x5aebf17072015669, 0x79e6520cd4779461
        .quad 0xdf5f6da07e5dd858, 0x5aec0077cf2d1924
        .quad 0xff4f3f8613449b25, 0x782300036ba99c69
        .quad 0x5d728df8f075bc52, 0x25234cecf4641d03
        .quad 0xe17a0626e3a3c20c, 0x96d5b2ee625b7d85
        .quad 0xe081deb3be51cf8b, 0xc0887f9652b6f6e0
        .quad 0xcaf4a980f034536e, 0x11d1f4eb7b11c3ac
        .quad 0x135d880e5a96d5af, 0x88fc1e6b83e793e8
        .quad 0x67371f5258853eca, 0x74744eb6e5cfd2b1
        .quad 0x6153b5ff1d87d0af, 0x4e180103d93f15d4
        .quad 0x778af10eca1c13c0, 0x90e55acd1bb78119
        .quad 0x95ebc2611248f907, 0xa751b6e982055b9a
        .quad 0x50fe90a7767fb633, 0x258b18189157e7c3
        .quad 0x7c3b7c3c043c0362, 0xfb4f8d0da4fd6ae4
        .quad 0x380d1b1e74887cc0, 0x5c5db34ac5c39c28
        .quad 0xca1c631503bb9757, 0x6320ed10a40008aa
        .quad 0x8fad092850e91e3f, 0x5b2dbe386962b271
        .quad 0x29704237a815c1d4, 0x20b9906a32c5ba73
        .quad 0xfae70bd7c73f324f, 0xadd8a99db9d5226f
        .quad 0xe54afa653aa1b354, 0x7b97f415ce1c3027
        .quad 0x481f6f388f740e14, 0x1293c90189111f96
        .quad 0x48e320c15f241e47, 0x8a33651a8d0d6dad
        .quad 0x9762322aeba89ee6, 0x084ec35d424d46cf
        .quad 0x64a7090742a8d316, 0x2d33f4a6b6a03a74
        .quad 0xa38fb91373150de0, 0xc5b8a1153b8be0d3
        .quad 0x45d6a1fc26b2c2fa, 0xf186336cd7d21062
        .quad 0x3cbcb0e0ed090fe0, 0x58f99eb3a2c03802
        .quad 0xdb9f6d4435b12a96, 0x6e7352a5fcc5f5ca
        .quad 0xad4daaacf22b5b50, 0xa1c632c7f3ea7aaa
        .quad 0x1fc844e412ce350c, 0x0fb5919acae1dad4
        .quad 0xea69843f7fd8487b, 0x7c45619996e202f6
        .quad 0x9d4771df84c7cce5, 0xfd99b24638a9b49e
        .quad 0xf4d7e78d053fc071, 0x1996f1770e6dc9e9
        .quad 0x65a85473497a183b, 0x6a78b8181028e393
        .quad 0x3b6ca5a71a28f1cf, 0x50584018e460d8be
        .quad 0xff9ba2c373389a4c, 0x79e2ed5246fd33db
        .quad 0x0b3cd8f71e407414, 0x0b4807fbc81f13f5
        .quad 0x0ef3e41228a72a7e, 0x5720dbf74c9da6dd
        .quad 0x1cfc48aad22667db, 0x6f9f1dfdea41bd83
        .quad 0xbb6437ba33e17567, 0xd1bcb20ce4eca43e
        .quad 0xb6bbc00e78521a91, 0x27070bf660ed82d1
        .quad 0xaf5ec451c69f367b, 0x334f9fa1877ae9a6
        .quad 0x5beca3675940fb34, 0xeac5d61a362ac172
        .quad 0x59d35af925df50df, 0xc81cac90a4716641
        .quad 0xfd437db9e14fa63a, 0xcb039d375ed63e1f
        .quad 0x51121fe004dcc04e, 0xe32d4a5fed8a71fe
        .quad 0xb3e0b91ca49a2302, 0x545e738b7ea8a439
        .quad 0x7fd1fa5c1fff5775, 0x88f45ad16af35af1
        .quad 0x7d809273ffa94f2a, 0xd3ba0ac0459f81ec
        .quad 0x38fc0b04f44990a1, 0x92e38db603ec4ebe
        .quad 0xd0b26f859e474701, 0xa66db40070c6d5ef
