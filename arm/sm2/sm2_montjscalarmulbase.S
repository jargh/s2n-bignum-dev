// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Montgomery-Jacobian form scalar multiplication for the SM2 generator
// Input scalar[4]; output res[12]
//
// extern void sm2_montjscalarmulbase
//   (uint64_t res[static 12],const uint64_t scalar[static 4]);
//
// Given a scalar n, returns a representation of n * G where G is the
// standard generator of the GM/T 0003-2012 elliptic curve SM2. The output
// is in Jacobian form with its coordinates in the Montgomery domain, like
// sm2_montjscalarmul: if priming indicates Montgomery form, i.e.
// x' = (2^256 * x) mod p_sm2, the triple (x',y',z') represents the affine
// point (x/z^2,y/z^3) when z' is nonzero or the point at infinity (group
// identity) if z' = 0. The coordinates are reduced mod p_sm2. Any 256-bit
// scalar can be used (it is reduced mod n_sm2 first). If the result is the
// point at infinity (the scalar is a multiple of n_sm2) then the output
// has z coordinate zero.
//
// The method is the signed multi-comb of M. Hamburg, "Fast and compact
// elliptic-curve cryptography", IACR ePrint 2012/309, section 3.3, with
// the scalar folding and odd-forcing that BoringSSL uses for P-384 (see
// the comment before ecp_nistz384_point_mul_base in p384-nistz.cc.inc),
// which let it use an incomplete mixed addition:
//
//  - The scalar is reduced to k = n mod n_sm2, which is then folded: if
//    k > (n_sm2 - 1) / 2 it is replaced by n_sm2 - k and the result is
//    negated at the end. If k is even it is then replaced by k + 1 and G
//    is subtracted at the end. Now k is odd and k < 2^255.
//
//  - With u = (k - 1) / 2 + 2^255, k = sum_p (2 * u_p - 1) * 2^p over the
//    256 bits u_p (p = 0..255) of u, a representation with all digits +1
//    or -1. Bit p = 28 * m + 4 * t + i (0 <= i < 4) is tooth t of block m
//    in round i, for blocks m = 0..7 with teeth t = 0..6 and the top block
//    m = 8 with teeth t = 0..7.
//
//  - In round i, block m with teeth bits b_0, ..., b_(T-1) contributes
//    2^i * 2^(28*m) * sum_t (2 * b_t - 1) * 2^(4*t) * G. Flipping all the
//    bits negates this, so the table row for block m holds only the points
//    with b_(T-1) = 1 (64 affine points for m < 8 and 128 for the top row,
//    640 in all), the others being the negations of these.
//
//  - For i = 3, 2, 1, 0, the accumulator is doubled (except for i = 3) and
//    the points for blocks m = 8, 7, ..., 0 in round i are added. The
//    first one just initializes the accumulator, so there are 3 doublings
//    and 35 mixed additions, then one more to subtract G.
//
// No mixed addition is ever a doubling, and the accumulator is never the
// point at infinity before the last addition: at each addition A + B in
// the comb, the multipliers A and B of G satisfy
// 0 < A - B <= 2^255 < n_sm2 (see common/sm2_signed_comb.ml). In the final
// subtraction of G, the accumulator is k * G with k odd and
// 1 <= k < 2^255, so it is not -G (mod n_sm2) either; it is G when k = 1,
// and then the sum is the point at infinity, which the mixed addition
// handles.
//
// Each lookup scans its whole table row with constant-time NEON selection,
// so the timing and memory access pattern do not depend on the scalar. The
// first two lookups use a scan loop; every later one is unrolled inside
// the previous mixed addition, a local copy of sm2_montjmixadd with the
// scan instructions inserted, which returns the selected entry in v0-v3.
// There are two such copies, scanning 64 entries (for the rows of blocks
// m < 8) and 128 entries (for the top row, inside the last addition of
// each round). The scan instructions are spread one by one, evenly, over
// all the instructions of the mixed addition, where they cost little. The
// doubling is a local copy of sm2_montjdouble.
//
// Standard ARM ABI: X0 = res, X1 = scalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(sm2_montjscalarmulbase)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(sm2_montjscalarmulbase)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(sm2_montjscalarmulbase)
        .text
        .balign 4

// Size of individual field elements

#define NUMSIZE 32

// Stable homes for the result pointer and other values during the whole
// computation (the local point operations preserve x19-x29): the table
// base, the outer (round) and inner (row) loop counters, the pointer into
// the digits array, the two flags of the scalar transformation, the table
// row being scanned and the negation mask of the entry it gives.

#define tab x19
#define outercount x20
#define res x21
#define digitptr x22
#define innercount x23
#define waseven x24
#define wasfolded x25
#define rowptr x28
#define negmask x29

// Intermediate variables on the stack: the accumulator (Jacobian), the
// table entry to add (affine), the accumulator with -G added, and the
// array of (bf,mask) pairs for the lookups in the order of use.

#define acc sp, #0
#define tabent sp, #96
#define fixup sp, #160
#define digits sp, #256

#define NSPACE 848

// Loading large constants

#define movbig(nn,n3,n2,n1,n0)                                      \
        movz    nn, n0 __LF                                            \
        movk    nn, n1, lsl #16 __LF                                   \
        movk    nn, n2, lsl #32 __LF                                   \
        movk    nn, n3, lsl #48

// The comb digit for the teeth at bits sh, sh + 4, ..., sh + 4 * (T - 1)
// of the 128-bit hi:lo, with T = 7 teeth (combdigit7) or 8 (combdigit8),
// stored at x0 as the pair (bf,mask), advancing x0. In the window
// w = (hi:lo) >> sh the teeth are bits 0, 4, ..., 4 * (T - 1). They are
// gathered into bits 0, 1, ..., 7 of v by the steps
// v := w AND (1 + 2^4 + 2^8 + ...),
// v := (v OR (v >> 3)) AND (3 + 3 * 2^8 + ...),
// v := (v OR (v >> 6)) AND (15 + 15 * 2^16 + ...) and
// v := v OR (v >> 12), which leave junk only above bit 7. Then
// mask = w_(4*(T-1)) - 1 is all ones iff the top tooth is 0 (a negative
// digit), the entry index is (v XOR mask) mod 2^(T-1) and bf = index + 1.
// Uses x10, x11 and x12.

#define combdigit7(hi,lo,sh)                          \
        extr    x10, hi, lo, sh __LF                  \
        and     x11, x10, #0x1111111111111111 __LF    \
        orr     x11, x11, x11, lsr #3 __LF            \
        and     x11, x11, #0x0303030303030303 __LF    \
        orr     x11, x11, x11, lsr #6 __LF            \
        and     x11, x11, #0x000f000f000f000f __LF    \
        orr     x11, x11, x11, lsr #12 __LF           \
        ubfx    x12, x10, #24, #1 __LF                \
        sub     x12, x12, #1 __LF                     \
        eor     x11, x11, x12 __LF                    \
        and     x11, x11, #63 __LF                    \
        add     x11, x11, #1 __LF                     \
        stp     x11, x12, [x0], #16

#define combdigit8(hi,lo,sh)                          \
        extr    x10, hi, lo, sh __LF                  \
        and     x11, x10, #0x1111111111111111 __LF    \
        orr     x11, x11, x11, lsr #3 __LF            \
        and     x11, x11, #0x0303030303030303 __LF    \
        orr     x11, x11, x11, lsr #6 __LF            \
        and     x11, x11, #0x000f000f000f000f __LF    \
        orr     x11, x11, x11, lsr #12 __LF           \
        ubfx    x12, x10, #28, #1 __LF                \
        sub     x12, x12, #1 __LF                     \
        eor     x11, x11, x12 __LF                    \
        and     x11, x11, #127 __LF                   \
        add     x11, x11, #1 __LF                     \
        stp     x11, x12, [x0], #16

// Store the selected table entry in v0-v3 to the affine point P, with the
// y coordinate negated (p_sm2 - y) if flag is nonzero. In the Montgomery
// domain this is still the negation, and no reduction is needed since y
// is never zero for a table entry. Uses x0, x1, x3, x4 and x6-x9.

#define storeentry(P,flag)                      \
        stp     q0, q1, [P] __LF                \
        stp     q2, q3, [P+32] __LF             \
        ldp     x6, x7, [P+32] __LF             \
        ldp     x8, x9, [P+48] __LF             \
        mov     x0, #0xffffffffffffffff __LF    \
        subs    x0, x0, x6 __LF                 \
        mov     x1, #0xffffffff00000000 __LF    \
        sbcs    x1, x1, x7 __LF                 \
        mov     x3, #0xffffffffffffffff __LF    \
        sbcs    x3, x3, x8 __LF                 \
        mov     x4, #0xfffffffeffffffff __LF    \
        sbc     x4, x4, x9 __LF                 \
        cmp     flag, xzr __LF                  \
        csel    x6, x0, x6, ne __LF             \
        csel    x7, x1, x7, ne __LF             \
        csel    x8, x3, x8, ne __LF             \
        csel    x9, x4, x9, ne __LF             \
        stp     x6, x7, [P+32] __LF             \
        stp     x8, x9, [P+48]

// Set up the scan state for selecting entry bf - 1 inside the next mixed
// addition from the next (bf,mask) pair: v24 = (bf,bf), v23 = v25 = (1,1)
// and the mask in negmask. The caller sets rowptr to the table row.

#define scansetup                                    \
        ldp     x1, negmask, [digitptr], #16 __LF    \
        dup     v24.2d, x1 __LF                      \
        mov     v23.16b, v25.16b

S2N_BN_SYMBOL(sm2_montjscalarmulbase):
        CFI_START

        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_PUSH2(x25,x26)
        CFI_PUSH2(x27,x28)
        CFI_PUSH2(x29,x30)
        CFI_DEC_SP(NSPACE)

// Preserve the "res" input argument

        mov     res, x0

// Load the input scalar and reduce it mod n_sm2, i.e. conditionally
// subtract n_sm2, which is enough since 2^256 < 2 * n_sm2, giving k in
// x2..x5. The third word of n_sm2 is all ones, so subtracting it with
// borrow is the same as adding zero with carry.

        ldp     x2, x3, [x1]
        movbig(x10, #0x53bb, #0xf409, #0x39d5, #0x4123)
        ldp     x4, x5, [x1, #16]
        movbig(x11, #0x7203, #0xdf6b, #0x21c6, #0x052b)
        mov     x13, #0xfffffffeffffffff

        subs    x6, x2, x10
        sbcs    x7, x3, x11
        adcs    x8, x4, xzr
        sbcs    x9, x5, x13

        csel    x2, x2, x6, cc
        csel    x3, x3, x7, cc
        csel    x4, x4, x8, cc
        csel    x5, x5, x9, cc

// Fold the scalar: x6..x9 = n_sm2 - k, and wasfolded = 1 iff
// k > (n_sm2 - 1) / 2, as the borrow of (n_sm2 - 1) / 2 - k, under which
// (with the same flags) k := n_sm2 - k. Now k <= (n_sm2 - 1) / 2 < 2^255.

        mov     x12, #0xffffffffffffffff
        subs    x6, x10, x2
        sbcs    x7, x11, x3
        sbcs    x8, x12, x4
        sbc     x9, x13, x5

        movbig(x10, #0xa9dd, #0xfa04, #0x9cea, #0xa091)
        movbig(x11, #0xb901, #0xefb5, #0x90e3, #0x0295)
        mov     x13, #0x7fffffff7fffffff
        cmp     x10, x2
        sbcs    xzr, x11, x3
        sbcs    xzr, x12, x4
        sbcs    xzr, x13, x5
        cset    wasfolded, cc
        csel    x2, x6, x2, cc
        csel    x3, x7, x3, cc
        csel    x4, x8, x4, cc
        csel    x5, x9, x5, cc

// Force k odd: waseven = 1 - k mod 2, and the comb is for k' = k OR 1; G
// is subtracted at the end if waseven. Encode k' as
// sum_{p=0}^{255} (2 * u_p - 1) * 2^p with
// u = (k' - 1) / 2 + 2^255 = floor(k / 2) + 2^255, which is put in x2..x5
// (as k < 2^255, floor(k / 2) < 2^254, so adding 2^255 just sets the top
// bit).

        and     waseven, x2, #1
        eor     waseven, waseven, #1
        extr    x2, x3, x2, #1
        extr    x3, x4, x3, #1
        extr    x4, x5, x4, #1
        lsr     x5, x5, #1
        orr     x5, x5, #0x8000000000000000

// Compute the 36 comb digits as (bf,mask) pairs in the digits array, in
// the order of use: for each round i = 3, 2, 1, 0, the top block m = 8 (8
// teeth) and then the blocks m = 7, 6, ..., 0 (7 teeth). The teeth of
// block m in round i are bits b, b + 4, ... of u with b = 28 * m + i,
// read from words b div 64 and b div 64 + 1 of u (zero beyond the top
// word) shifted right by b mod 64. A dummy pair (1,0) follows, for the
// scan done in the last addition, whose result is not used.

        add     x0, digits

// Round i = 3: the top block, then blocks 7, 6, ..., 0

        combdigit8(xzr,x5,#35)
        combdigit7(xzr,x5,#7)
        combdigit7(x5,x4,#43)
        combdigit7(x5,x4,#15)
        combdigit7(x4,x3,#51)
        combdigit7(x4,x3,#23)
        combdigit7(x3,x2,#59)
        combdigit7(x3,x2,#31)
        combdigit7(x3,x2,#3)

// Round i = 2: the top block, then blocks 7, 6, ..., 0

        combdigit8(xzr,x5,#34)
        combdigit7(xzr,x5,#6)
        combdigit7(x5,x4,#42)
        combdigit7(x5,x4,#14)
        combdigit7(x4,x3,#50)
        combdigit7(x4,x3,#22)
        combdigit7(x3,x2,#58)
        combdigit7(x3,x2,#30)
        combdigit7(x3,x2,#2)

// Round i = 1: the top block, then blocks 7, 6, ..., 0

        combdigit8(xzr,x5,#33)
        combdigit7(xzr,x5,#5)
        combdigit7(x5,x4,#41)
        combdigit7(x5,x4,#13)
        combdigit7(x4,x3,#49)
        combdigit7(x4,x3,#21)
        combdigit7(x3,x2,#57)
        combdigit7(x3,x2,#29)
        combdigit7(x3,x2,#1)

// Round i = 0: the top block, then blocks 7, 6, ..., 0

        combdigit8(xzr,x5,#32)
        combdigit7(xzr,x5,#4)
        combdigit7(x5,x4,#40)
        combdigit7(x5,x4,#12)
        combdigit7(x4,x3,#48)
        combdigit7(x4,x3,#20)
        combdigit7(x3,x2,#56)
        combdigit7(x3,x2,#28)
        combdigit7(x3,x2,#0)

        mov     x11, #1
        stp     x11, xzr, [x0]

// Point at the table and the digits, and set up the constant v25 = (1,1)
// for the scans

#if defined(__ELF__)
        adrp    tab, S2N_BN_SYMBOL(sm2_montjscalarmulbase_table)
        add     tab, tab, :lo12:S2N_BN_SYMBOL(sm2_montjscalarmulbase_table)
#else
        adrp    tab, S2N_BN_SYMBOL(sm2_montjscalarmulbase_table)@PAGE
        add     tab, tab, S2N_BN_SYMBOL(sm2_montjscalarmulbase_table)@PAGEOFF
#endif
        add     digitptr, digits
        mov     x0, #1
        dup     v25.2d, x0

// First lookup, from the top row for i = 3, by a scan loop as in other
// s2n-bignum code: entry e (e = 0..127) is taken iff bf > e, so the last
// one taken is entry bf - 1. The lanes of v23 hold e, those of v24 hold
// bf and those of v25 hold 1. The entry, with y negated if the mask is
// nonzero, is the initial accumulator, with z = 1, whose Montgomery form
// is 2^256 mod p_sm2 = 2^256 - p_sm2.

        ldp     x1, x2, [digitptr], #16
        mov     x0, tab
        dup     v24.2d, x1
        movi    v23.16b, #0
        movi    v0.16b, #0
        movi    v1.16b, #0
        movi    v2.16b, #0
        movi    v3.16b, #0
        mov     x3, #128

Lsm2_montjscalarmulbase_scantop:
        cmhi    v22.2d, v24.2d, v23.2d
        add     v23.2d, v23.2d, v25.2d
        ldp     q16, q17, [x0]
        ldp     q18, q19, [x0, #32]
        add     x0, x0, #64
        bit     v0.16b, v16.16b, v22.16b
        bit     v1.16b, v17.16b, v22.16b
        bit     v2.16b, v18.16b, v22.16b
        bit     v3.16b, v19.16b, v22.16b
        subs    x3, x3, #1
        bne     Lsm2_montjscalarmulbase_scantop

        storeentry(acc,x2)
        mov     x0, #1
        mov     x1, #0x00000000ffffffff
        stp     x0, x1, [acc+64]
        mov     x1, #0x0000000100000000
        stp     xzr, x1, [acc+80]

// Second lookup, from row 7 for i = 3, by the same kind of scan loop,
// into tabent

        ldp     x1, x2, [digitptr], #16
        add     x0, tab, #8192
        dup     v24.2d, x1
        movi    v23.16b, #0
        movi    v0.16b, #0
        movi    v1.16b, #0
        movi    v2.16b, #0
        movi    v3.16b, #0
        mov     x3, #64

Lsm2_montjscalarmulbase_scanrow7:
        cmhi    v22.2d, v24.2d, v23.2d
        add     v23.2d, v23.2d, v25.2d
        ldp     q16, q17, [x0]
        ldp     q18, q19, [x0, #32]
        add     x0, x0, #64
        bit     v0.16b, v16.16b, v22.16b
        bit     v1.16b, v17.16b, v22.16b
        bit     v2.16b, v18.16b, v22.16b
        bit     v3.16b, v19.16b, v22.16b
        subs    x3, x3, #1
        bne     Lsm2_montjscalarmulbase_scanrow7

        storeentry(tabent,x2)

// Main loop for i = 3, 2, 1, 0, with outercount = i + 1. Each iteration
// doubles the accumulator and adds the top row entry and then the entries
// for rows 7, 6, ..., 0, but the first starts with the rows, as the top
// row entry already gave the accumulator. From now on each lookup is
// scanned inside the previous mixed addition: on the call v24 = (bf,bf),
// v23 = v25 = (1,1) and rowptr = the table row, and the entry comes back
// in v0-v3 while negmask holds its mask. The mixed additions here write
// their result over their first input, the accumulator. At the loop head,
// v0-v3 and negmask hold the top row entry for i.

        add     rowptr, tab, #8192
        mov     outercount, #4
        b       Lsm2_montjscalarmulbase_innerstart

Lsm2_montjscalarmulbase_outerloop:

// Double, then add the top row entry for i while selecting the entry for
// row 7

        storeentry(tabent,negmask)
        add     x0, acc
        add     x1, acc
        CFI_BL(Lsm2_montjscalarmulbase_sm2_montjdouble)

        add     rowptr, tab, #8192
        scansetup
        add     x0, acc
        add     x1, acc
        add     x2, tabent
        CFI_BL(Lsm2_montjscalarmulbase_sm2_montjmixadd_scan64)
        storeentry(tabent,negmask)

// Add the entries for rows 7, 6, ..., 1, while selecting those for rows
// 6, 5, ..., 0 (each row follows the previous one in the table)

Lsm2_montjscalarmulbase_innerstart:
        mov     innercount, #7

Lsm2_montjscalarmulbase_innerloop:
        add     rowptr, rowptr, #4096
        scansetup
        add     x0, acc
        add     x1, acc
        add     x2, tabent
        CFI_BL(Lsm2_montjscalarmulbase_sm2_montjmixadd_scan64)
        storeentry(tabent,negmask)
        subs    innercount, innercount, #1
        bne     Lsm2_montjscalarmulbase_innerloop

// Add the entry for row 0, while selecting the top row entry for the next
// i (scanning 128 entries). After the last row 0 entry it uses the dummy
// pair (1,0) and its result is not used.

        mov     rowptr, tab
        scansetup
        add     x0, acc
        add     x1, acc
        add     x2, tabent
        CFI_BL(Lsm2_montjscalarmulbase_sm2_montjmixadd_scan128)

        subs    outercount, outercount, #1
        bne     Lsm2_montjscalarmulbase_outerloop

// Subtract G: fixup = acc + (-G), with a dummy scan (bf = 1, of the top
// row) whose result is not used. The accumulator is k' * G with k' odd
// and 1 <= k' < 2^255, so this is not a doubling. If k' = 1 the sum is
// the point at infinity (z = 0); it is the result only when the scalar
// was 0 mod n_sm2 (then k = 0, so waseven). -G is just after the table.

        mov     v24.16b, v25.16b
        mov     v23.16b, v25.16b
        mov     rowptr, tab
        add     x0, fixup
        add     x1, acc
        add     x2, tab, #40960
        CFI_BL(Lsm2_montjscalarmulbase_sm2_montjmixadd_scan64)

// The result is fixup if waseven, else acc; write its x and z coordinates
// to the output

        cmp     waseven, xzr
        ldp     x0, x1, [acc]
        ldp     x2, x3, [fixup]
        csel    x0, x2, x0, ne
        csel    x1, x3, x1, ne
        stp     x0, x1, [res]
        ldp     x0, x1, [acc+16]
        ldp     x2, x3, [fixup+16]
        csel    x0, x2, x0, ne
        csel    x1, x3, x1, ne
        stp     x0, x1, [res, #16]
        ldp     x0, x1, [acc+64]
        ldp     x2, x3, [fixup+64]
        csel    x0, x2, x0, ne
        csel    x1, x3, x1, ne
        stp     x0, x1, [res, #64]
        ldp     x0, x1, [acc+80]
        ldp     x2, x3, [fixup+80]
        csel    x0, x2, x0, ne
        csel    x1, x3, x1, ne
        stp     x0, x1, [res, #80]

// Its y coordinate, negated (p_sm2 - y) if wasfolded, in which case the
// result is not the point at infinity, so y is nonzero (and p_sm2 - y is
// the Montgomery form of the negation)

        ldp     x4, x5, [acc+32]
        ldp     x6, x7, [acc+48]
        ldp     x8, x9, [fixup+32]
        ldp     x10, x11, [fixup+48]
        csel    x4, x8, x4, ne
        csel    x5, x9, x5, ne
        csel    x6, x10, x6, ne
        csel    x7, x11, x7, ne

        mov     x8, #0xffffffffffffffff
        subs    x8, x8, x4
        mov     x9, #0xffffffff00000000
        sbcs    x9, x9, x5
        mov     x10, #0xffffffffffffffff
        sbcs    x10, x10, x6
        mov     x11, #0xfffffffeffffffff
        sbc     x11, x11, x7
        cmp     wasfolded, xzr
        csel    x4, x8, x4, ne
        csel    x5, x9, x5, ne
        csel    x6, x10, x6, ne
        csel    x7, x11, x7, ne
        stp     x4, x5, [res, #32]
        stp     x6, x7, [res, #48]

// Restore stack and registers and return

        CFI_INC_SP(NSPACE)
        CFI_POP2(x29,x30)
        CFI_POP2(x27,x28)
        CFI_POP2(x25,x26)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(sm2_montjscalarmulbase)

// Local copy of sm2_montjmixadd, with the selection of entry bf - 1 of
// the 64-entry table row at rowptr = x28 into v0-v3 (if v24 = (bf,bf)
// with 1 <= bf <= 64 and v23 = v25 = (1,1)) interleaved with it. Entry 0
// is loaded into v0-v3, and then for each entry E = 1, ..., 63
// (v23 = (E,E)), its 4 chunks are loaded into v16-v19, then
// v22 := (v24 > v23) by cmhi and v23 is incremented, then bit puts
// v16-v19 into v0-v3 where v22 is all ones, so entry E replaces v0-v3 iff
// bf > E and the last entry taken is bf - 1. The scan instructions write
// only v0-v3 and v16-v23, read only x28, v23-v25 and the table row, and
// change no flags, and the mixed addition uses no vector registers and
// not x28. The 634 scan instructions are spread evenly over the 1894
// instructions of the mixed addition after its argument moves: the k-th
// one (k = 0, 1, ...) follows the floor(k * 1894 / 634)-th of them,
// counting from 0. The other instructions are exactly those of
// sm2_montjmixadd, in the same order. Its output may be the same as
// either input, as it writes its output only at the end.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmulbase_sm2_montjmixadd_scan64)

Lsm2_montjscalarmulbase_sm2_montjmixadd_scan64:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_DEC_SP(192)
        mov     x17, x0
        mov     x19, x1
        mov     x20, x2
        ldp     x2, x3, [x19, #64]
        ldr     q0, [x28]
        ldp     x4, x5, [x19, #80]
        umull   x15, w2, w2
        ldr     q1, [x28, #16]
        lsr     x11, x2, #32
        umull   x16, w11, w11
        umull   x11, w2, w11
        ldr     q2, [x28, #32]
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        adc     x16, x16, x11
        ldr     q3, [x28, #48]
        umull   x0, w3, w3
        lsr     x11, x3, #32
        umull   x1, w11, w11
        ldr     q16, [x28, #64]
        umull   x11, w3, w11
        mul     x12, x2, x3
        umulh   x13, x2, x3
        ldr     q17, [x28, #80]
        adds    x0, x0, x11, lsl #33
        lsr     x11, x11, #31
        adc     x1, x1, x11
        ldr     q18, [x28, #96]
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        ldr     q19, [x28, #112]
        adds    x16, x16, x12
        adcs    x0, x0, x13
        adc     x1, x1, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        subs    x14, x12, x15
        add     v23.2d, v23.2d, v25.2d
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        sbcs    x0, x0, x13
        bit     v0.16b, v16.16b, v22.16b
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        bit     v1.16b, v17.16b, v22.16b
        lsr     x11, x16, #32
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        bit     v2.16b, v18.16b, v22.16b
        subs    x0, x0, x14
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        bit     v3.16b, v19.16b, v22.16b
        sbc     x16, x16, x11
        mul     x6, x2, x4
        mul     x14, x3, x5
        ldr     q16, [x28, #128]
        umulh   x8, x2, x4
        subs    x10, x2, x3
        cneg    x10, x10, lo
        ldr     q17, [x28, #144]
        csetm   x13, lo
        subs    x12, x5, x4
        cneg    x12, x12, lo
        ldr     q18, [x28, #160]
        mul     x11, x10, x12
        umulh   x12, x10, x12
        cinv    x13, x13, lo
        ldr     q19, [x28, #176]
        eor     x11, x11, x13
        eor     x12, x12, x13
        adds    x7, x6, x8
        cmhi    v22.2d, v24.2d, v23.2d
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        adds    x7, x7, x14
        add     v23.2d, v23.2d, v25.2d
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        adds    x8, x8, x14
        bit     v0.16b, v16.16b, v22.16b
        adc     x9, x9, xzr
        cmn     x13, #1
        adcs    x7, x7, x11
        bit     v1.16b, v17.16b, v22.16b
        adcs    x8, x8, x12
        adc     x9, x9, x13
        adds    x6, x6, x6
        bit     v2.16b, v18.16b, v22.16b
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        adcs    x9, x9, x9
        bit     v3.16b, v19.16b, v22.16b
        adc     x10, xzr, xzr
        adds    x6, x6, x0
        adcs    x7, x7, x1
        ldr     q16, [x28, #192]
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        adc     x10, x10, xzr
        ldr     q17, [x28, #208]
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        subs    x14, x12, x6
        ldr     q18, [x28, #224]
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        sbcs    x8, x8, x13
        ldr     q19, [x28, #240]
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        adds    x10, x10, x14
        cmhi    v22.2d, v24.2d, v23.2d
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        lsr     x11, x7, #32
        add     v23.2d, v23.2d, v25.2d
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        subs    x8, x8, x14
        bit     v0.16b, v16.16b, v22.16b
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        sbc     x14, x7, x11
        bit     v1.16b, v17.16b, v22.16b
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        mul     x11, x4, x4
        bit     v2.16b, v18.16b, v22.16b
        adds    x8, x8, x11
        mul     x12, x5, x5
        umulh   x11, x4, x4
        bit     v3.16b, v19.16b, v22.16b
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        umulh   x12, x5, x5
        ldr     q16, [x28, #256]
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        mul     x11, x4, x5
        ldr     q17, [x28, #272]
        umulh   x12, x4, x5
        adds    x11, x11, x11
        adcs    x12, x12, x12
        ldr     q18, [x28, #288]
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        adcs    x10, x10, x12
        ldr     q19, [x28, #304]
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        mov     x11, #-4294967296
        cmhi    v22.2d, v24.2d, v23.2d
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        mov     x13, #-4294967297
        add     v23.2d, v23.2d, v25.2d
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        sbcs    xzr, x7, xzr
        bit     v0.16b, v16.16b, v22.16b
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        csel    x10, x12, x10, hs
        bit     v1.16b, v17.16b, v22.16b
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp]
        stp     x10, x6, [sp, #16]
        bit     v2.16b, v18.16b, v22.16b
        ldp     x3, x4, [x19, #64]
        ldp     x5, x6, [x19, #80]
        ldp     x7, x8, [x20, #32]
        bit     v3.16b, v19.16b, v22.16b
        ldp     x9, x10, [x20, #48]
        mul     x11, x3, x7
        mul     x13, x4, x8
        ldr     q16, [x28, #320]
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        ldr     q17, [x28, #336]
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        ldr     q18, [x28, #352]
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        ldr     q19, [x28, #368]
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cmhi    v22.2d, v24.2d, v23.2d
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        add     v23.2d, v23.2d, v25.2d
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        bit     v0.16b, v16.16b, v22.16b
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        bit     v1.16b, v17.16b, v22.16b
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        bit     v2.16b, v18.16b, v22.16b
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        bit     v3.16b, v19.16b, v22.16b
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        ldr     q16, [x28, #384]
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        ldr     q17, [x28, #400]
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        ldr     q18, [x28, #416]
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #32]
        ldr     q19, [x28, #432]
        stp     x11, x12, [sp, #48]
        mul     x11, x5, x9
        mul     x13, x6, x10
        cmhi    v22.2d, v24.2d, v23.2d
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        add     v23.2d, v23.2d, v25.2d
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        bit     v0.16b, v16.16b, v22.16b
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        bit     v1.16b, v17.16b, v22.16b
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        bit     v2.16b, v18.16b, v22.16b
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        bit     v3.16b, v19.16b, v22.16b
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        ldr     q16, [x28, #448]
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        ldr     q17, [x28, #464]
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ldr     q18, [x28, #480]
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        ldr     q19, [x28, #496]
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        add     v23.2d, v23.2d, v25.2d
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        bit     v0.16b, v16.16b, v22.16b
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        bit     v1.16b, v17.16b, v22.16b
        ldp     x15, x1, [sp, #32]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        bit     v2.16b, v18.16b, v22.16b
        ldp     x5, x9, [sp, #48]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        bit     v3.16b, v19.16b, v22.16b
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        ldr     q16, [x28, #512]
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        ldr     q17, [x28, #528]
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        ldr     q18, [x28, #544]
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        ldr     q19, [x28, #560]
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cmhi    v22.2d, v24.2d, v23.2d
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        add     v23.2d, v23.2d, v25.2d
        cinv    x4, x4, lo
        eor     x16, x16, x4
        bit     v0.16b, v16.16b, v22.16b
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        bit     v1.16b, v17.16b, v22.16b
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        bit     v2.16b, v18.16b, v22.16b
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        bit     v3.16b, v19.16b, v22.16b
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        ldr     q16, [x28, #576]
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        ldr     q17, [x28, #592]
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        ldr     q18, [x28, #608]
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        ldr     q19, [x28, #624]
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        cmhi    v22.2d, v24.2d, v23.2d
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        add     v23.2d, v23.2d, v25.2d
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        bit     v0.16b, v16.16b, v22.16b
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        bit     v1.16b, v17.16b, v22.16b
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        bit     v2.16b, v18.16b, v22.16b
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        bit     v3.16b, v19.16b, v22.16b
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        ldr     q16, [x28, #640]
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        ldr     q17, [x28, #656]
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        ldr     q18, [x28, #672]
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        ldr     q19, [x28, #688]
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        cmhi    v22.2d, v24.2d, v23.2d
        adc     x4, x4, x15
        stp     x13, x14, [sp, #32]
        stp     x3, x4, [sp, #48]
        add     v23.2d, v23.2d, v25.2d
        ldp     x3, x4, [sp]
        ldp     x5, x6, [sp, #16]
        ldp     x7, x8, [x20]
        bit     v0.16b, v16.16b, v22.16b
        ldp     x9, x10, [x20, #16]
        mul     x11, x3, x7
        mul     x13, x4, x8
        bit     v1.16b, v17.16b, v22.16b
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        bit     v2.16b, v18.16b, v22.16b
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        bit     v3.16b, v19.16b, v22.16b
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        ldr     q16, [x28, #704]
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        ldr     q17, [x28, #720]
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        ldr     q18, [x28, #736]
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        ldr     q19, [x28, #752]
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        cmhi    v22.2d, v24.2d, v23.2d
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        add     v23.2d, v23.2d, v25.2d
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        bit     v0.16b, v16.16b, v22.16b
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        bit     v1.16b, v17.16b, v22.16b
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        bit     v2.16b, v18.16b, v22.16b
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        bit     v3.16b, v19.16b, v22.16b
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #64]
        ldr     q16, [x28, #768]
        stp     x11, x12, [sp, #80]
        mul     x11, x5, x9
        mul     x13, x6, x10
        ldr     q17, [x28, #784]
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        ldr     q18, [x28, #800]
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        ldr     q19, [x28, #816]
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cmhi    v22.2d, v24.2d, v23.2d
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        add     v23.2d, v23.2d, v25.2d
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        bit     v0.16b, v16.16b, v22.16b
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        bit     v1.16b, v17.16b, v22.16b
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        bit     v2.16b, v18.16b, v22.16b
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        bit     v3.16b, v19.16b, v22.16b
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        ldr     q16, [x28, #832]
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        ldr     q17, [x28, #848]
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        ldr     q18, [x28, #864]
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        ldr     q19, [x28, #880]
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        cmhi    v22.2d, v24.2d, v23.2d
        ldp     x15, x1, [sp, #64]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        add     v23.2d, v23.2d, v25.2d
        ldp     x5, x9, [sp, #80]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        bit     v0.16b, v16.16b, v22.16b
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        bit     v1.16b, v17.16b, v22.16b
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        bit     v2.16b, v18.16b, v22.16b
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        bit     v3.16b, v19.16b, v22.16b
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        ldr     q16, [x28, #896]
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        ldr     q17, [x28, #912]
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        ldr     q18, [x28, #928]
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        ldr     q19, [x28, #944]
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        cmhi    v22.2d, v24.2d, v23.2d
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        add     v23.2d, v23.2d, v25.2d
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        bit     v0.16b, v16.16b, v22.16b
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        bit     v1.16b, v17.16b, v22.16b
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        bit     v2.16b, v18.16b, v22.16b
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        bit     v3.16b, v19.16b, v22.16b
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        ldr     q16, [x28, #960]
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        ldr     q17, [x28, #976]
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        ldr     q18, [x28, #992]
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        ldr     q19, [x28, #1008]
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        add     v23.2d, v23.2d, v25.2d
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        bit     v0.16b, v16.16b, v22.16b
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        bit     v1.16b, v17.16b, v22.16b
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        bit     v2.16b, v18.16b, v22.16b
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        bit     v3.16b, v19.16b, v22.16b
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        ldr     q16, [x28, #1024]
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        ldr     q17, [x28, #1040]
        stp     x13, x14, [sp, #64]
        stp     x3, x4, [sp, #80]
        ldp     x3, x4, [sp]
        ldr     q18, [x28, #1056]
        ldp     x5, x6, [sp, #16]
        ldp     x7, x8, [sp, #32]
        ldp     x9, x10, [sp, #48]
        ldr     q19, [x28, #1072]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        cmhi    v22.2d, v24.2d, v23.2d
        adds    x16, x11, x13
        umulh   x14, x4, x8
        add     v23.2d, v23.2d, v25.2d
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        bit     v0.16b, v16.16b, v22.16b
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        bit     v1.16b, v17.16b, v22.16b
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        bit     v2.16b, v18.16b, v22.16b
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        bit     v3.16b, v19.16b, v22.16b
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        ldr     q16, [x28, #1088]
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        ldr     q17, [x28, #1104]
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        ldr     q18, [x28, #1120]
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        ldr     q19, [x28, #1136]
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        cmhi    v22.2d, v24.2d, v23.2d
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        add     v23.2d, v23.2d, v25.2d
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        bit     v0.16b, v16.16b, v22.16b
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #32]
        bit     v1.16b, v17.16b, v22.16b
        stp     x11, x12, [sp, #48]
        mul     x11, x5, x9
        mul     x13, x6, x10
        bit     v2.16b, v18.16b, v22.16b
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        bit     v3.16b, v19.16b, v22.16b
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        ldr     q16, [x28, #1152]
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        ldr     q17, [x28, #1168]
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        ldr     q18, [x28, #1184]
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        ldr     q19, [x28, #1200]
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmhi    v22.2d, v24.2d, v23.2d
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        add     v23.2d, v23.2d, v25.2d
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        bit     v0.16b, v16.16b, v22.16b
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        bit     v1.16b, v17.16b, v22.16b
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        bit     v2.16b, v18.16b, v22.16b
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        bit     v3.16b, v19.16b, v22.16b
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        ldr     q16, [x28, #1216]
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldr     q17, [x28, #1232]
        ldp     x15, x1, [sp, #32]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldr     q18, [x28, #1248]
        ldp     x5, x9, [sp, #48]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        ldr     q19, [x28, #1264]
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        cmhi    v22.2d, v24.2d, v23.2d
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        add     v23.2d, v23.2d, v25.2d
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        bit     v0.16b, v16.16b, v22.16b
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        bit     v1.16b, v17.16b, v22.16b
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        bit     v2.16b, v18.16b, v22.16b
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        bit     v3.16b, v19.16b, v22.16b
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        ldr     q16, [x28, #1280]
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        ldr     q17, [x28, #1296]
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        ldr     q18, [x28, #1312]
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        ldr     q19, [x28, #1328]
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        add     v23.2d, v23.2d, v25.2d
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        bit     v0.16b, v16.16b, v22.16b
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        bit     v1.16b, v17.16b, v22.16b
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        bit     v2.16b, v18.16b, v22.16b
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        bit     v3.16b, v19.16b, v22.16b
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        ldr     q16, [x28, #1344]
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        ldr     q17, [x28, #1360]
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        ldr     q18, [x28, #1376]
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        ldr     q19, [x28, #1392]
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        cmhi    v22.2d, v24.2d, v23.2d
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        add     v23.2d, v23.2d, v25.2d
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        bit     v0.16b, v16.16b, v22.16b
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        bit     v1.16b, v17.16b, v22.16b
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        bit     v2.16b, v18.16b, v22.16b
        stp     x13, x14, [sp, #32]
        stp     x3, x4, [sp, #48]
        ldp     x5, x6, [sp, #64]
        bit     v3.16b, v19.16b, v22.16b
        ldp     x4, x3, [x19]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldr     q16, [x28, #1408]
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [x19, #16]
        sbcs    x7, x7, x4
        ldr     q17, [x28, #1424]
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        ldr     q18, [x28, #1440]
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        ldr     q19, [x28, #1456]
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #160]
        cmhi    v22.2d, v24.2d, v23.2d
        stp     x7, x8, [sp, #176]
        ldp     x5, x6, [sp, #32]
        ldp     x4, x3, [x19, #32]
        add     v23.2d, v23.2d, v25.2d
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #48]
        bit     v0.16b, v16.16b, v22.16b
        ldp     x4, x3, [x19, #48]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        bit     v1.16b, v17.16b, v22.16b
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        bit     v2.16b, v18.16b, v22.16b
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        bit     v3.16b, v19.16b, v22.16b
        adc     x8, x8, x4
        stp     x5, x6, [sp, #32]
        stp     x7, x8, [sp, #48]
        ldr     q16, [x28, #1472]
        ldp     x2, x3, [sp, #160]
        ldp     x4, x5, [sp, #176]
        umull   x15, w2, w2
        ldr     q17, [x28, #1488]
        lsr     x11, x2, #32
        umull   x16, w11, w11
        umull   x11, w2, w11
        ldr     q18, [x28, #1504]
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        adc     x16, x16, x11
        ldr     q19, [x28, #1520]
        umull   x0, w3, w3
        lsr     x11, x3, #32
        umull   x1, w11, w11
        cmhi    v22.2d, v24.2d, v23.2d
        umull   x11, w3, w11
        mul     x12, x2, x3
        umulh   x13, x2, x3
        add     v23.2d, v23.2d, v25.2d
        adds    x0, x0, x11, lsl #33
        lsr     x11, x11, #31
        adc     x1, x1, x11
        bit     v0.16b, v16.16b, v22.16b
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        bit     v1.16b, v17.16b, v22.16b
        adds    x16, x16, x12
        adcs    x0, x0, x13
        adc     x1, x1, xzr
        bit     v2.16b, v18.16b, v22.16b
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        subs    x14, x12, x15
        bit     v3.16b, v19.16b, v22.16b
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        sbcs    x0, x0, x13
        ldr     q16, [x28, #1536]
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        ldr     q17, [x28, #1552]
        lsr     x11, x16, #32
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        ldr     q18, [x28, #1568]
        subs    x0, x0, x14
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        ldr     q19, [x28, #1584]
        sbc     x16, x16, x11
        mul     x6, x2, x4
        cmhi    v22.2d, v24.2d, v23.2d
        mul     x14, x3, x5
        umulh   x8, x2, x4
        subs    x10, x2, x3
        add     v23.2d, v23.2d, v25.2d
        cneg    x10, x10, lo
        csetm   x13, lo
        subs    x12, x5, x4
        bit     v0.16b, v16.16b, v22.16b
        cneg    x12, x12, lo
        mul     x11, x10, x12
        umulh   x12, x10, x12
        bit     v1.16b, v17.16b, v22.16b
        cinv    x13, x13, lo
        eor     x11, x11, x13
        eor     x12, x12, x13
        bit     v2.16b, v18.16b, v22.16b
        adds    x7, x6, x8
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        bit     v3.16b, v19.16b, v22.16b
        adds    x7, x7, x14
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        ldr     q16, [x28, #1600]
        adds    x8, x8, x14
        adc     x9, x9, xzr
        cmn     x13, #1
        ldr     q17, [x28, #1616]
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        adc     x9, x9, x13
        ldr     q18, [x28, #1632]
        adds    x6, x6, x6
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        ldr     q19, [x28, #1648]
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        adds    x6, x6, x0
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        add     v23.2d, v23.2d, v25.2d
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        bit     v0.16b, v16.16b, v22.16b
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        bit     v1.16b, v17.16b, v22.16b
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        bit     v2.16b, v18.16b, v22.16b
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        bit     v3.16b, v19.16b, v22.16b
        lsr     x11, x7, #32
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        ldr     q16, [x28, #1664]
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        ldr     q17, [x28, #1680]
        sbc     x14, x7, x11
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        ldr     q18, [x28, #1696]
        mul     x11, x4, x4
        adds    x8, x8, x11
        mul     x12, x5, x5
        ldr     q19, [x28, #1712]
        umulh   x11, x4, x4
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        cmhi    v22.2d, v24.2d, v23.2d
        umulh   x12, x5, x5
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        add     v23.2d, v23.2d, v25.2d
        mul     x11, x4, x5
        umulh   x12, x4, x5
        adds    x11, x11, x11
        bit     v0.16b, v16.16b, v22.16b
        adcs    x12, x12, x12
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        bit     v1.16b, v17.16b, v22.16b
        adcs    x10, x10, x12
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        bit     v2.16b, v18.16b, v22.16b
        mov     x11, #-4294967296
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        bit     v3.16b, v19.16b, v22.16b
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        ldr     q16, [x28, #1728]
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        ldr     q17, [x28, #1744]
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp, #96]
        ldr     q18, [x28, #1760]
        stp     x10, x6, [sp, #112]
        ldp     x2, x3, [sp, #32]
        ldp     x4, x5, [sp, #48]
        ldr     q19, [x28, #1776]
        umull   x15, w2, w2
        lsr     x11, x2, #32
        umull   x16, w11, w11
        cmhi    v22.2d, v24.2d, v23.2d
        umull   x11, w2, w11
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        add     v23.2d, v23.2d, v25.2d
        adc     x16, x16, x11
        umull   x0, w3, w3
        lsr     x11, x3, #32
        bit     v0.16b, v16.16b, v22.16b
        umull   x1, w11, w11
        umull   x11, w3, w11
        mul     x12, x2, x3
        bit     v1.16b, v17.16b, v22.16b
        umulh   x13, x2, x3
        adds    x0, x0, x11, lsl #33
        lsr     x11, x11, #31
        bit     v2.16b, v18.16b, v22.16b
        adc     x1, x1, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        bit     v3.16b, v19.16b, v22.16b
        adc     x1, x1, xzr
        adds    x16, x16, x12
        adcs    x0, x0, x13
        ldr     q16, [x28, #1792]
        adc     x1, x1, xzr
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        ldr     q17, [x28, #1808]
        subs    x14, x12, x15
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        ldr     q18, [x28, #1824]
        sbcs    x0, x0, x13
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        ldr     q19, [x28, #1840]
        lsl     x12, x16, #32
        lsr     x11, x16, #32
        subs    x14, x12, x16
        cmhi    v22.2d, v24.2d, v23.2d
        sbc     x13, x11, xzr
        subs    x0, x0, x14
        sbcs    x1, x1, x13
        add     v23.2d, v23.2d, v25.2d
        sbcs    x15, x15, x12
        sbc     x16, x16, x11
        mul     x6, x2, x4
        bit     v0.16b, v16.16b, v22.16b
        mul     x14, x3, x5
        umulh   x8, x2, x4
        subs    x10, x2, x3
        bit     v1.16b, v17.16b, v22.16b
        cneg    x10, x10, lo
        csetm   x13, lo
        subs    x12, x5, x4
        bit     v2.16b, v18.16b, v22.16b
        cneg    x12, x12, lo
        mul     x11, x10, x12
        umulh   x12, x10, x12
        bit     v3.16b, v19.16b, v22.16b
        cinv    x13, x13, lo
        eor     x11, x11, x13
        eor     x12, x12, x13
        ldr     q16, [x28, #1856]
        adds    x7, x6, x8
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        ldr     q17, [x28, #1872]
        adds    x7, x7, x14
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        ldr     q18, [x28, #1888]
        adds    x8, x8, x14
        adc     x9, x9, xzr
        cmn     x13, #1
        ldr     q19, [x28, #1904]
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        adc     x9, x9, x13
        cmhi    v22.2d, v24.2d, v23.2d
        adds    x6, x6, x6
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        add     v23.2d, v23.2d, v25.2d
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        adds    x6, x6, x0
        bit     v0.16b, v16.16b, v22.16b
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        bit     v1.16b, v17.16b, v22.16b
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        bit     v2.16b, v18.16b, v22.16b
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        bit     v3.16b, v19.16b, v22.16b
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        ldr     q16, [x28, #1920]
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        ldr     q17, [x28, #1936]
        lsr     x11, x7, #32
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        ldr     q18, [x28, #1952]
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        ldr     q19, [x28, #1968]
        sbc     x14, x7, x11
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        mul     x11, x4, x4
        adds    x8, x8, x11
        mul     x12, x5, x5
        add     v23.2d, v23.2d, v25.2d
        umulh   x11, x4, x4
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        bit     v0.16b, v16.16b, v22.16b
        umulh   x12, x5, x5
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        bit     v1.16b, v17.16b, v22.16b
        mul     x11, x4, x5
        umulh   x12, x4, x5
        adds    x11, x11, x11
        bit     v2.16b, v18.16b, v22.16b
        adcs    x12, x12, x12
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        bit     v3.16b, v19.16b, v22.16b
        adcs    x10, x10, x12
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        ldr     q16, [x28, #1984]
        mov     x11, #-4294967296
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        ldr     q17, [x28, #2000]
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        ldr     q18, [x28, #2016]
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        ldr     q19, [x28, #2032]
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp]
        cmhi    v22.2d, v24.2d, v23.2d
        stp     x10, x6, [sp, #16]
        ldp     x3, x4, [sp, #96]
        ldp     x5, x6, [sp, #112]
        add     v23.2d, v23.2d, v25.2d
        ldp     x7, x8, [x19]
        ldp     x9, x10, [x19, #16]
        mul     x11, x3, x7
        bit     v0.16b, v16.16b, v22.16b
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        bit     v1.16b, v17.16b, v22.16b
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        bit     v2.16b, v18.16b, v22.16b
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        bit     v3.16b, v19.16b, v22.16b
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        ldr     q16, [x28, #2048]
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        ldr     q17, [x28, #2064]
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        ldr     q18, [x28, #2080]
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        ldr     q19, [x28, #2096]
        adcs    x13, x13, x0
        adc     x14, x14, x1
        cmhi    v22.2d, v24.2d, v23.2d
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        add     v23.2d, v23.2d, v25.2d
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        bit     v0.16b, v16.16b, v22.16b
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        bit     v1.16b, v17.16b, v22.16b
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        bit     v2.16b, v18.16b, v22.16b
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        bit     v3.16b, v19.16b, v22.16b
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #128]
        stp     x11, x12, [sp, #144]
        ldr     q16, [x28, #2112]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        ldr     q17, [x28, #2128]
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        ldr     q18, [x28, #2144]
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        ldr     q19, [x28, #2160]
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        cmhi    v22.2d, v24.2d, v23.2d
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        add     v23.2d, v23.2d, v25.2d
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        bit     v0.16b, v16.16b, v22.16b
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        bit     v1.16b, v17.16b, v22.16b
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        bit     v2.16b, v18.16b, v22.16b
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        bit     v3.16b, v19.16b, v22.16b
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        ldr     q16, [x28, #2176]
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        ldr     q17, [x28, #2192]
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        ldr     q18, [x28, #2208]
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        ldr     q19, [x28, #2224]
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #128]
        cmhi    v22.2d, v24.2d, v23.2d
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #144]
        add     v23.2d, v23.2d, v25.2d
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        bit     v0.16b, v16.16b, v22.16b
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        bit     v1.16b, v17.16b, v22.16b
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        bit     v2.16b, v18.16b, v22.16b
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        bit     v3.16b, v19.16b, v22.16b
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        ldr     q16, [x28, #2240]
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        ldr     q17, [x28, #2256]
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        ldr     q18, [x28, #2272]
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        ldr     q19, [x28, #2288]
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmhi    v22.2d, v24.2d, v23.2d
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        add     v23.2d, v23.2d, v25.2d
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        bit     v0.16b, v16.16b, v22.16b
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        bit     v1.16b, v17.16b, v22.16b
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        bit     v2.16b, v18.16b, v22.16b
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        bit     v3.16b, v19.16b, v22.16b
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        ldr     q16, [x28, #2304]
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        ldr     q17, [x28, #2320]
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        ldr     q18, [x28, #2336]
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        ldr     q19, [x28, #2352]
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        cmhi    v22.2d, v24.2d, v23.2d
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        add     v23.2d, v23.2d, v25.2d
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        bit     v0.16b, v16.16b, v22.16b
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        bit     v1.16b, v17.16b, v22.16b
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        bit     v2.16b, v18.16b, v22.16b
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        bit     v3.16b, v19.16b, v22.16b
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        ldr     q16, [x28, #2368]
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #128]
        ldr     q17, [x28, #2384]
        stp     x3, x4, [sp, #144]
        ldp     x3, x4, [sp, #96]
        ldp     x5, x6, [sp, #112]
        ldr     q18, [x28, #2400]
        ldp     x7, x8, [sp, #64]
        ldp     x9, x10, [sp, #80]
        mul     x11, x3, x7
        ldr     q19, [x28, #2416]
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        cmhi    v22.2d, v24.2d, v23.2d
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        add     v23.2d, v23.2d, v25.2d
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        bit     v0.16b, v16.16b, v22.16b
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        bit     v1.16b, v17.16b, v22.16b
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        bit     v2.16b, v18.16b, v22.16b
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        bit     v3.16b, v19.16b, v22.16b
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        ldr     q16, [x28, #2432]
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        ldr     q17, [x28, #2448]
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        ldr     q18, [x28, #2464]
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        ldr     q19, [x28, #2480]
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        cmhi    v22.2d, v24.2d, v23.2d
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        add     v23.2d, v23.2d, v25.2d
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        bit     v0.16b, v16.16b, v22.16b
        stp     x13, x14, [sp, #64]
        stp     x11, x12, [sp, #80]
        mul     x11, x5, x9
        bit     v1.16b, v17.16b, v22.16b
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        bit     v2.16b, v18.16b, v22.16b
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        bit     v3.16b, v19.16b, v22.16b
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        ldr     q16, [x28, #2496]
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        ldr     q17, [x28, #2512]
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        ldr     q18, [x28, #2528]
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        ldr     q19, [x28, #2544]
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        add     v23.2d, v23.2d, v25.2d
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        bit     v0.16b, v16.16b, v22.16b
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        bit     v1.16b, v17.16b, v22.16b
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        bit     v2.16b, v18.16b, v22.16b
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        bit     v3.16b, v19.16b, v22.16b
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        ldr     q16, [x28, #2560]
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #64]
        adds    x15, x11, x15
        ldr     q17, [x28, #2576]
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #80]
        adcs    x5, x13, x5
        ldr     q18, [x28, #2592]
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        ldr     q19, [x28, #2608]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        cmhi    v22.2d, v24.2d, v23.2d
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        add     v23.2d, v23.2d, v25.2d
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        bit     v0.16b, v16.16b, v22.16b
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        bit     v1.16b, v17.16b, v22.16b
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        bit     v2.16b, v18.16b, v22.16b
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        bit     v3.16b, v19.16b, v22.16b
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        ldr     q16, [x28, #2624]
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        ldr     q17, [x28, #2640]
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        ldr     q18, [x28, #2656]
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        ldr     q19, [x28, #2672]
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        add     v23.2d, v23.2d, v25.2d
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        bit     v0.16b, v16.16b, v22.16b
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        bit     v1.16b, v17.16b, v22.16b
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        bit     v2.16b, v18.16b, v22.16b
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        bit     v3.16b, v19.16b, v22.16b
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        ldr     q16, [x28, #2688]
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        ldr     q17, [x28, #2704]
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        ldr     q18, [x28, #2720]
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        ldr     q19, [x28, #2736]
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        cmhi    v22.2d, v24.2d, v23.2d
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        add     v23.2d, v23.2d, v25.2d
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        bit     v0.16b, v16.16b, v22.16b
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        bit     v1.16b, v17.16b, v22.16b
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #64]
        bit     v2.16b, v18.16b, v22.16b
        stp     x3, x4, [sp, #80]
        ldp     x5, x6, [sp]
        ldp     x4, x3, [sp, #128]
        bit     v3.16b, v19.16b, v22.16b
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #16]
        ldr     q16, [x28, #2752]
        ldp     x4, x3, [sp, #144]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldr     q17, [x28, #2768]
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        ldr     q18, [x28, #2784]
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        ldr     q19, [x28, #2800]
        adc     x8, x8, x4
        stp     x5, x6, [sp]
        stp     x7, x8, [sp, #16]
        cmhi    v22.2d, v24.2d, v23.2d
        ldp     x5, x6, [sp, #64]
        ldp     x4, x3, [sp, #128]
        subs    x5, x5, x4
        add     v23.2d, v23.2d, v25.2d
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [sp, #144]
        bit     v0.16b, v16.16b, v22.16b
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        bit     v1.16b, v17.16b, v22.16b
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        bit     v2.16b, v18.16b, v22.16b
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        bit     v3.16b, v19.16b, v22.16b
        stp     x5, x6, [sp, #96]
        stp     x7, x8, [sp, #112]
        ldp     x3, x4, [sp, #160]
        ldr     q16, [x28, #2816]
        ldp     x5, x6, [sp, #176]
        ldp     x7, x8, [x19, #64]
        ldp     x9, x10, [x19, #80]
        ldr     q17, [x28, #2832]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        ldr     q18, [x28, #2848]
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        ldr     q19, [x28, #2864]
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        add     v23.2d, v23.2d, v25.2d
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        bit     v0.16b, v16.16b, v22.16b
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        bit     v1.16b, v17.16b, v22.16b
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        bit     v2.16b, v18.16b, v22.16b
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        bit     v3.16b, v19.16b, v22.16b
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        ldr     q16, [x28, #2880]
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        ldr     q17, [x28, #2896]
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        ldr     q18, [x28, #2912]
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        ldr     q19, [x28, #2928]
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        cmhi    v22.2d, v24.2d, v23.2d
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #160]
        stp     x11, x12, [sp, #176]
        add     v23.2d, v23.2d, v25.2d
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        bit     v0.16b, v16.16b, v22.16b
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        bit     v1.16b, v17.16b, v22.16b
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        bit     v2.16b, v18.16b, v22.16b
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        bit     v3.16b, v19.16b, v22.16b
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        ldr     q16, [x28, #2944]
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        ldr     q17, [x28, #2960]
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        ldr     q18, [x28, #2976]
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        ldr     q19, [x28, #2992]
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        add     v23.2d, v23.2d, v25.2d
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        bit     v0.16b, v16.16b, v22.16b
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        bit     v1.16b, v17.16b, v22.16b
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        bit     v2.16b, v18.16b, v22.16b
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #160]
        bit     v3.16b, v19.16b, v22.16b
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #176]
        ldr     q16, [x28, #3008]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        ldr     q17, [x28, #3024]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        ldr     q18, [x28, #3040]
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        ldr     q19, [x28, #3056]
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        add     v23.2d, v23.2d, v25.2d
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        bit     v0.16b, v16.16b, v22.16b
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        bit     v1.16b, v17.16b, v22.16b
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        bit     v2.16b, v18.16b, v22.16b
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        bit     v3.16b, v19.16b, v22.16b
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        ldr     q16, [x28, #3072]
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        ldr     q17, [x28, #3088]
        adcs    x13, x13, x5
        eor     x14, x14, x10
        ldr     q18, [x28, #3104]
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        ldr     q19, [x28, #3120]
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        add     v23.2d, v23.2d, v25.2d
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        bit     v0.16b, v16.16b, v22.16b
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        bit     v1.16b, v17.16b, v22.16b
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        bit     v2.16b, v18.16b, v22.16b
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        bit     v3.16b, v19.16b, v22.16b
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        ldr     q16, [x28, #3136]
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        ldr     q17, [x28, #3152]
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        ldr     q18, [x28, #3168]
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        ldr     q19, [x28, #3184]
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        cmhi    v22.2d, v24.2d, v23.2d
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        add     v23.2d, v23.2d, v25.2d
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        bit     v0.16b, v16.16b, v22.16b
        stp     x13, x14, [sp, #160]
        stp     x3, x4, [sp, #176]
        ldp     x5, x6, [sp]
        bit     v1.16b, v17.16b, v22.16b
        ldp     x4, x3, [sp, #64]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        bit     v2.16b, v18.16b, v22.16b
        ldp     x7, x8, [sp, #16]
        ldp     x4, x3, [sp, #80]
        sbcs    x7, x7, x4
        bit     v3.16b, v19.16b, v22.16b
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        ldr     q16, [x28, #3200]
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        ldr     q17, [x28, #3216]
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp]
        ldr     q18, [x28, #3232]
        stp     x7, x8, [sp, #16]
        ldp     x5, x6, [sp, #128]
        ldp     x4, x3, [sp]
        ldr     q19, [x28, #3248]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #144]
        cmhi    v22.2d, v24.2d, v23.2d
        ldp     x4, x3, [sp, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        add     v23.2d, v23.2d, v25.2d
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        bit     v0.16b, v16.16b, v22.16b
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        bit     v1.16b, v17.16b, v22.16b
        adc     x8, x8, x4
        stp     x5, x6, [sp, #128]
        stp     x7, x8, [sp, #144]
        bit     v2.16b, v18.16b, v22.16b
        ldp     x3, x4, [sp, #96]
        ldp     x5, x6, [sp, #112]
        ldp     x7, x8, [x19, #32]
        bit     v3.16b, v19.16b, v22.16b
        ldp     x9, x10, [x19, #48]
        mul     x11, x3, x7
        mul     x13, x4, x8
        ldr     q16, [x28, #3264]
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        ldr     q17, [x28, #3280]
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        ldr     q18, [x28, #3296]
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        ldr     q19, [x28, #3312]
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cmhi    v22.2d, v24.2d, v23.2d
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        add     v23.2d, v23.2d, v25.2d
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        bit     v0.16b, v16.16b, v22.16b
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        bit     v1.16b, v17.16b, v22.16b
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        bit     v2.16b, v18.16b, v22.16b
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        bit     v3.16b, v19.16b, v22.16b
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        ldr     q16, [x28, #3328]
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        ldr     q17, [x28, #3344]
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        ldr     q18, [x28, #3360]
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #96]
        ldr     q19, [x28, #3376]
        stp     x11, x12, [sp, #112]
        mul     x11, x5, x9
        mul     x13, x6, x10
        cmhi    v22.2d, v24.2d, v23.2d
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        add     v23.2d, v23.2d, v25.2d
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        bit     v0.16b, v16.16b, v22.16b
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        bit     v1.16b, v17.16b, v22.16b
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        bit     v2.16b, v18.16b, v22.16b
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        bit     v3.16b, v19.16b, v22.16b
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        ldr     q16, [x28, #3392]
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        ldr     q17, [x28, #3408]
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ldr     q18, [x28, #3424]
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        ldr     q19, [x28, #3440]
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        add     v23.2d, v23.2d, v25.2d
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        bit     v0.16b, v16.16b, v22.16b
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        bit     v1.16b, v17.16b, v22.16b
        ldp     x15, x1, [sp, #96]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        bit     v2.16b, v18.16b, v22.16b
        ldp     x5, x9, [sp, #112]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        bit     v3.16b, v19.16b, v22.16b
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        ldr     q16, [x28, #3456]
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        ldr     q17, [x28, #3472]
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        ldr     q18, [x28, #3488]
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        ldr     q19, [x28, #3504]
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cmhi    v22.2d, v24.2d, v23.2d
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        add     v23.2d, v23.2d, v25.2d
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        bit     v0.16b, v16.16b, v22.16b
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        bit     v1.16b, v17.16b, v22.16b
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        bit     v2.16b, v18.16b, v22.16b
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        bit     v3.16b, v19.16b, v22.16b
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        ldr     q16, [x28, #3520]
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        ldr     q17, [x28, #3536]
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        ldr     q18, [x28, #3552]
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        ldr     q19, [x28, #3568]
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        cmhi    v22.2d, v24.2d, v23.2d
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        add     v23.2d, v23.2d, v25.2d
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        bit     v0.16b, v16.16b, v22.16b
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        bit     v1.16b, v17.16b, v22.16b
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        bit     v2.16b, v18.16b, v22.16b
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        bit     v3.16b, v19.16b, v22.16b
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        ldr     q16, [x28, #3584]
        sub     x16, x15, x2
        adds    x13, x13, x2
        ldr     q17, [x28, #3600]
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        ldr     q18, [x28, #3616]
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        ldr     q19, [x28, #3632]
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        cmhi    v22.2d, v24.2d, v23.2d
        adc     x4, x4, x15
        stp     x13, x14, [sp, #96]
        stp     x3, x4, [sp, #112]
        add     v23.2d, v23.2d, v25.2d
        ldp     x3, x4, [sp, #32]
        ldp     x5, x6, [sp, #48]
        ldp     x7, x8, [sp, #128]
        bit     v0.16b, v16.16b, v22.16b
        ldp     x9, x10, [sp, #144]
        mul     x11, x3, x7
        mul     x13, x4, x8
        bit     v1.16b, v17.16b, v22.16b
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        bit     v2.16b, v18.16b, v22.16b
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        bit     v3.16b, v19.16b, v22.16b
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        ldr     q16, [x28, #3648]
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        ldr     q17, [x28, #3664]
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        ldr     q18, [x28, #3680]
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        ldr     q19, [x28, #3696]
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        cmhi    v22.2d, v24.2d, v23.2d
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        add     v23.2d, v23.2d, v25.2d
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        bit     v0.16b, v16.16b, v22.16b
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        bit     v1.16b, v17.16b, v22.16b
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        bit     v2.16b, v18.16b, v22.16b
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        bit     v3.16b, v19.16b, v22.16b
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #128]
        ldr     q16, [x28, #3712]
        stp     x11, x12, [sp, #144]
        mul     x11, x5, x9
        mul     x13, x6, x10
        ldr     q17, [x28, #3728]
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        ldr     q18, [x28, #3744]
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        ldr     q19, [x28, #3760]
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cmhi    v22.2d, v24.2d, v23.2d
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        add     v23.2d, v23.2d, v25.2d
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        bit     v0.16b, v16.16b, v22.16b
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        bit     v1.16b, v17.16b, v22.16b
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        bit     v2.16b, v18.16b, v22.16b
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        bit     v3.16b, v19.16b, v22.16b
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        ldr     q16, [x28, #3776]
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        ldr     q17, [x28, #3792]
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        ldr     q18, [x28, #3808]
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        ldr     q19, [x28, #3824]
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        cmhi    v22.2d, v24.2d, v23.2d
        ldp     x15, x1, [sp, #128]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        add     v23.2d, v23.2d, v25.2d
        ldp     x5, x9, [sp, #144]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        bit     v0.16b, v16.16b, v22.16b
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        bit     v1.16b, v17.16b, v22.16b
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        bit     v2.16b, v18.16b, v22.16b
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        bit     v3.16b, v19.16b, v22.16b
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        ldr     q16, [x28, #3840]
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        ldr     q17, [x28, #3856]
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        ldr     q18, [x28, #3872]
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        ldr     q19, [x28, #3888]
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        cmhi    v22.2d, v24.2d, v23.2d
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        add     v23.2d, v23.2d, v25.2d
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        bit     v0.16b, v16.16b, v22.16b
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        bit     v1.16b, v17.16b, v22.16b
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        bit     v2.16b, v18.16b, v22.16b
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        bit     v3.16b, v19.16b, v22.16b
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        ldr     q16, [x28, #3904]
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        ldr     q17, [x28, #3920]
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        ldr     q18, [x28, #3936]
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        ldr     q19, [x28, #3952]
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        add     v23.2d, v23.2d, v25.2d
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        bit     v0.16b, v16.16b, v22.16b
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        bit     v1.16b, v17.16b, v22.16b
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        bit     v2.16b, v18.16b, v22.16b
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        bit     v3.16b, v19.16b, v22.16b
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        ldr     q16, [x28, #3968]
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        ldr     q17, [x28, #3984]
        stp     x13, x14, [sp, #128]
        stp     x3, x4, [sp, #144]
        ldp     x5, x6, [sp, #128]
        ldr     q18, [x28, #4000]
        ldp     x4, x3, [sp, #96]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldr     q19, [x28, #4016]
        ldp     x7, x8, [sp, #144]
        ldp     x4, x3, [sp, #112]
        sbcs    x7, x7, x4
        cmhi    v22.2d, v24.2d, v23.2d
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        add     v23.2d, v23.2d, v25.2d
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        bit     v0.16b, v16.16b, v22.16b
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #128]
        bit     v1.16b, v17.16b, v22.16b
        stp     x7, x8, [sp, #144]
        ldp     x0, x1, [x19, #64]
        ldp     x2, x3, [x19, #80]
        bit     v2.16b, v18.16b, v22.16b
        orr     x4, x0, x1
        orr     x5, x2, x3
        orr     x4, x4, x5
        bit     v3.16b, v19.16b, v22.16b
        cmp     x4, xzr
        ldp     x0, x1, [sp]
        ldp     x12, x13, [x20]
        ldr     q16, [x28, #4032]
        csel    x0, x0, x12, ne
        csel    x1, x1, x13, ne
        ldp     x2, x3, [sp, #16]
        ldr     q17, [x28, #4048]
        ldp     x12, x13, [x20, #16]
        csel    x2, x2, x12, ne
        csel    x3, x3, x13, ne
        ldr     q18, [x28, #4064]
        ldp     x4, x5, [sp, #128]
        ldp     x12, x13, [x20, #32]
        csel    x4, x4, x12, ne
        ldr     q19, [x28, #4080]
        csel    x5, x5, x13, ne
        ldp     x6, x7, [sp, #144]
        ldp     x12, x13, [x20, #48]
        cmhi    v22.2d, v24.2d, v23.2d
        csel    x6, x6, x12, ne
        csel    x7, x7, x13, ne
        ldp     x8, x9, [sp, #160]
        add     v23.2d, v23.2d, v25.2d
        mov     x12, #0x0000000000000001
        mov     x13, #0x00000000ffffffff
        csel    x8, x8, x12, ne
        bit     v0.16b, v16.16b, v22.16b
        csel    x9, x9, x13, ne
        ldp     x10, x11, [sp, #176]
        mov     x13, #0x0000000100000000
        bit     v1.16b, v17.16b, v22.16b
        csel    x10, x10, xzr, ne
        csel    x11, x11, x13, ne
        stp     x0, x1, [x17]
        bit     v2.16b, v18.16b, v22.16b
        stp     x2, x3, [x17, #16]
        stp     x4, x5, [x17, #32]
        stp     x6, x7, [x17, #48]
        bit     v3.16b, v19.16b, v22.16b
        stp     x8, x9, [x17, #64]
        stp     x10, x11, [x17, #80]
        CFI_INC_SP(192)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmulbase_sm2_montjmixadd_scan64)

// Local copy of sm2_montjmixadd, with the selection of entry bf - 1 of
// the 128-entry table row at rowptr = x28 into v0-v3 (if v24 = (bf,bf)
// with 1 <= bf <= 128 and v23 = v25 = (1,1)) interleaved with it. Entry 0
// is loaded into v0-v3, and then for each entry E = 1, ..., 127
// (v23 = (E,E)), its 4 chunks are loaded into v16-v19, then
// v22 := (v24 > v23) by cmhi and v23 is incremented, then bit puts
// v16-v19 into v0-v3 where v22 is all ones, so entry E replaces v0-v3 iff
// bf > E and the last entry taken is bf - 1. The scan instructions write
// only v0-v3 and v16-v23, read only x28, v23-v25 and the table row, and
// change no flags, and the mixed addition uses no vector registers and
// not x28. The 1274 scan instructions are spread evenly over the 1894
// instructions of the mixed addition after its argument moves: the k-th
// one (k = 0, 1, ...) follows the floor(k * 1894 / 1274)-th of them,
// counting from 0. The other instructions are exactly those of
// sm2_montjmixadd, in the same order. Its output may be the same as
// either input, as it writes its output only at the end.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmulbase_sm2_montjmixadd_scan128)

Lsm2_montjscalarmulbase_sm2_montjmixadd_scan128:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_DEC_SP(192)
        mov     x17, x0
        mov     x19, x1
        mov     x20, x2
        ldp     x2, x3, [x19, #64]
        ldr     q0, [x28]
        ldp     x4, x5, [x19, #80]
        ldr     q1, [x28, #16]
        umull   x15, w2, w2
        ldr     q2, [x28, #32]
        lsr     x11, x2, #32
        umull   x16, w11, w11
        ldr     q3, [x28, #48]
        umull   x11, w2, w11
        ldr     q16, [x28, #64]
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        ldr     q17, [x28, #80]
        adc     x16, x16, x11
        ldr     q18, [x28, #96]
        umull   x0, w3, w3
        lsr     x11, x3, #32
        ldr     q19, [x28, #112]
        umull   x1, w11, w11
        cmhi    v22.2d, v24.2d, v23.2d
        umull   x11, w3, w11
        mul     x12, x2, x3
        add     v23.2d, v23.2d, v25.2d
        umulh   x13, x2, x3
        bit     v0.16b, v16.16b, v22.16b
        adds    x0, x0, x11, lsl #33
        lsr     x11, x11, #31
        bit     v1.16b, v17.16b, v22.16b
        adc     x1, x1, x11
        bit     v2.16b, v18.16b, v22.16b
        adds    x12, x12, x12
        adcs    x13, x13, x13
        bit     v3.16b, v19.16b, v22.16b
        adc     x1, x1, xzr
        ldr     q16, [x28, #128]
        adds    x16, x16, x12
        adcs    x0, x0, x13
        ldr     q17, [x28, #144]
        adc     x1, x1, xzr
        ldr     q18, [x28, #160]
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        ldr     q19, [x28, #176]
        subs    x14, x12, x15
        cmhi    v22.2d, v24.2d, v23.2d
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        add     v23.2d, v23.2d, v25.2d
        sbcs    x0, x0, x13
        bit     v0.16b, v16.16b, v22.16b
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        bit     v1.16b, v17.16b, v22.16b
        lsl     x12, x16, #32
        bit     v2.16b, v18.16b, v22.16b
        lsr     x11, x16, #32
        subs    x14, x12, x16
        bit     v3.16b, v19.16b, v22.16b
        sbc     x13, x11, xzr
        ldr     q16, [x28, #192]
        subs    x0, x0, x14
        sbcs    x1, x1, x13
        ldr     q17, [x28, #208]
        sbcs    x15, x15, x12
        ldr     q18, [x28, #224]
        sbc     x16, x16, x11
        mul     x6, x2, x4
        ldr     q19, [x28, #240]
        mul     x14, x3, x5
        cmhi    v22.2d, v24.2d, v23.2d
        umulh   x8, x2, x4
        subs    x10, x2, x3
        add     v23.2d, v23.2d, v25.2d
        cneg    x10, x10, lo
        bit     v0.16b, v16.16b, v22.16b
        csetm   x13, lo
        subs    x12, x5, x4
        bit     v1.16b, v17.16b, v22.16b
        cneg    x12, x12, lo
        bit     v2.16b, v18.16b, v22.16b
        mul     x11, x10, x12
        umulh   x12, x10, x12
        bit     v3.16b, v19.16b, v22.16b
        cinv    x13, x13, lo
        ldr     q16, [x28, #256]
        eor     x11, x11, x13
        eor     x12, x12, x13
        ldr     q17, [x28, #272]
        adds    x7, x6, x8
        ldr     q18, [x28, #288]
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        ldr     q19, [x28, #304]
        adds    x7, x7, x14
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x8, x8, x9
        add     v23.2d, v23.2d, v25.2d
        adc     x9, x9, xzr
        adds    x8, x8, x14
        bit     v0.16b, v16.16b, v22.16b
        adc     x9, x9, xzr
        bit     v1.16b, v17.16b, v22.16b
        cmn     x13, #1
        adcs    x7, x7, x11
        bit     v2.16b, v18.16b, v22.16b
        adcs    x8, x8, x12
        bit     v3.16b, v19.16b, v22.16b
        adc     x9, x9, x13
        adds    x6, x6, x6
        ldr     q16, [x28, #320]
        adcs    x7, x7, x7
        ldr     q17, [x28, #336]
        adcs    x8, x8, x8
        adcs    x9, x9, x9
        ldr     q18, [x28, #352]
        adc     x10, xzr, xzr
        ldr     q19, [x28, #368]
        adds    x6, x6, x0
        adcs    x7, x7, x1
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x8, x8, x15
        add     v23.2d, v23.2d, v25.2d
        adcs    x9, x9, x16
        adc     x10, x10, xzr
        bit     v0.16b, v16.16b, v22.16b
        lsl     x12, x6, #32
        bit     v1.16b, v17.16b, v22.16b
        lsr     x11, x6, #32
        subs    x14, x12, x6
        bit     v2.16b, v18.16b, v22.16b
        sbc     x13, x11, xzr
        bit     v3.16b, v19.16b, v22.16b
        subs    x7, x7, x14
        sbcs    x8, x8, x13
        ldr     q16, [x28, #384]
        sbcs    x9, x9, x12
        ldr     q17, [x28, #400]
        sbc     x14, x6, x11
        adds    x10, x10, x14
        ldr     q18, [x28, #416]
        adc     x6, xzr, xzr
        ldr     q19, [x28, #432]
        lsl     x12, x7, #32
        lsr     x11, x7, #32
        cmhi    v22.2d, v24.2d, v23.2d
        subs    x14, x12, x7
        add     v23.2d, v23.2d, v25.2d
        sbc     x13, x11, xzr
        subs    x8, x8, x14
        bit     v0.16b, v16.16b, v22.16b
        sbcs    x9, x9, x13
        bit     v1.16b, v17.16b, v22.16b
        sbcs    x10, x10, x12
        sbc     x14, x7, x11
        bit     v2.16b, v18.16b, v22.16b
        adds    x6, x6, x14
        bit     v3.16b, v19.16b, v22.16b
        adc     x7, xzr, xzr
        mul     x11, x4, x4
        ldr     q16, [x28, #448]
        adds    x8, x8, x11
        ldr     q17, [x28, #464]
        mul     x12, x5, x5
        umulh   x11, x4, x4
        ldr     q18, [x28, #480]
        adcs    x9, x9, x11
        ldr     q19, [x28, #496]
        adcs    x10, x10, x12
        umulh   x12, x5, x5
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x6, x6, x12
        add     v23.2d, v23.2d, v25.2d
        adc     x7, x7, xzr
        mul     x11, x4, x5
        bit     v0.16b, v16.16b, v22.16b
        umulh   x12, x4, x5
        bit     v1.16b, v17.16b, v22.16b
        adds    x11, x11, x11
        adcs    x12, x12, x12
        bit     v2.16b, v18.16b, v22.16b
        adc     x13, xzr, xzr
        bit     v3.16b, v19.16b, v22.16b
        adds    x9, x9, x11
        adcs    x10, x10, x12
        ldr     q16, [x28, #512]
        adcs    x6, x6, x13
        ldr     q17, [x28, #528]
        adcs    x7, x7, xzr
        ldr     q18, [x28, #544]
        mov     x11, #-4294967296
        adds    x5, x8, #1
        ldr     q19, [x28, #560]
        sbcs    x11, x9, x11
        cmhi    v22.2d, v24.2d, v23.2d
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        add     v23.2d, v23.2d, v25.2d
        sbcs    x13, x6, x13
        bit     v0.16b, v16.16b, v22.16b
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        bit     v1.16b, v17.16b, v22.16b
        csel    x9, x11, x9, hs
        bit     v2.16b, v18.16b, v22.16b
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        bit     v3.16b, v19.16b, v22.16b
        stp     x8, x9, [sp]
        ldr     q16, [x28, #576]
        stp     x10, x6, [sp, #16]
        ldp     x3, x4, [x19, #64]
        ldr     q17, [x28, #592]
        ldp     x5, x6, [x19, #80]
        ldr     q18, [x28, #608]
        ldp     x7, x8, [x20, #32]
        ldp     x9, x10, [x20, #48]
        ldr     q19, [x28, #624]
        mul     x11, x3, x7
        cmhi    v22.2d, v24.2d, v23.2d
        mul     x13, x4, x8
        umulh   x12, x3, x7
        add     v23.2d, v23.2d, v25.2d
        adds    x16, x11, x13
        bit     v0.16b, v16.16b, v22.16b
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        bit     v1.16b, v17.16b, v22.16b
        adcs    x14, x14, xzr
        bit     v2.16b, v18.16b, v22.16b
        adds    x12, x12, x16
        adcs    x13, x13, x0
        bit     v3.16b, v19.16b, v22.16b
        adcs    x14, x14, xzr
        ldr     q16, [x28, #640]
        subs    x15, x3, x4
        cneg    x15, x15, lo
        ldr     q17, [x28, #656]
        csetm   x1, lo
        ldr     q18, [x28, #672]
        subs    x0, x8, x7
        cneg    x0, x0, lo
        ldr     q19, [x28, #688]
        mul     x16, x15, x0
        cmhi    v22.2d, v24.2d, v23.2d
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        add     v23.2d, v23.2d, v25.2d
        eor     x16, x16, x1
        bit     v0.16b, v16.16b, v22.16b
        eor     x0, x0, x1
        cmn     x1, #1
        bit     v1.16b, v17.16b, v22.16b
        adcs    x12, x12, x16
        bit     v2.16b, v18.16b, v22.16b
        adcs    x13, x13, x0
        adc     x14, x14, x1
        bit     v3.16b, v19.16b, v22.16b
        lsl     x16, x11, #32
        ldr     q16, [x28, #704]
        lsr     x15, x11, #32
        subs    x1, x16, x11
        ldr     q17, [x28, #720]
        sbc     x0, x15, xzr
        ldr     q18, [x28, #736]
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        ldr     q19, [x28, #752]
        sbcs    x14, x14, x16
        cmhi    v22.2d, v24.2d, v23.2d
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        add     v23.2d, v23.2d, v25.2d
        lsr     x15, x12, #32
        bit     v0.16b, v16.16b, v22.16b
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        bit     v1.16b, v17.16b, v22.16b
        subs    x13, x13, x1
        bit     v2.16b, v18.16b, v22.16b
        sbcs    x14, x14, x0
        bit     v3.16b, v19.16b, v22.16b
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        ldr     q16, [x28, #768]
        stp     x13, x14, [sp, #32]
        ldr     q17, [x28, #784]
        stp     x11, x12, [sp, #48]
        mul     x11, x5, x9
        ldr     q18, [x28, #800]
        mul     x13, x6, x10
        ldr     q19, [x28, #816]
        umulh   x12, x5, x9
        adds    x16, x11, x13
        cmhi    v22.2d, v24.2d, v23.2d
        umulh   x14, x6, x10
        add     v23.2d, v23.2d, v25.2d
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        bit     v0.16b, v16.16b, v22.16b
        adds    x12, x12, x16
        bit     v1.16b, v17.16b, v22.16b
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        bit     v2.16b, v18.16b, v22.16b
        subs    x15, x5, x6
        bit     v3.16b, v19.16b, v22.16b
        cneg    x15, x15, lo
        csetm   x1, lo
        ldr     q16, [x28, #832]
        subs    x0, x10, x9
        ldr     q17, [x28, #848]
        cneg    x0, x0, lo
        mul     x16, x15, x0
        ldr     q18, [x28, #864]
        umulh   x0, x15, x0
        ldr     q19, [x28, #880]
        cinv    x1, x1, lo
        eor     x16, x16, x1
        cmhi    v22.2d, v24.2d, v23.2d
        eor     x0, x0, x1
        add     v23.2d, v23.2d, v25.2d
        cmn     x1, #1
        adcs    x12, x12, x16
        bit     v0.16b, v16.16b, v22.16b
        adcs    x13, x13, x0
        bit     v1.16b, v17.16b, v22.16b
        adc     x14, x14, x1
        subs    x3, x5, x3
        bit     v2.16b, v18.16b, v22.16b
        sbcs    x4, x6, x4
        bit     v3.16b, v19.16b, v22.16b
        ngc     x5, xzr
        cmn     x5, #1
        ldr     q16, [x28, #896]
        eor     x3, x3, x5
        ldr     q17, [x28, #912]
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        ldr     q18, [x28, #928]
        adcs    x4, x4, xzr
        ldr     q19, [x28, #944]
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        cmhi    v22.2d, v24.2d, v23.2d
        ngc     x9, xzr
        add     v23.2d, v23.2d, v25.2d
        cmn     x9, #1
        eor     x7, x7, x9
        bit     v0.16b, v16.16b, v22.16b
        adcs    x7, x7, xzr
        bit     v1.16b, v17.16b, v22.16b
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        bit     v2.16b, v18.16b, v22.16b
        eor     x10, x5, x9
        bit     v3.16b, v19.16b, v22.16b
        ldp     x15, x1, [sp, #32]
        adds    x15, x11, x15
        ldr     q16, [x28, #960]
        adcs    x1, x12, x1
        ldr     q17, [x28, #976]
        ldp     x5, x9, [sp, #48]
        adcs    x5, x13, x5
        ldr     q18, [x28, #992]
        adcs    x9, x14, x9
        ldr     q19, [x28, #1008]
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        cmhi    v22.2d, v24.2d, v23.2d
        mul     x13, x4, x8
        add     v23.2d, v23.2d, v25.2d
        umulh   x12, x3, x7
        bit     v0.16b, v16.16b, v22.16b
        adds    x16, x11, x13
        umulh   x14, x4, x8
        bit     v1.16b, v17.16b, v22.16b
        adcs    x0, x12, x14
        bit     v2.16b, v18.16b, v22.16b
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        bit     v3.16b, v19.16b, v22.16b
        adcs    x13, x13, x0
        ldr     q16, [x28, #1024]
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        ldr     q17, [x28, #1040]
        cneg    x3, x3, lo
        ldr     q18, [x28, #1056]
        csetm   x4, lo
        subs    x0, x8, x7
        ldr     q19, [x28, #1072]
        cneg    x0, x0, lo
        cmhi    v22.2d, v24.2d, v23.2d
        mul     x16, x3, x0
        umulh   x0, x3, x0
        add     v23.2d, v23.2d, v25.2d
        cinv    x4, x4, lo
        bit     v0.16b, v16.16b, v22.16b
        eor     x16, x16, x4
        eor     x0, x0, x4
        bit     v1.16b, v17.16b, v22.16b
        cmn     x4, #1
        bit     v2.16b, v18.16b, v22.16b
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        bit     v3.16b, v19.16b, v22.16b
        adc     x14, x14, x4
        ldr     q16, [x28, #1088]
        cmn     x10, #1
        eor     x11, x11, x10
        ldr     q17, [x28, #1104]
        adcs    x11, x11, x15
        ldr     q18, [x28, #1120]
        eor     x12, x12, x10
        adcs    x12, x12, x1
        ldr     q19, [x28, #1136]
        eor     x13, x13, x10
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x13, x13, x5
        eor     x14, x14, x10
        add     v23.2d, v23.2d, v25.2d
        adcs    x14, x14, x9
        bit     v0.16b, v16.16b, v22.16b
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        bit     v1.16b, v17.16b, v22.16b
        adc     x10, x10, xzr
        bit     v2.16b, v18.16b, v22.16b
        adds    x13, x13, x15
        adcs    x14, x14, x1
        bit     v3.16b, v19.16b, v22.16b
        adcs    x3, x3, x5
        ldr     q16, [x28, #1152]
        adcs    x4, x4, x9
        adc     x10, x10, x2
        ldr     q17, [x28, #1168]
        lsl     x16, x11, #32
        ldr     q18, [x28, #1184]
        lsr     x15, x11, #32
        subs    x1, x16, x11
        ldr     q19, [x28, #1200]
        sbc     x0, x15, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        add     v23.2d, v23.2d, v25.2d
        sbcs    x14, x14, x16
        bit     v0.16b, v16.16b, v22.16b
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        bit     v1.16b, v17.16b, v22.16b
        lsr     x15, x12, #32
        bit     v2.16b, v18.16b, v22.16b
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        bit     v3.16b, v19.16b, v22.16b
        subs    x13, x13, x1
        ldr     q16, [x28, #1216]
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        ldr     q17, [x28, #1232]
        sbc     x12, x12, x15
        ldr     q18, [x28, #1248]
        adds    x3, x3, x11
        adcs    x4, x4, x12
        ldr     q19, [x28, #1264]
        adc     x10, x10, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        add     x2, x10, #1
        add     v23.2d, v23.2d, v25.2d
        lsl     x15, x2, #32
        sub     x16, x15, x2
        bit     v0.16b, v16.16b, v22.16b
        adds    x13, x13, x2
        bit     v1.16b, v17.16b, v22.16b
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        bit     v2.16b, v18.16b, v22.16b
        adcs    x4, x4, x15
        bit     v3.16b, v19.16b, v22.16b
        csetm   x7, lo
        adds    x13, x13, x7
        ldr     q16, [x28, #1280]
        and     x16, x7, #0xffffffff00000000
        ldr     q17, [x28, #1296]
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        ldr     q18, [x28, #1312]
        and     x15, x7, #0xfffffffeffffffff
        ldr     q19, [x28, #1328]
        adc     x4, x4, x15
        stp     x13, x14, [sp, #32]
        cmhi    v22.2d, v24.2d, v23.2d
        stp     x3, x4, [sp, #48]
        add     v23.2d, v23.2d, v25.2d
        ldp     x3, x4, [sp]
        ldp     x5, x6, [sp, #16]
        bit     v0.16b, v16.16b, v22.16b
        ldp     x7, x8, [x20]
        bit     v1.16b, v17.16b, v22.16b
        ldp     x9, x10, [x20, #16]
        mul     x11, x3, x7
        bit     v2.16b, v18.16b, v22.16b
        mul     x13, x4, x8
        bit     v3.16b, v19.16b, v22.16b
        umulh   x12, x3, x7
        adds    x16, x11, x13
        ldr     q16, [x28, #1344]
        umulh   x14, x4, x8
        ldr     q17, [x28, #1360]
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        ldr     q18, [x28, #1376]
        adds    x12, x12, x16
        ldr     q19, [x28, #1392]
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        subs    x15, x3, x4
        add     v23.2d, v23.2d, v25.2d
        cneg    x15, x15, lo
        csetm   x1, lo
        bit     v0.16b, v16.16b, v22.16b
        subs    x0, x8, x7
        bit     v1.16b, v17.16b, v22.16b
        cneg    x0, x0, lo
        mul     x16, x15, x0
        bit     v2.16b, v18.16b, v22.16b
        umulh   x0, x15, x0
        bit     v3.16b, v19.16b, v22.16b
        cinv    x1, x1, lo
        eor     x16, x16, x1
        ldr     q16, [x28, #1408]
        eor     x0, x0, x1
        ldr     q17, [x28, #1424]
        cmn     x1, #1
        adcs    x12, x12, x16
        ldr     q18, [x28, #1440]
        adcs    x13, x13, x0
        ldr     q19, [x28, #1456]
        adc     x14, x14, x1
        lsl     x16, x11, #32
        cmhi    v22.2d, v24.2d, v23.2d
        lsr     x15, x11, #32
        add     v23.2d, v23.2d, v25.2d
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        bit     v0.16b, v16.16b, v22.16b
        subs    x12, x12, x1
        bit     v1.16b, v17.16b, v22.16b
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        bit     v2.16b, v18.16b, v22.16b
        sbc     x11, x11, x15
        bit     v3.16b, v19.16b, v22.16b
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        ldr     q16, [x28, #1472]
        subs    x1, x16, x12
        ldr     q17, [x28, #1488]
        sbc     x0, x15, xzr
        ldr     q18, [x28, #1504]
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        ldr     q19, [x28, #1520]
        sbcs    x11, x11, x16
        cmhi    v22.2d, v24.2d, v23.2d
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #64]
        add     v23.2d, v23.2d, v25.2d
        stp     x11, x12, [sp, #80]
        bit     v0.16b, v16.16b, v22.16b
        mul     x11, x5, x9
        mul     x13, x6, x10
        bit     v1.16b, v17.16b, v22.16b
        umulh   x12, x5, x9
        bit     v2.16b, v18.16b, v22.16b
        adds    x16, x11, x13
        umulh   x14, x6, x10
        bit     v3.16b, v19.16b, v22.16b
        adcs    x0, x12, x14
        ldr     q16, [x28, #1536]
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        ldr     q17, [x28, #1552]
        adcs    x13, x13, x0
        ldr     q18, [x28, #1568]
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        ldr     q19, [x28, #1584]
        cneg    x15, x15, lo
        cmhi    v22.2d, v24.2d, v23.2d
        csetm   x1, lo
        subs    x0, x10, x9
        add     v23.2d, v23.2d, v25.2d
        cneg    x0, x0, lo
        bit     v0.16b, v16.16b, v22.16b
        mul     x16, x15, x0
        umulh   x0, x15, x0
        bit     v1.16b, v17.16b, v22.16b
        cinv    x1, x1, lo
        bit     v2.16b, v18.16b, v22.16b
        eor     x16, x16, x1
        eor     x0, x0, x1
        bit     v3.16b, v19.16b, v22.16b
        cmn     x1, #1
        ldr     q16, [x28, #1600]
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        ldr     q17, [x28, #1616]
        adc     x14, x14, x1
        ldr     q18, [x28, #1632]
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ldr     q19, [x28, #1648]
        ngc     x5, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        cmn     x5, #1
        eor     x3, x3, x5
        add     v23.2d, v23.2d, v25.2d
        adcs    x3, x3, xzr
        bit     v0.16b, v16.16b, v22.16b
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        bit     v1.16b, v17.16b, v22.16b
        subs    x7, x7, x9
        bit     v2.16b, v18.16b, v22.16b
        sbcs    x8, x8, x10
        ngc     x9, xzr
        bit     v3.16b, v19.16b, v22.16b
        cmn     x9, #1
        ldr     q16, [x28, #1664]
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        ldr     q17, [x28, #1680]
        eor     x8, x8, x9
        ldr     q18, [x28, #1696]
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldr     q19, [x28, #1712]
        ldp     x15, x1, [sp, #64]
        cmhi    v22.2d, v24.2d, v23.2d
        adds    x15, x11, x15
        adcs    x1, x12, x1
        add     v23.2d, v23.2d, v25.2d
        ldp     x5, x9, [sp, #80]
        bit     v0.16b, v16.16b, v22.16b
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        bit     v1.16b, v17.16b, v22.16b
        adc     x2, xzr, xzr
        bit     v2.16b, v18.16b, v22.16b
        mul     x11, x3, x7
        bit     v3.16b, v19.16b, v22.16b
        mul     x13, x4, x8
        umulh   x12, x3, x7
        ldr     q16, [x28, #1728]
        adds    x16, x11, x13
        ldr     q17, [x28, #1744]
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        ldr     q18, [x28, #1760]
        adcs    x14, x14, xzr
        ldr     q19, [x28, #1776]
        adds    x12, x12, x16
        adcs    x13, x13, x0
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x14, x14, xzr
        add     v23.2d, v23.2d, v25.2d
        subs    x3, x3, x4
        cneg    x3, x3, lo
        bit     v0.16b, v16.16b, v22.16b
        csetm   x4, lo
        bit     v1.16b, v17.16b, v22.16b
        subs    x0, x8, x7
        cneg    x0, x0, lo
        bit     v2.16b, v18.16b, v22.16b
        mul     x16, x3, x0
        bit     v3.16b, v19.16b, v22.16b
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        ldr     q16, [x28, #1792]
        eor     x16, x16, x4
        ldr     q17, [x28, #1808]
        eor     x0, x0, x4
        cmn     x4, #1
        ldr     q18, [x28, #1824]
        adcs    x12, x12, x16
        ldr     q19, [x28, #1840]
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmhi    v22.2d, v24.2d, v23.2d
        cmn     x10, #1
        add     v23.2d, v23.2d, v25.2d
        eor     x11, x11, x10
        adcs    x11, x11, x15
        bit     v0.16b, v16.16b, v22.16b
        eor     x12, x12, x10
        bit     v1.16b, v17.16b, v22.16b
        adcs    x12, x12, x1
        eor     x13, x13, x10
        bit     v2.16b, v18.16b, v22.16b
        adcs    x13, x13, x5
        bit     v3.16b, v19.16b, v22.16b
        eor     x14, x14, x10
        adcs    x14, x14, x9
        ldr     q16, [x28, #1856]
        adcs    x3, x2, x10
        ldr     q17, [x28, #1872]
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        ldr     q18, [x28, #1888]
        adds    x13, x13, x15
        ldr     q19, [x28, #1904]
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x4, x4, x9
        add     v23.2d, v23.2d, v25.2d
        adc     x10, x10, x2
        lsl     x16, x11, #32
        bit     v0.16b, v16.16b, v22.16b
        lsr     x15, x11, #32
        bit     v1.16b, v17.16b, v22.16b
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        bit     v2.16b, v18.16b, v22.16b
        subs    x12, x12, x1
        bit     v3.16b, v19.16b, v22.16b
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        ldr     q16, [x28, #1920]
        sbc     x11, x11, x15
        ldr     q17, [x28, #1936]
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        ldr     q18, [x28, #1952]
        subs    x1, x16, x12
        ldr     q19, [x28, #1968]
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        cmhi    v22.2d, v24.2d, v23.2d
        sbcs    x14, x14, x0
        add     v23.2d, v23.2d, v25.2d
        sbcs    x11, x11, x16
        bit     v0.16b, v16.16b, v22.16b
        sbc     x12, x12, x15
        adds    x3, x3, x11
        bit     v1.16b, v17.16b, v22.16b
        adcs    x4, x4, x12
        bit     v2.16b, v18.16b, v22.16b
        adc     x10, x10, xzr
        add     x2, x10, #1
        bit     v3.16b, v19.16b, v22.16b
        lsl     x15, x2, #32
        ldr     q16, [x28, #1984]
        sub     x16, x15, x2
        adds    x13, x13, x2
        ldr     q17, [x28, #2000]
        adcs    x14, x14, x16
        ldr     q18, [x28, #2016]
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        ldr     q19, [x28, #2032]
        csetm   x7, lo
        cmhi    v22.2d, v24.2d, v23.2d
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        add     v23.2d, v23.2d, v25.2d
        adcs    x14, x14, x16
        bit     v0.16b, v16.16b, v22.16b
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        bit     v1.16b, v17.16b, v22.16b
        adc     x4, x4, x15
        bit     v2.16b, v18.16b, v22.16b
        stp     x13, x14, [sp, #64]
        stp     x3, x4, [sp, #80]
        bit     v3.16b, v19.16b, v22.16b
        ldp     x3, x4, [sp]
        ldr     q16, [x28, #2048]
        ldp     x5, x6, [sp, #16]
        ldp     x7, x8, [sp, #32]
        ldr     q17, [x28, #2064]
        ldp     x9, x10, [sp, #48]
        ldr     q18, [x28, #2080]
        mul     x11, x3, x7
        mul     x13, x4, x8
        ldr     q19, [x28, #2096]
        umulh   x12, x3, x7
        cmhi    v22.2d, v24.2d, v23.2d
        adds    x16, x11, x13
        umulh   x14, x4, x8
        add     v23.2d, v23.2d, v25.2d
        adcs    x0, x12, x14
        bit     v0.16b, v16.16b, v22.16b
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        bit     v1.16b, v17.16b, v22.16b
        adcs    x13, x13, x0
        bit     v2.16b, v18.16b, v22.16b
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        bit     v3.16b, v19.16b, v22.16b
        cneg    x15, x15, lo
        ldr     q16, [x28, #2112]
        csetm   x1, lo
        subs    x0, x8, x7
        ldr     q17, [x28, #2128]
        cneg    x0, x0, lo
        ldr     q18, [x28, #2144]
        mul     x16, x15, x0
        umulh   x0, x15, x0
        ldr     q19, [x28, #2160]
        cinv    x1, x1, lo
        cmhi    v22.2d, v24.2d, v23.2d
        eor     x16, x16, x1
        eor     x0, x0, x1
        add     v23.2d, v23.2d, v25.2d
        cmn     x1, #1
        bit     v0.16b, v16.16b, v22.16b
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        bit     v1.16b, v17.16b, v22.16b
        adc     x14, x14, x1
        bit     v2.16b, v18.16b, v22.16b
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        bit     v3.16b, v19.16b, v22.16b
        subs    x1, x16, x11
        ldr     q16, [x28, #2176]
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        ldr     q17, [x28, #2192]
        sbcs    x13, x13, x0
        ldr     q18, [x28, #2208]
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        ldr     q19, [x28, #2224]
        lsl     x16, x12, #32
        cmhi    v22.2d, v24.2d, v23.2d
        lsr     x15, x12, #32
        add     v23.2d, v23.2d, v25.2d
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        bit     v0.16b, v16.16b, v22.16b
        subs    x13, x13, x1
        bit     v1.16b, v17.16b, v22.16b
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        bit     v2.16b, v18.16b, v22.16b
        sbc     x12, x12, x15
        bit     v3.16b, v19.16b, v22.16b
        stp     x13, x14, [sp, #32]
        stp     x11, x12, [sp, #48]
        ldr     q16, [x28, #2240]
        mul     x11, x5, x9
        ldr     q17, [x28, #2256]
        mul     x13, x6, x10
        umulh   x12, x5, x9
        ldr     q18, [x28, #2272]
        adds    x16, x11, x13
        ldr     q19, [x28, #2288]
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x14, x14, xzr
        add     v23.2d, v23.2d, v25.2d
        adds    x12, x12, x16
        adcs    x13, x13, x0
        bit     v0.16b, v16.16b, v22.16b
        adcs    x14, x14, xzr
        bit     v1.16b, v17.16b, v22.16b
        subs    x15, x5, x6
        cneg    x15, x15, lo
        bit     v2.16b, v18.16b, v22.16b
        csetm   x1, lo
        bit     v3.16b, v19.16b, v22.16b
        subs    x0, x10, x9
        cneg    x0, x0, lo
        ldr     q16, [x28, #2304]
        mul     x16, x15, x0
        ldr     q17, [x28, #2320]
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        ldr     q18, [x28, #2336]
        eor     x16, x16, x1
        ldr     q19, [x28, #2352]
        eor     x0, x0, x1
        cmn     x1, #1
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x12, x12, x16
        add     v23.2d, v23.2d, v25.2d
        adcs    x13, x13, x0
        adc     x14, x14, x1
        bit     v0.16b, v16.16b, v22.16b
        subs    x3, x5, x3
        bit     v1.16b, v17.16b, v22.16b
        sbcs    x4, x6, x4
        ngc     x5, xzr
        bit     v2.16b, v18.16b, v22.16b
        cmn     x5, #1
        bit     v3.16b, v19.16b, v22.16b
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        ldr     q16, [x28, #2368]
        eor     x4, x4, x5
        ldr     q17, [x28, #2384]
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        ldr     q18, [x28, #2400]
        sbcs    x8, x8, x10
        ldr     q19, [x28, #2416]
        ngc     x9, xzr
        cmn     x9, #1
        cmhi    v22.2d, v24.2d, v23.2d
        eor     x7, x7, x9
        add     v23.2d, v23.2d, v25.2d
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        bit     v0.16b, v16.16b, v22.16b
        adcs    x8, x8, xzr
        bit     v1.16b, v17.16b, v22.16b
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #32]
        bit     v2.16b, v18.16b, v22.16b
        adds    x15, x11, x15
        bit     v3.16b, v19.16b, v22.16b
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #48]
        ldr     q16, [x28, #2432]
        adcs    x5, x13, x5
        ldr     q17, [x28, #2448]
        adcs    x9, x14, x9
        ldr     q18, [x28, #2464]
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        ldr     q19, [x28, #2480]
        mul     x13, x4, x8
        cmhi    v22.2d, v24.2d, v23.2d
        umulh   x12, x3, x7
        adds    x16, x11, x13
        add     v23.2d, v23.2d, v25.2d
        umulh   x14, x4, x8
        bit     v0.16b, v16.16b, v22.16b
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        bit     v1.16b, v17.16b, v22.16b
        adds    x12, x12, x16
        bit     v2.16b, v18.16b, v22.16b
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        bit     v3.16b, v19.16b, v22.16b
        subs    x3, x3, x4
        ldr     q16, [x28, #2496]
        cneg    x3, x3, lo
        csetm   x4, lo
        ldr     q17, [x28, #2512]
        subs    x0, x8, x7
        ldr     q18, [x28, #2528]
        cneg    x0, x0, lo
        mul     x16, x3, x0
        ldr     q19, [x28, #2544]
        umulh   x0, x3, x0
        cmhi    v22.2d, v24.2d, v23.2d
        cinv    x4, x4, lo
        eor     x16, x16, x4
        add     v23.2d, v23.2d, v25.2d
        eor     x0, x0, x4
        bit     v0.16b, v16.16b, v22.16b
        cmn     x4, #1
        adcs    x12, x12, x16
        bit     v1.16b, v17.16b, v22.16b
        adcs    x13, x13, x0
        bit     v2.16b, v18.16b, v22.16b
        adc     x14, x14, x4
        cmn     x10, #1
        bit     v3.16b, v19.16b, v22.16b
        eor     x11, x11, x10
        ldr     q16, [x28, #2560]
        adcs    x11, x11, x15
        eor     x12, x12, x10
        ldr     q17, [x28, #2576]
        adcs    x12, x12, x1
        ldr     q18, [x28, #2592]
        eor     x13, x13, x10
        adcs    x13, x13, x5
        ldr     q19, [x28, #2608]
        eor     x14, x14, x10
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        add     v23.2d, v23.2d, v25.2d
        adcs    x4, x10, xzr
        bit     v0.16b, v16.16b, v22.16b
        adc     x10, x10, xzr
        adds    x13, x13, x15
        bit     v1.16b, v17.16b, v22.16b
        adcs    x14, x14, x1
        bit     v2.16b, v18.16b, v22.16b
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        bit     v3.16b, v19.16b, v22.16b
        adc     x10, x10, x2
        ldr     q16, [x28, #2624]
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        ldr     q17, [x28, #2640]
        subs    x1, x16, x11
        ldr     q18, [x28, #2656]
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        ldr     q19, [x28, #2672]
        sbcs    x13, x13, x0
        cmhi    v22.2d, v24.2d, v23.2d
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        add     v23.2d, v23.2d, v25.2d
        lsl     x16, x12, #32
        bit     v0.16b, v16.16b, v22.16b
        lsr     x15, x12, #32
        subs    x1, x16, x12
        bit     v1.16b, v17.16b, v22.16b
        sbc     x0, x15, xzr
        bit     v2.16b, v18.16b, v22.16b
        subs    x13, x13, x1
        bit     v3.16b, v19.16b, v22.16b
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        ldr     q16, [x28, #2688]
        sbc     x12, x12, x15
        ldr     q17, [x28, #2704]
        adds    x3, x3, x11
        adcs    x4, x4, x12
        ldr     q18, [x28, #2720]
        adc     x10, x10, xzr
        ldr     q19, [x28, #2736]
        add     x2, x10, #1
        lsl     x15, x2, #32
        cmhi    v22.2d, v24.2d, v23.2d
        sub     x16, x15, x2
        add     v23.2d, v23.2d, v25.2d
        adds    x13, x13, x2
        adcs    x14, x14, x16
        bit     v0.16b, v16.16b, v22.16b
        adcs    x3, x3, xzr
        bit     v1.16b, v17.16b, v22.16b
        adcs    x4, x4, x15
        csetm   x7, lo
        bit     v2.16b, v18.16b, v22.16b
        adds    x13, x13, x7
        bit     v3.16b, v19.16b, v22.16b
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        ldr     q16, [x28, #2752]
        adcs    x3, x3, x7
        ldr     q17, [x28, #2768]
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        ldr     q18, [x28, #2784]
        stp     x13, x14, [sp, #32]
        ldr     q19, [x28, #2800]
        stp     x3, x4, [sp, #48]
        ldp     x5, x6, [sp, #64]
        cmhi    v22.2d, v24.2d, v23.2d
        ldp     x4, x3, [x19]
        add     v23.2d, v23.2d, v25.2d
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        bit     v0.16b, v16.16b, v22.16b
        ldp     x7, x8, [sp, #80]
        bit     v1.16b, v17.16b, v22.16b
        ldp     x4, x3, [x19, #16]
        sbcs    x7, x7, x4
        bit     v2.16b, v18.16b, v22.16b
        sbcs    x8, x8, x3
        bit     v3.16b, v19.16b, v22.16b
        csetm   x3, cc
        adds    x5, x5, x3
        ldr     q16, [x28, #2816]
        and     x4, x3, #0xffffffff00000000
        ldr     q17, [x28, #2832]
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        ldr     q18, [x28, #2848]
        and     x4, x3, #0xfffffffeffffffff
        ldr     q19, [x28, #2864]
        adc     x8, x8, x4
        stp     x5, x6, [sp, #160]
        cmhi    v22.2d, v24.2d, v23.2d
        stp     x7, x8, [sp, #176]
        add     v23.2d, v23.2d, v25.2d
        ldp     x5, x6, [sp, #32]
        ldp     x4, x3, [x19, #32]
        bit     v0.16b, v16.16b, v22.16b
        subs    x5, x5, x4
        bit     v1.16b, v17.16b, v22.16b
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #48]
        bit     v2.16b, v18.16b, v22.16b
        ldp     x4, x3, [x19, #48]
        bit     v3.16b, v19.16b, v22.16b
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        ldr     q16, [x28, #2880]
        csetm   x3, cc
        ldr     q17, [x28, #2896]
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        ldr     q18, [x28, #2912]
        adcs    x6, x6, x4
        ldr     q19, [x28, #2928]
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        cmhi    v22.2d, v24.2d, v23.2d
        adc     x8, x8, x4
        add     v23.2d, v23.2d, v25.2d
        stp     x5, x6, [sp, #32]
        bit     v0.16b, v16.16b, v22.16b
        stp     x7, x8, [sp, #48]
        ldp     x2, x3, [sp, #160]
        bit     v1.16b, v17.16b, v22.16b
        ldp     x4, x5, [sp, #176]
        bit     v2.16b, v18.16b, v22.16b
        umull   x15, w2, w2
        lsr     x11, x2, #32
        bit     v3.16b, v19.16b, v22.16b
        umull   x16, w11, w11
        ldr     q16, [x28, #2944]
        umull   x11, w2, w11
        adds    x15, x15, x11, lsl #33
        ldr     q17, [x28, #2960]
        lsr     x11, x11, #31
        ldr     q18, [x28, #2976]
        adc     x16, x16, x11
        umull   x0, w3, w3
        ldr     q19, [x28, #2992]
        lsr     x11, x3, #32
        cmhi    v22.2d, v24.2d, v23.2d
        umull   x1, w11, w11
        umull   x11, w3, w11
        add     v23.2d, v23.2d, v25.2d
        mul     x12, x2, x3
        bit     v0.16b, v16.16b, v22.16b
        umulh   x13, x2, x3
        adds    x0, x0, x11, lsl #33
        bit     v1.16b, v17.16b, v22.16b
        lsr     x11, x11, #31
        bit     v2.16b, v18.16b, v22.16b
        adc     x1, x1, x11
        adds    x12, x12, x12
        bit     v3.16b, v19.16b, v22.16b
        adcs    x13, x13, x13
        ldr     q16, [x28, #3008]
        adc     x1, x1, xzr
        adds    x16, x16, x12
        ldr     q17, [x28, #3024]
        adcs    x0, x0, x13
        ldr     q18, [x28, #3040]
        adc     x1, x1, xzr
        lsl     x12, x15, #32
        ldr     q19, [x28, #3056]
        lsr     x11, x15, #32
        cmhi    v22.2d, v24.2d, v23.2d
        subs    x14, x12, x15
        sbc     x13, x11, xzr
        add     v23.2d, v23.2d, v25.2d
        subs    x16, x16, x14
        bit     v0.16b, v16.16b, v22.16b
        sbcs    x0, x0, x13
        sbcs    x1, x1, x12
        bit     v1.16b, v17.16b, v22.16b
        sbc     x15, x15, x11
        bit     v2.16b, v18.16b, v22.16b
        lsl     x12, x16, #32
        lsr     x11, x16, #32
        bit     v3.16b, v19.16b, v22.16b
        subs    x14, x12, x16
        ldr     q16, [x28, #3072]
        sbc     x13, x11, xzr
        subs    x0, x0, x14
        ldr     q17, [x28, #3088]
        sbcs    x1, x1, x13
        ldr     q18, [x28, #3104]
        sbcs    x15, x15, x12
        sbc     x16, x16, x11
        ldr     q19, [x28, #3120]
        mul     x6, x2, x4
        cmhi    v22.2d, v24.2d, v23.2d
        mul     x14, x3, x5
        umulh   x8, x2, x4
        add     v23.2d, v23.2d, v25.2d
        subs    x10, x2, x3
        bit     v0.16b, v16.16b, v22.16b
        cneg    x10, x10, lo
        csetm   x13, lo
        bit     v1.16b, v17.16b, v22.16b
        subs    x12, x5, x4
        bit     v2.16b, v18.16b, v22.16b
        cneg    x12, x12, lo
        mul     x11, x10, x12
        bit     v3.16b, v19.16b, v22.16b
        umulh   x12, x10, x12
        ldr     q16, [x28, #3136]
        cinv    x13, x13, lo
        eor     x11, x11, x13
        ldr     q17, [x28, #3152]
        eor     x12, x12, x13
        ldr     q18, [x28, #3168]
        adds    x7, x6, x8
        adc     x8, x8, xzr
        ldr     q19, [x28, #3184]
        umulh   x9, x3, x5
        cmhi    v22.2d, v24.2d, v23.2d
        adds    x7, x7, x14
        add     v23.2d, v23.2d, v25.2d
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        bit     v0.16b, v16.16b, v22.16b
        adds    x8, x8, x14
        bit     v1.16b, v17.16b, v22.16b
        adc     x9, x9, xzr
        cmn     x13, #1
        bit     v2.16b, v18.16b, v22.16b
        adcs    x7, x7, x11
        bit     v3.16b, v19.16b, v22.16b
        adcs    x8, x8, x12
        adc     x9, x9, x13
        ldr     q16, [x28, #3200]
        adds    x6, x6, x6
        ldr     q17, [x28, #3216]
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        ldr     q18, [x28, #3232]
        adcs    x9, x9, x9
        ldr     q19, [x28, #3248]
        adc     x10, xzr, xzr
        adds    x6, x6, x0
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x7, x7, x1
        add     v23.2d, v23.2d, v25.2d
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        bit     v0.16b, v16.16b, v22.16b
        adc     x10, x10, xzr
        bit     v1.16b, v17.16b, v22.16b
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        bit     v2.16b, v18.16b, v22.16b
        subs    x14, x12, x6
        bit     v3.16b, v19.16b, v22.16b
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        ldr     q16, [x28, #3264]
        sbcs    x8, x8, x13
        ldr     q17, [x28, #3280]
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        ldr     q18, [x28, #3296]
        adds    x10, x10, x14
        ldr     q19, [x28, #3312]
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        cmhi    v22.2d, v24.2d, v23.2d
        lsr     x11, x7, #32
        add     v23.2d, v23.2d, v25.2d
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        bit     v0.16b, v16.16b, v22.16b
        subs    x8, x8, x14
        bit     v1.16b, v17.16b, v22.16b
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        bit     v2.16b, v18.16b, v22.16b
        sbc     x14, x7, x11
        bit     v3.16b, v19.16b, v22.16b
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        ldr     q16, [x28, #3328]
        mul     x11, x4, x4
        ldr     q17, [x28, #3344]
        adds    x8, x8, x11
        mul     x12, x5, x5
        ldr     q18, [x28, #3360]
        umulh   x11, x4, x4
        ldr     q19, [x28, #3376]
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        cmhi    v22.2d, v24.2d, v23.2d
        umulh   x12, x5, x5
        add     v23.2d, v23.2d, v25.2d
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        bit     v0.16b, v16.16b, v22.16b
        mul     x11, x4, x5
        bit     v1.16b, v17.16b, v22.16b
        umulh   x12, x4, x5
        adds    x11, x11, x11
        bit     v2.16b, v18.16b, v22.16b
        adcs    x12, x12, x12
        bit     v3.16b, v19.16b, v22.16b
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        ldr     q16, [x28, #3392]
        adcs    x10, x10, x12
        ldr     q17, [x28, #3408]
        adcs    x6, x6, x13
        ldr     q18, [x28, #3424]
        adcs    x7, x7, xzr
        mov     x11, #-4294967296
        ldr     q19, [x28, #3440]
        adds    x5, x8, #1
        cmhi    v22.2d, v24.2d, v23.2d
        sbcs    x11, x9, x11
        mov     x13, #-4294967297
        add     v23.2d, v23.2d, v25.2d
        adcs    x12, x10, xzr
        bit     v0.16b, v16.16b, v22.16b
        sbcs    x13, x6, x13
        sbcs    xzr, x7, xzr
        bit     v1.16b, v17.16b, v22.16b
        csel    x8, x5, x8, hs
        bit     v2.16b, v18.16b, v22.16b
        csel    x9, x11, x9, hs
        csel    x10, x12, x10, hs
        bit     v3.16b, v19.16b, v22.16b
        csel    x6, x13, x6, hs
        ldr     q16, [x28, #3456]
        stp     x8, x9, [sp, #96]
        stp     x10, x6, [sp, #112]
        ldr     q17, [x28, #3472]
        ldp     x2, x3, [sp, #32]
        ldr     q18, [x28, #3488]
        ldp     x4, x5, [sp, #48]
        umull   x15, w2, w2
        ldr     q19, [x28, #3504]
        lsr     x11, x2, #32
        cmhi    v22.2d, v24.2d, v23.2d
        umull   x16, w11, w11
        umull   x11, w2, w11
        add     v23.2d, v23.2d, v25.2d
        adds    x15, x15, x11, lsl #33
        bit     v0.16b, v16.16b, v22.16b
        lsr     x11, x11, #31
        adc     x16, x16, x11
        bit     v1.16b, v17.16b, v22.16b
        umull   x0, w3, w3
        bit     v2.16b, v18.16b, v22.16b
        lsr     x11, x3, #32
        umull   x1, w11, w11
        bit     v3.16b, v19.16b, v22.16b
        umull   x11, w3, w11
        ldr     q16, [x28, #3520]
        mul     x12, x2, x3
        umulh   x13, x2, x3
        ldr     q17, [x28, #3536]
        adds    x0, x0, x11, lsl #33
        ldr     q18, [x28, #3552]
        lsr     x11, x11, #31
        adc     x1, x1, x11
        ldr     q19, [x28, #3568]
        adds    x12, x12, x12
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        add     v23.2d, v23.2d, v25.2d
        adds    x16, x16, x12
        bit     v0.16b, v16.16b, v22.16b
        adcs    x0, x0, x13
        adc     x1, x1, xzr
        bit     v1.16b, v17.16b, v22.16b
        lsl     x12, x15, #32
        bit     v2.16b, v18.16b, v22.16b
        lsr     x11, x15, #32
        subs    x14, x12, x15
        bit     v3.16b, v19.16b, v22.16b
        sbc     x13, x11, xzr
        ldr     q16, [x28, #3584]
        subs    x16, x16, x14
        sbcs    x0, x0, x13
        ldr     q17, [x28, #3600]
        sbcs    x1, x1, x12
        ldr     q18, [x28, #3616]
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        ldr     q19, [x28, #3632]
        lsr     x11, x16, #32
        cmhi    v22.2d, v24.2d, v23.2d
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        add     v23.2d, v23.2d, v25.2d
        subs    x0, x0, x14
        bit     v0.16b, v16.16b, v22.16b
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        bit     v1.16b, v17.16b, v22.16b
        sbc     x16, x16, x11
        bit     v2.16b, v18.16b, v22.16b
        mul     x6, x2, x4
        bit     v3.16b, v19.16b, v22.16b
        mul     x14, x3, x5
        umulh   x8, x2, x4
        ldr     q16, [x28, #3648]
        subs    x10, x2, x3
        ldr     q17, [x28, #3664]
        cneg    x10, x10, lo
        csetm   x13, lo
        ldr     q18, [x28, #3680]
        subs    x12, x5, x4
        ldr     q19, [x28, #3696]
        cneg    x12, x12, lo
        mul     x11, x10, x12
        cmhi    v22.2d, v24.2d, v23.2d
        umulh   x12, x10, x12
        add     v23.2d, v23.2d, v25.2d
        cinv    x13, x13, lo
        eor     x11, x11, x13
        bit     v0.16b, v16.16b, v22.16b
        eor     x12, x12, x13
        bit     v1.16b, v17.16b, v22.16b
        adds    x7, x6, x8
        adc     x8, x8, xzr
        bit     v2.16b, v18.16b, v22.16b
        umulh   x9, x3, x5
        bit     v3.16b, v19.16b, v22.16b
        adds    x7, x7, x14
        adcs    x8, x8, x9
        ldr     q16, [x28, #3712]
        adc     x9, x9, xzr
        ldr     q17, [x28, #3728]
        adds    x8, x8, x14
        adc     x9, x9, xzr
        ldr     q18, [x28, #3744]
        cmn     x13, #1
        ldr     q19, [x28, #3760]
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        cmhi    v22.2d, v24.2d, v23.2d
        adc     x9, x9, x13
        add     v23.2d, v23.2d, v25.2d
        adds    x6, x6, x6
        adcs    x7, x7, x7
        bit     v0.16b, v16.16b, v22.16b
        adcs    x8, x8, x8
        bit     v1.16b, v17.16b, v22.16b
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        bit     v2.16b, v18.16b, v22.16b
        adds    x6, x6, x0
        bit     v3.16b, v19.16b, v22.16b
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        ldr     q16, [x28, #3776]
        adcs    x9, x9, x16
        ldr     q17, [x28, #3792]
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        ldr     q18, [x28, #3808]
        lsr     x11, x6, #32
        ldr     q19, [x28, #3824]
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        subs    x7, x7, x14
        add     v23.2d, v23.2d, v25.2d
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        bit     v0.16b, v16.16b, v22.16b
        sbc     x14, x6, x11
        bit     v1.16b, v17.16b, v22.16b
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        bit     v2.16b, v18.16b, v22.16b
        lsl     x12, x7, #32
        bit     v3.16b, v19.16b, v22.16b
        lsr     x11, x7, #32
        subs    x14, x12, x7
        ldr     q16, [x28, #3840]
        sbc     x13, x11, xzr
        ldr     q17, [x28, #3856]
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        ldr     q18, [x28, #3872]
        sbcs    x10, x10, x12
        ldr     q19, [x28, #3888]
        sbc     x14, x7, x11
        adds    x6, x6, x14
        cmhi    v22.2d, v24.2d, v23.2d
        adc     x7, xzr, xzr
        add     v23.2d, v23.2d, v25.2d
        mul     x11, x4, x4
        bit     v0.16b, v16.16b, v22.16b
        adds    x8, x8, x11
        mul     x12, x5, x5
        bit     v1.16b, v17.16b, v22.16b
        umulh   x11, x4, x4
        bit     v2.16b, v18.16b, v22.16b
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        bit     v3.16b, v19.16b, v22.16b
        umulh   x12, x5, x5
        ldr     q16, [x28, #3904]
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        ldr     q17, [x28, #3920]
        mul     x11, x4, x5
        ldr     q18, [x28, #3936]
        umulh   x12, x4, x5
        adds    x11, x11, x11
        ldr     q19, [x28, #3952]
        adcs    x12, x12, x12
        cmhi    v22.2d, v24.2d, v23.2d
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        add     v23.2d, v23.2d, v25.2d
        adcs    x10, x10, x12
        bit     v0.16b, v16.16b, v22.16b
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        bit     v1.16b, v17.16b, v22.16b
        mov     x11, #-4294967296
        bit     v2.16b, v18.16b, v22.16b
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        bit     v3.16b, v19.16b, v22.16b
        mov     x13, #-4294967297
        ldr     q16, [x28, #3968]
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        ldr     q17, [x28, #3984]
        sbcs    xzr, x7, xzr
        ldr     q18, [x28, #4000]
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        ldr     q19, [x28, #4016]
        csel    x10, x12, x10, hs
        cmhi    v22.2d, v24.2d, v23.2d
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp]
        add     v23.2d, v23.2d, v25.2d
        stp     x10, x6, [sp, #16]
        bit     v0.16b, v16.16b, v22.16b
        ldp     x3, x4, [sp, #96]
        ldp     x5, x6, [sp, #112]
        bit     v1.16b, v17.16b, v22.16b
        ldp     x7, x8, [x19]
        bit     v2.16b, v18.16b, v22.16b
        ldp     x9, x10, [x19, #16]
        mul     x11, x3, x7
        bit     v3.16b, v19.16b, v22.16b
        mul     x13, x4, x8
        ldr     q16, [x28, #4032]
        umulh   x12, x3, x7
        adds    x16, x11, x13
        ldr     q17, [x28, #4048]
        umulh   x14, x4, x8
        ldr     q18, [x28, #4064]
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        ldr     q19, [x28, #4080]
        adds    x12, x12, x16
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        add     v23.2d, v23.2d, v25.2d
        subs    x15, x3, x4
        bit     v0.16b, v16.16b, v22.16b
        cneg    x15, x15, lo
        csetm   x1, lo
        bit     v1.16b, v17.16b, v22.16b
        subs    x0, x8, x7
        bit     v2.16b, v18.16b, v22.16b
        cneg    x0, x0, lo
        mul     x16, x15, x0
        bit     v3.16b, v19.16b, v22.16b
        umulh   x0, x15, x0
        ldr     q16, [x28, #4096]
        cinv    x1, x1, lo
        eor     x16, x16, x1
        ldr     q17, [x28, #4112]
        eor     x0, x0, x1
        ldr     q18, [x28, #4128]
        cmn     x1, #1
        adcs    x12, x12, x16
        ldr     q19, [x28, #4144]
        adcs    x13, x13, x0
        cmhi    v22.2d, v24.2d, v23.2d
        adc     x14, x14, x1
        add     v23.2d, v23.2d, v25.2d
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        bit     v0.16b, v16.16b, v22.16b
        subs    x1, x16, x11
        bit     v1.16b, v17.16b, v22.16b
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        bit     v2.16b, v18.16b, v22.16b
        sbcs    x13, x13, x0
        bit     v3.16b, v19.16b, v22.16b
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        ldr     q16, [x28, #4160]
        lsl     x16, x12, #32
        ldr     q17, [x28, #4176]
        lsr     x15, x12, #32
        subs    x1, x16, x12
        ldr     q18, [x28, #4192]
        sbc     x0, x15, xzr
        ldr     q19, [x28, #4208]
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        cmhi    v22.2d, v24.2d, v23.2d
        sbcs    x11, x11, x16
        add     v23.2d, v23.2d, v25.2d
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #128]
        bit     v0.16b, v16.16b, v22.16b
        stp     x11, x12, [sp, #144]
        bit     v1.16b, v17.16b, v22.16b
        mul     x11, x5, x9
        mul     x13, x6, x10
        bit     v2.16b, v18.16b, v22.16b
        umulh   x12, x5, x9
        bit     v3.16b, v19.16b, v22.16b
        adds    x16, x11, x13
        umulh   x14, x6, x10
        ldr     q16, [x28, #4224]
        adcs    x0, x12, x14
        ldr     q17, [x28, #4240]
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        ldr     q18, [x28, #4256]
        adcs    x13, x13, x0
        ldr     q19, [x28, #4272]
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cmhi    v22.2d, v24.2d, v23.2d
        cneg    x15, x15, lo
        add     v23.2d, v23.2d, v25.2d
        csetm   x1, lo
        subs    x0, x10, x9
        bit     v0.16b, v16.16b, v22.16b
        cneg    x0, x0, lo
        bit     v1.16b, v17.16b, v22.16b
        mul     x16, x15, x0
        umulh   x0, x15, x0
        bit     v2.16b, v18.16b, v22.16b
        cinv    x1, x1, lo
        bit     v3.16b, v19.16b, v22.16b
        eor     x16, x16, x1
        eor     x0, x0, x1
        ldr     q16, [x28, #4288]
        cmn     x1, #1
        ldr     q17, [x28, #4304]
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        ldr     q18, [x28, #4320]
        adc     x14, x14, x1
        ldr     q19, [x28, #4336]
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        cmhi    v22.2d, v24.2d, v23.2d
        ngc     x5, xzr
        add     v23.2d, v23.2d, v25.2d
        cmn     x5, #1
        eor     x3, x3, x5
        bit     v0.16b, v16.16b, v22.16b
        adcs    x3, x3, xzr
        bit     v1.16b, v17.16b, v22.16b
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        bit     v2.16b, v18.16b, v22.16b
        subs    x7, x7, x9
        bit     v3.16b, v19.16b, v22.16b
        sbcs    x8, x8, x10
        ngc     x9, xzr
        ldr     q16, [x28, #4352]
        cmn     x9, #1
        ldr     q17, [x28, #4368]
        eor     x7, x7, x9
        ldr     q18, [x28, #4384]
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        ldr     q19, [x28, #4400]
        adcs    x8, x8, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #128]
        add     v23.2d, v23.2d, v25.2d
        adds    x15, x11, x15
        bit     v0.16b, v16.16b, v22.16b
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #144]
        bit     v1.16b, v17.16b, v22.16b
        adcs    x5, x13, x5
        bit     v2.16b, v18.16b, v22.16b
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        bit     v3.16b, v19.16b, v22.16b
        mul     x11, x3, x7
        ldr     q16, [x28, #4416]
        mul     x13, x4, x8
        umulh   x12, x3, x7
        ldr     q17, [x28, #4432]
        adds    x16, x11, x13
        ldr     q18, [x28, #4448]
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        ldr     q19, [x28, #4464]
        adcs    x14, x14, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        adds    x12, x12, x16
        adcs    x13, x13, x0
        add     v23.2d, v23.2d, v25.2d
        adcs    x14, x14, xzr
        bit     v0.16b, v16.16b, v22.16b
        subs    x3, x3, x4
        cneg    x3, x3, lo
        bit     v1.16b, v17.16b, v22.16b
        csetm   x4, lo
        bit     v2.16b, v18.16b, v22.16b
        subs    x0, x8, x7
        cneg    x0, x0, lo
        bit     v3.16b, v19.16b, v22.16b
        mul     x16, x3, x0
        ldr     q16, [x28, #4480]
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        ldr     q17, [x28, #4496]
        eor     x16, x16, x4
        ldr     q18, [x28, #4512]
        eor     x0, x0, x4
        cmn     x4, #1
        ldr     q19, [x28, #4528]
        adcs    x12, x12, x16
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x13, x13, x0
        adc     x14, x14, x4
        add     v23.2d, v23.2d, v25.2d
        cmn     x10, #1
        bit     v0.16b, v16.16b, v22.16b
        eor     x11, x11, x10
        adcs    x11, x11, x15
        bit     v1.16b, v17.16b, v22.16b
        eor     x12, x12, x10
        bit     v2.16b, v18.16b, v22.16b
        adcs    x12, x12, x1
        eor     x13, x13, x10
        bit     v3.16b, v19.16b, v22.16b
        adcs    x13, x13, x5
        ldr     q16, [x28, #4544]
        eor     x14, x14, x10
        adcs    x14, x14, x9
        ldr     q17, [x28, #4560]
        adcs    x3, x2, x10
        ldr     q18, [x28, #4576]
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        ldr     q19, [x28, #4592]
        adds    x13, x13, x15
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        add     v23.2d, v23.2d, v25.2d
        adcs    x4, x4, x9
        bit     v0.16b, v16.16b, v22.16b
        adc     x10, x10, x2
        lsl     x16, x11, #32
        bit     v1.16b, v17.16b, v22.16b
        lsr     x15, x11, #32
        bit     v2.16b, v18.16b, v22.16b
        subs    x1, x16, x11
        bit     v3.16b, v19.16b, v22.16b
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        ldr     q16, [x28, #4608]
        sbcs    x13, x13, x0
        ldr     q17, [x28, #4624]
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        ldr     q18, [x28, #4640]
        lsl     x16, x12, #32
        ldr     q19, [x28, #4656]
        lsr     x15, x12, #32
        subs    x1, x16, x12
        cmhi    v22.2d, v24.2d, v23.2d
        sbc     x0, x15, xzr
        add     v23.2d, v23.2d, v25.2d
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        bit     v0.16b, v16.16b, v22.16b
        sbcs    x11, x11, x16
        bit     v1.16b, v17.16b, v22.16b
        sbc     x12, x12, x15
        adds    x3, x3, x11
        bit     v2.16b, v18.16b, v22.16b
        adcs    x4, x4, x12
        bit     v3.16b, v19.16b, v22.16b
        adc     x10, x10, xzr
        add     x2, x10, #1
        ldr     q16, [x28, #4672]
        lsl     x15, x2, #32
        ldr     q17, [x28, #4688]
        sub     x16, x15, x2
        adds    x13, x13, x2
        ldr     q18, [x28, #4704]
        adcs    x14, x14, x16
        ldr     q19, [x28, #4720]
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        cmhi    v22.2d, v24.2d, v23.2d
        csetm   x7, lo
        add     v23.2d, v23.2d, v25.2d
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        bit     v0.16b, v16.16b, v22.16b
        adcs    x14, x14, x16
        bit     v1.16b, v17.16b, v22.16b
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        bit     v2.16b, v18.16b, v22.16b
        adc     x4, x4, x15
        bit     v3.16b, v19.16b, v22.16b
        stp     x13, x14, [sp, #128]
        stp     x3, x4, [sp, #144]
        ldr     q16, [x28, #4736]
        ldp     x3, x4, [sp, #96]
        ldr     q17, [x28, #4752]
        ldp     x5, x6, [sp, #112]
        ldp     x7, x8, [sp, #64]
        ldr     q18, [x28, #4768]
        ldp     x9, x10, [sp, #80]
        ldr     q19, [x28, #4784]
        mul     x11, x3, x7
        mul     x13, x4, x8
        cmhi    v22.2d, v24.2d, v23.2d
        umulh   x12, x3, x7
        add     v23.2d, v23.2d, v25.2d
        adds    x16, x11, x13
        umulh   x14, x4, x8
        bit     v0.16b, v16.16b, v22.16b
        adcs    x0, x12, x14
        bit     v1.16b, v17.16b, v22.16b
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        bit     v2.16b, v18.16b, v22.16b
        adcs    x13, x13, x0
        bit     v3.16b, v19.16b, v22.16b
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        ldr     q16, [x28, #4800]
        cneg    x15, x15, lo
        ldr     q17, [x28, #4816]
        csetm   x1, lo
        subs    x0, x8, x7
        ldr     q18, [x28, #4832]
        cneg    x0, x0, lo
        ldr     q19, [x28, #4848]
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cmhi    v22.2d, v24.2d, v23.2d
        cinv    x1, x1, lo
        add     v23.2d, v23.2d, v25.2d
        eor     x16, x16, x1
        bit     v0.16b, v16.16b, v22.16b
        eor     x0, x0, x1
        cmn     x1, #1
        bit     v1.16b, v17.16b, v22.16b
        adcs    x12, x12, x16
        bit     v2.16b, v18.16b, v22.16b
        adcs    x13, x13, x0
        adc     x14, x14, x1
        bit     v3.16b, v19.16b, v22.16b
        lsl     x16, x11, #32
        ldr     q16, [x28, #4864]
        lsr     x15, x11, #32
        subs    x1, x16, x11
        ldr     q17, [x28, #4880]
        sbc     x0, x15, xzr
        ldr     q18, [x28, #4896]
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        ldr     q19, [x28, #4912]
        sbcs    x14, x14, x16
        cmhi    v22.2d, v24.2d, v23.2d
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        add     v23.2d, v23.2d, v25.2d
        lsr     x15, x12, #32
        bit     v0.16b, v16.16b, v22.16b
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        bit     v1.16b, v17.16b, v22.16b
        subs    x13, x13, x1
        bit     v2.16b, v18.16b, v22.16b
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        bit     v3.16b, v19.16b, v22.16b
        sbc     x12, x12, x15
        ldr     q16, [x28, #4928]
        stp     x13, x14, [sp, #64]
        stp     x11, x12, [sp, #80]
        ldr     q17, [x28, #4944]
        mul     x11, x5, x9
        ldr     q18, [x28, #4960]
        mul     x13, x6, x10
        umulh   x12, x5, x9
        ldr     q19, [x28, #4976]
        adds    x16, x11, x13
        cmhi    v22.2d, v24.2d, v23.2d
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        add     v23.2d, v23.2d, v25.2d
        adcs    x14, x14, xzr
        bit     v0.16b, v16.16b, v22.16b
        adds    x12, x12, x16
        adcs    x13, x13, x0
        bit     v1.16b, v17.16b, v22.16b
        adcs    x14, x14, xzr
        bit     v2.16b, v18.16b, v22.16b
        subs    x15, x5, x6
        cneg    x15, x15, lo
        bit     v3.16b, v19.16b, v22.16b
        csetm   x1, lo
        ldr     q16, [x28, #4992]
        subs    x0, x10, x9
        cneg    x0, x0, lo
        ldr     q17, [x28, #5008]
        mul     x16, x15, x0
        ldr     q18, [x28, #5024]
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        ldr     q19, [x28, #5040]
        eor     x16, x16, x1
        cmhi    v22.2d, v24.2d, v23.2d
        eor     x0, x0, x1
        cmn     x1, #1
        add     v23.2d, v23.2d, v25.2d
        adcs    x12, x12, x16
        bit     v0.16b, v16.16b, v22.16b
        adcs    x13, x13, x0
        adc     x14, x14, x1
        bit     v1.16b, v17.16b, v22.16b
        subs    x3, x5, x3
        bit     v2.16b, v18.16b, v22.16b
        sbcs    x4, x6, x4
        ngc     x5, xzr
        bit     v3.16b, v19.16b, v22.16b
        cmn     x5, #1
        ldr     q16, [x28, #5056]
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        ldr     q17, [x28, #5072]
        eor     x4, x4, x5
        ldr     q18, [x28, #5088]
        adcs    x4, x4, xzr
        ldr     q19, [x28, #5104]
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        cmhi    v22.2d, v24.2d, v23.2d
        ngc     x9, xzr
        add     v23.2d, v23.2d, v25.2d
        cmn     x9, #1
        eor     x7, x7, x9
        bit     v0.16b, v16.16b, v22.16b
        adcs    x7, x7, xzr
        bit     v1.16b, v17.16b, v22.16b
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        bit     v2.16b, v18.16b, v22.16b
        eor     x10, x5, x9
        bit     v3.16b, v19.16b, v22.16b
        ldp     x15, x1, [sp, #64]
        adds    x15, x11, x15
        ldr     q16, [x28, #5120]
        adcs    x1, x12, x1
        ldr     q17, [x28, #5136]
        ldp     x5, x9, [sp, #80]
        adcs    x5, x13, x5
        ldr     q18, [x28, #5152]
        adcs    x9, x14, x9
        ldr     q19, [x28, #5168]
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        cmhi    v22.2d, v24.2d, v23.2d
        mul     x13, x4, x8
        add     v23.2d, v23.2d, v25.2d
        umulh   x12, x3, x7
        adds    x16, x11, x13
        bit     v0.16b, v16.16b, v22.16b
        umulh   x14, x4, x8
        bit     v1.16b, v17.16b, v22.16b
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        bit     v2.16b, v18.16b, v22.16b
        adds    x12, x12, x16
        bit     v3.16b, v19.16b, v22.16b
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        ldr     q16, [x28, #5184]
        subs    x3, x3, x4
        ldr     q17, [x28, #5200]
        cneg    x3, x3, lo
        csetm   x4, lo
        ldr     q18, [x28, #5216]
        subs    x0, x8, x7
        ldr     q19, [x28, #5232]
        cneg    x0, x0, lo
        mul     x16, x3, x0
        cmhi    v22.2d, v24.2d, v23.2d
        umulh   x0, x3, x0
        add     v23.2d, v23.2d, v25.2d
        cinv    x4, x4, lo
        eor     x16, x16, x4
        bit     v0.16b, v16.16b, v22.16b
        eor     x0, x0, x4
        bit     v1.16b, v17.16b, v22.16b
        cmn     x4, #1
        adcs    x12, x12, x16
        bit     v2.16b, v18.16b, v22.16b
        adcs    x13, x13, x0
        bit     v3.16b, v19.16b, v22.16b
        adc     x14, x14, x4
        cmn     x10, #1
        ldr     q16, [x28, #5248]
        eor     x11, x11, x10
        ldr     q17, [x28, #5264]
        adcs    x11, x11, x15
        eor     x12, x12, x10
        ldr     q18, [x28, #5280]
        adcs    x12, x12, x1
        ldr     q19, [x28, #5296]
        eor     x13, x13, x10
        adcs    x13, x13, x5
        cmhi    v22.2d, v24.2d, v23.2d
        eor     x14, x14, x10
        add     v23.2d, v23.2d, v25.2d
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        bit     v0.16b, v16.16b, v22.16b
        adcs    x4, x10, xzr
        bit     v1.16b, v17.16b, v22.16b
        adc     x10, x10, xzr
        adds    x13, x13, x15
        bit     v2.16b, v18.16b, v22.16b
        adcs    x14, x14, x1
        bit     v3.16b, v19.16b, v22.16b
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        ldr     q16, [x28, #5312]
        adc     x10, x10, x2
        ldr     q17, [x28, #5328]
        lsl     x16, x11, #32
        ldr     q18, [x28, #5344]
        lsr     x15, x11, #32
        subs    x1, x16, x11
        ldr     q19, [x28, #5360]
        sbc     x0, x15, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        add     v23.2d, v23.2d, v25.2d
        sbcs    x14, x14, x16
        bit     v0.16b, v16.16b, v22.16b
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        bit     v1.16b, v17.16b, v22.16b
        lsr     x15, x12, #32
        bit     v2.16b, v18.16b, v22.16b
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        bit     v3.16b, v19.16b, v22.16b
        subs    x13, x13, x1
        ldr     q16, [x28, #5376]
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        ldr     q17, [x28, #5392]
        sbc     x12, x12, x15
        ldr     q18, [x28, #5408]
        adds    x3, x3, x11
        adcs    x4, x4, x12
        ldr     q19, [x28, #5424]
        adc     x10, x10, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        add     x2, x10, #1
        lsl     x15, x2, #32
        add     v23.2d, v23.2d, v25.2d
        sub     x16, x15, x2
        bit     v0.16b, v16.16b, v22.16b
        adds    x13, x13, x2
        adcs    x14, x14, x16
        bit     v1.16b, v17.16b, v22.16b
        adcs    x3, x3, xzr
        bit     v2.16b, v18.16b, v22.16b
        adcs    x4, x4, x15
        csetm   x7, lo
        bit     v3.16b, v19.16b, v22.16b
        adds    x13, x13, x7
        ldr     q16, [x28, #5440]
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        ldr     q17, [x28, #5456]
        adcs    x3, x3, x7
        ldr     q18, [x28, #5472]
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        ldr     q19, [x28, #5488]
        stp     x13, x14, [sp, #64]
        cmhi    v22.2d, v24.2d, v23.2d
        stp     x3, x4, [sp, #80]
        ldp     x5, x6, [sp]
        add     v23.2d, v23.2d, v25.2d
        ldp     x4, x3, [sp, #128]
        bit     v0.16b, v16.16b, v22.16b
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        bit     v1.16b, v17.16b, v22.16b
        ldp     x7, x8, [sp, #16]
        bit     v2.16b, v18.16b, v22.16b
        ldp     x4, x3, [sp, #144]
        sbcs    x7, x7, x4
        bit     v3.16b, v19.16b, v22.16b
        sbcs    x8, x8, x3
        ldr     q16, [x28, #5504]
        csetm   x3, cc
        adds    x5, x5, x3
        ldr     q17, [x28, #5520]
        and     x4, x3, #0xffffffff00000000
        ldr     q18, [x28, #5536]
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        ldr     q19, [x28, #5552]
        and     x4, x3, #0xfffffffeffffffff
        cmhi    v22.2d, v24.2d, v23.2d
        adc     x8, x8, x4
        stp     x5, x6, [sp]
        add     v23.2d, v23.2d, v25.2d
        stp     x7, x8, [sp, #16]
        bit     v0.16b, v16.16b, v22.16b
        ldp     x5, x6, [sp, #64]
        ldp     x4, x3, [sp, #128]
        bit     v1.16b, v17.16b, v22.16b
        subs    x5, x5, x4
        bit     v2.16b, v18.16b, v22.16b
        sbcs    x6, x6, x3
        bit     v3.16b, v19.16b, v22.16b
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [sp, #144]
        ldr     q16, [x28, #5568]
        sbcs    x7, x7, x4
        ldr     q17, [x28, #5584]
        sbcs    x8, x8, x3
        csetm   x3, cc
        ldr     q18, [x28, #5600]
        adds    x5, x5, x3
        ldr     q19, [x28, #5616]
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x7, x7, x3
        add     v23.2d, v23.2d, v25.2d
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        bit     v0.16b, v16.16b, v22.16b
        stp     x5, x6, [sp, #96]
        bit     v1.16b, v17.16b, v22.16b
        stp     x7, x8, [sp, #112]
        ldp     x3, x4, [sp, #160]
        bit     v2.16b, v18.16b, v22.16b
        ldp     x5, x6, [sp, #176]
        bit     v3.16b, v19.16b, v22.16b
        ldp     x7, x8, [x19, #64]
        ldp     x9, x10, [x19, #80]
        ldr     q16, [x28, #5632]
        mul     x11, x3, x7
        ldr     q17, [x28, #5648]
        mul     x13, x4, x8
        umulh   x12, x3, x7
        ldr     q18, [x28, #5664]
        adds    x16, x11, x13
        ldr     q19, [x28, #5680]
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x14, x14, xzr
        add     v23.2d, v23.2d, v25.2d
        adds    x12, x12, x16
        adcs    x13, x13, x0
        bit     v0.16b, v16.16b, v22.16b
        adcs    x14, x14, xzr
        bit     v1.16b, v17.16b, v22.16b
        subs    x15, x3, x4
        cneg    x15, x15, lo
        bit     v2.16b, v18.16b, v22.16b
        csetm   x1, lo
        bit     v3.16b, v19.16b, v22.16b
        subs    x0, x8, x7
        cneg    x0, x0, lo
        ldr     q16, [x28, #5696]
        mul     x16, x15, x0
        ldr     q17, [x28, #5712]
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        ldr     q18, [x28, #5728]
        eor     x16, x16, x1
        ldr     q19, [x28, #5744]
        eor     x0, x0, x1
        cmn     x1, #1
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x12, x12, x16
        add     v23.2d, v23.2d, v25.2d
        adcs    x13, x13, x0
        adc     x14, x14, x1
        bit     v0.16b, v16.16b, v22.16b
        lsl     x16, x11, #32
        bit     v1.16b, v17.16b, v22.16b
        lsr     x15, x11, #32
        subs    x1, x16, x11
        bit     v2.16b, v18.16b, v22.16b
        sbc     x0, x15, xzr
        bit     v3.16b, v19.16b, v22.16b
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        ldr     q16, [x28, #5760]
        sbcs    x14, x14, x16
        ldr     q17, [x28, #5776]
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        ldr     q18, [x28, #5792]
        lsr     x15, x12, #32
        ldr     q19, [x28, #5808]
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        subs    x13, x13, x1
        add     v23.2d, v23.2d, v25.2d
        sbcs    x14, x14, x0
        bit     v0.16b, v16.16b, v22.16b
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        bit     v1.16b, v17.16b, v22.16b
        stp     x13, x14, [sp, #160]
        bit     v2.16b, v18.16b, v22.16b
        stp     x11, x12, [sp, #176]
        mul     x11, x5, x9
        bit     v3.16b, v19.16b, v22.16b
        mul     x13, x6, x10
        ldr     q16, [x28, #5824]
        umulh   x12, x5, x9
        adds    x16, x11, x13
        ldr     q17, [x28, #5840]
        umulh   x14, x6, x10
        ldr     q18, [x28, #5856]
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        ldr     q19, [x28, #5872]
        adds    x12, x12, x16
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        add     v23.2d, v23.2d, v25.2d
        subs    x15, x5, x6
        bit     v0.16b, v16.16b, v22.16b
        cneg    x15, x15, lo
        csetm   x1, lo
        bit     v1.16b, v17.16b, v22.16b
        subs    x0, x10, x9
        bit     v2.16b, v18.16b, v22.16b
        cneg    x0, x0, lo
        mul     x16, x15, x0
        bit     v3.16b, v19.16b, v22.16b
        umulh   x0, x15, x0
        ldr     q16, [x28, #5888]
        cinv    x1, x1, lo
        eor     x16, x16, x1
        ldr     q17, [x28, #5904]
        eor     x0, x0, x1
        ldr     q18, [x28, #5920]
        cmn     x1, #1
        adcs    x12, x12, x16
        ldr     q19, [x28, #5936]
        adcs    x13, x13, x0
        cmhi    v22.2d, v24.2d, v23.2d
        adc     x14, x14, x1
        subs    x3, x5, x3
        add     v23.2d, v23.2d, v25.2d
        sbcs    x4, x6, x4
        bit     v0.16b, v16.16b, v22.16b
        ngc     x5, xzr
        cmn     x5, #1
        bit     v1.16b, v17.16b, v22.16b
        eor     x3, x3, x5
        bit     v2.16b, v18.16b, v22.16b
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        bit     v3.16b, v19.16b, v22.16b
        adcs    x4, x4, xzr
        ldr     q16, [x28, #5952]
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ldr     q17, [x28, #5968]
        ngc     x9, xzr
        ldr     q18, [x28, #5984]
        cmn     x9, #1
        eor     x7, x7, x9
        ldr     q19, [x28, #6000]
        adcs    x7, x7, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        add     v23.2d, v23.2d, v25.2d
        eor     x10, x5, x9
        bit     v0.16b, v16.16b, v22.16b
        ldp     x15, x1, [sp, #160]
        adds    x15, x11, x15
        bit     v1.16b, v17.16b, v22.16b
        adcs    x1, x12, x1
        bit     v2.16b, v18.16b, v22.16b
        ldp     x5, x9, [sp, #176]
        adcs    x5, x13, x5
        bit     v3.16b, v19.16b, v22.16b
        adcs    x9, x14, x9
        ldr     q16, [x28, #6016]
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        ldr     q17, [x28, #6032]
        mul     x13, x4, x8
        ldr     q18, [x28, #6048]
        umulh   x12, x3, x7
        ldr     q19, [x28, #6064]
        adds    x16, x11, x13
        umulh   x14, x4, x8
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x0, x12, x14
        add     v23.2d, v23.2d, v25.2d
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        bit     v0.16b, v16.16b, v22.16b
        adcs    x13, x13, x0
        bit     v1.16b, v17.16b, v22.16b
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        bit     v2.16b, v18.16b, v22.16b
        cneg    x3, x3, lo
        bit     v3.16b, v19.16b, v22.16b
        csetm   x4, lo
        subs    x0, x8, x7
        ldr     q16, [x28, #6080]
        cneg    x0, x0, lo
        ldr     q17, [x28, #6096]
        mul     x16, x3, x0
        umulh   x0, x3, x0
        ldr     q18, [x28, #6112]
        cinv    x4, x4, lo
        ldr     q19, [x28, #6128]
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmhi    v22.2d, v24.2d, v23.2d
        cmn     x4, #1
        add     v23.2d, v23.2d, v25.2d
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        bit     v0.16b, v16.16b, v22.16b
        adc     x14, x14, x4
        bit     v1.16b, v17.16b, v22.16b
        cmn     x10, #1
        eor     x11, x11, x10
        bit     v2.16b, v18.16b, v22.16b
        adcs    x11, x11, x15
        bit     v3.16b, v19.16b, v22.16b
        eor     x12, x12, x10
        adcs    x12, x12, x1
        ldr     q16, [x28, #6144]
        eor     x13, x13, x10
        ldr     q17, [x28, #6160]
        adcs    x13, x13, x5
        eor     x14, x14, x10
        ldr     q18, [x28, #6176]
        adcs    x14, x14, x9
        ldr     q19, [x28, #6192]
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        adc     x10, x10, xzr
        add     v23.2d, v23.2d, v25.2d
        adds    x13, x13, x15
        adcs    x14, x14, x1
        bit     v0.16b, v16.16b, v22.16b
        adcs    x3, x3, x5
        bit     v1.16b, v17.16b, v22.16b
        adcs    x4, x4, x9
        adc     x10, x10, x2
        bit     v2.16b, v18.16b, v22.16b
        lsl     x16, x11, #32
        bit     v3.16b, v19.16b, v22.16b
        lsr     x15, x11, #32
        subs    x1, x16, x11
        ldr     q16, [x28, #6208]
        sbc     x0, x15, xzr
        ldr     q17, [x28, #6224]
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        ldr     q18, [x28, #6240]
        sbcs    x14, x14, x16
        ldr     q19, [x28, #6256]
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        cmhi    v22.2d, v24.2d, v23.2d
        lsr     x15, x12, #32
        add     v23.2d, v23.2d, v25.2d
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        bit     v0.16b, v16.16b, v22.16b
        subs    x13, x13, x1
        bit     v1.16b, v17.16b, v22.16b
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        bit     v2.16b, v18.16b, v22.16b
        sbc     x12, x12, x15
        bit     v3.16b, v19.16b, v22.16b
        adds    x3, x3, x11
        adcs    x4, x4, x12
        ldr     q16, [x28, #6272]
        adc     x10, x10, xzr
        ldr     q17, [x28, #6288]
        add     x2, x10, #1
        ldr     q18, [x28, #6304]
        lsl     x15, x2, #32
        sub     x16, x15, x2
        ldr     q19, [x28, #6320]
        adds    x13, x13, x2
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        add     v23.2d, v23.2d, v25.2d
        adcs    x4, x4, x15
        bit     v0.16b, v16.16b, v22.16b
        csetm   x7, lo
        adds    x13, x13, x7
        bit     v1.16b, v17.16b, v22.16b
        and     x16, x7, #0xffffffff00000000
        bit     v2.16b, v18.16b, v22.16b
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        bit     v3.16b, v19.16b, v22.16b
        and     x15, x7, #0xfffffffeffffffff
        ldr     q16, [x28, #6336]
        adc     x4, x4, x15
        stp     x13, x14, [sp, #160]
        ldr     q17, [x28, #6352]
        stp     x3, x4, [sp, #176]
        ldr     q18, [x28, #6368]
        ldp     x5, x6, [sp]
        ldp     x4, x3, [sp, #64]
        ldr     q19, [x28, #6384]
        subs    x5, x5, x4
        cmhi    v22.2d, v24.2d, v23.2d
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #16]
        add     v23.2d, v23.2d, v25.2d
        ldp     x4, x3, [sp, #80]
        bit     v0.16b, v16.16b, v22.16b
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        bit     v1.16b, v17.16b, v22.16b
        csetm   x3, cc
        bit     v2.16b, v18.16b, v22.16b
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        bit     v3.16b, v19.16b, v22.16b
        adcs    x6, x6, x4
        ldr     q16, [x28, #6400]
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        ldr     q17, [x28, #6416]
        adc     x8, x8, x4
        ldr     q18, [x28, #6432]
        stp     x5, x6, [sp]
        stp     x7, x8, [sp, #16]
        ldr     q19, [x28, #6448]
        ldp     x5, x6, [sp, #128]
        cmhi    v22.2d, v24.2d, v23.2d
        ldp     x4, x3, [sp]
        subs    x5, x5, x4
        add     v23.2d, v23.2d, v25.2d
        sbcs    x6, x6, x3
        bit     v0.16b, v16.16b, v22.16b
        ldp     x7, x8, [sp, #144]
        ldp     x4, x3, [sp, #16]
        bit     v1.16b, v17.16b, v22.16b
        sbcs    x7, x7, x4
        bit     v2.16b, v18.16b, v22.16b
        sbcs    x8, x8, x3
        csetm   x3, cc
        bit     v3.16b, v19.16b, v22.16b
        adds    x5, x5, x3
        ldr     q16, [x28, #6464]
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        ldr     q17, [x28, #6480]
        adcs    x7, x7, x3
        ldr     q18, [x28, #6496]
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        ldr     q19, [x28, #6512]
        stp     x5, x6, [sp, #128]
        cmhi    v22.2d, v24.2d, v23.2d
        stp     x7, x8, [sp, #144]
        ldp     x3, x4, [sp, #96]
        add     v23.2d, v23.2d, v25.2d
        ldp     x5, x6, [sp, #112]
        bit     v0.16b, v16.16b, v22.16b
        ldp     x7, x8, [x19, #32]
        ldp     x9, x10, [x19, #48]
        bit     v1.16b, v17.16b, v22.16b
        mul     x11, x3, x7
        bit     v2.16b, v18.16b, v22.16b
        mul     x13, x4, x8
        bit     v3.16b, v19.16b, v22.16b
        umulh   x12, x3, x7
        adds    x16, x11, x13
        ldr     q16, [x28, #6528]
        umulh   x14, x4, x8
        ldr     q17, [x28, #6544]
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        ldr     q18, [x28, #6560]
        adds    x12, x12, x16
        ldr     q19, [x28, #6576]
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        subs    x15, x3, x4
        add     v23.2d, v23.2d, v25.2d
        cneg    x15, x15, lo
        csetm   x1, lo
        bit     v0.16b, v16.16b, v22.16b
        subs    x0, x8, x7
        bit     v1.16b, v17.16b, v22.16b
        cneg    x0, x0, lo
        mul     x16, x15, x0
        bit     v2.16b, v18.16b, v22.16b
        umulh   x0, x15, x0
        bit     v3.16b, v19.16b, v22.16b
        cinv    x1, x1, lo
        eor     x16, x16, x1
        ldr     q16, [x28, #6592]
        eor     x0, x0, x1
        ldr     q17, [x28, #6608]
        cmn     x1, #1
        adcs    x12, x12, x16
        ldr     q18, [x28, #6624]
        adcs    x13, x13, x0
        ldr     q19, [x28, #6640]
        adc     x14, x14, x1
        lsl     x16, x11, #32
        cmhi    v22.2d, v24.2d, v23.2d
        lsr     x15, x11, #32
        add     v23.2d, v23.2d, v25.2d
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        bit     v0.16b, v16.16b, v22.16b
        subs    x12, x12, x1
        bit     v1.16b, v17.16b, v22.16b
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        bit     v2.16b, v18.16b, v22.16b
        sbc     x11, x11, x15
        bit     v3.16b, v19.16b, v22.16b
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        ldr     q16, [x28, #6656]
        subs    x1, x16, x12
        ldr     q17, [x28, #6672]
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        ldr     q18, [x28, #6688]
        sbcs    x14, x14, x0
        ldr     q19, [x28, #6704]
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        cmhi    v22.2d, v24.2d, v23.2d
        stp     x13, x14, [sp, #96]
        add     v23.2d, v23.2d, v25.2d
        stp     x11, x12, [sp, #112]
        mul     x11, x5, x9
        bit     v0.16b, v16.16b, v22.16b
        mul     x13, x6, x10
        bit     v1.16b, v17.16b, v22.16b
        umulh   x12, x5, x9
        adds    x16, x11, x13
        bit     v2.16b, v18.16b, v22.16b
        umulh   x14, x6, x10
        bit     v3.16b, v19.16b, v22.16b
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        ldr     q16, [x28, #6720]
        adds    x12, x12, x16
        ldr     q17, [x28, #6736]
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        ldr     q18, [x28, #6752]
        subs    x15, x5, x6
        ldr     q19, [x28, #6768]
        cneg    x15, x15, lo
        csetm   x1, lo
        cmhi    v22.2d, v24.2d, v23.2d
        subs    x0, x10, x9
        add     v23.2d, v23.2d, v25.2d
        cneg    x0, x0, lo
        bit     v0.16b, v16.16b, v22.16b
        mul     x16, x15, x0
        umulh   x0, x15, x0
        bit     v1.16b, v17.16b, v22.16b
        cinv    x1, x1, lo
        bit     v2.16b, v18.16b, v22.16b
        eor     x16, x16, x1
        eor     x0, x0, x1
        bit     v3.16b, v19.16b, v22.16b
        cmn     x1, #1
        ldr     q16, [x28, #6784]
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        ldr     q17, [x28, #6800]
        adc     x14, x14, x1
        ldr     q18, [x28, #6816]
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ldr     q19, [x28, #6832]
        ngc     x5, xzr
        cmhi    v22.2d, v24.2d, v23.2d
        cmn     x5, #1
        eor     x3, x3, x5
        add     v23.2d, v23.2d, v25.2d
        adcs    x3, x3, xzr
        bit     v0.16b, v16.16b, v22.16b
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        bit     v1.16b, v17.16b, v22.16b
        subs    x7, x7, x9
        bit     v2.16b, v18.16b, v22.16b
        sbcs    x8, x8, x10
        ngc     x9, xzr
        bit     v3.16b, v19.16b, v22.16b
        cmn     x9, #1
        ldr     q16, [x28, #6848]
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        ldr     q17, [x28, #6864]
        eor     x8, x8, x9
        ldr     q18, [x28, #6880]
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldr     q19, [x28, #6896]
        ldp     x15, x1, [sp, #96]
        cmhi    v22.2d, v24.2d, v23.2d
        adds    x15, x11, x15
        adcs    x1, x12, x1
        add     v23.2d, v23.2d, v25.2d
        ldp     x5, x9, [sp, #112]
        bit     v0.16b, v16.16b, v22.16b
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        bit     v1.16b, v17.16b, v22.16b
        adc     x2, xzr, xzr
        bit     v2.16b, v18.16b, v22.16b
        mul     x11, x3, x7
        mul     x13, x4, x8
        bit     v3.16b, v19.16b, v22.16b
        umulh   x12, x3, x7
        ldr     q16, [x28, #6912]
        adds    x16, x11, x13
        umulh   x14, x4, x8
        ldr     q17, [x28, #6928]
        adcs    x0, x12, x14
        ldr     q18, [x28, #6944]
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        ldr     q19, [x28, #6960]
        adcs    x13, x13, x0
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        add     v23.2d, v23.2d, v25.2d
        cneg    x3, x3, lo
        bit     v0.16b, v16.16b, v22.16b
        csetm   x4, lo
        subs    x0, x8, x7
        bit     v1.16b, v17.16b, v22.16b
        cneg    x0, x0, lo
        bit     v2.16b, v18.16b, v22.16b
        mul     x16, x3, x0
        umulh   x0, x3, x0
        bit     v3.16b, v19.16b, v22.16b
        cinv    x4, x4, lo
        ldr     q16, [x28, #6976]
        eor     x16, x16, x4
        eor     x0, x0, x4
        ldr     q17, [x28, #6992]
        cmn     x4, #1
        ldr     q18, [x28, #7008]
        adcs    x12, x12, x16
        ldr     q19, [x28, #7024]
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmhi    v22.2d, v24.2d, v23.2d
        cmn     x10, #1
        add     v23.2d, v23.2d, v25.2d
        eor     x11, x11, x10
        adcs    x11, x11, x15
        bit     v0.16b, v16.16b, v22.16b
        eor     x12, x12, x10
        bit     v1.16b, v17.16b, v22.16b
        adcs    x12, x12, x1
        eor     x13, x13, x10
        bit     v2.16b, v18.16b, v22.16b
        adcs    x13, x13, x5
        bit     v3.16b, v19.16b, v22.16b
        eor     x14, x14, x10
        adcs    x14, x14, x9
        ldr     q16, [x28, #7040]
        adcs    x3, x2, x10
        ldr     q17, [x28, #7056]
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        ldr     q18, [x28, #7072]
        adds    x13, x13, x15
        ldr     q19, [x28, #7088]
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x4, x4, x9
        add     v23.2d, v23.2d, v25.2d
        adc     x10, x10, x2
        lsl     x16, x11, #32
        bit     v0.16b, v16.16b, v22.16b
        lsr     x15, x11, #32
        bit     v1.16b, v17.16b, v22.16b
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        bit     v2.16b, v18.16b, v22.16b
        subs    x12, x12, x1
        bit     v3.16b, v19.16b, v22.16b
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        ldr     q16, [x28, #7104]
        sbc     x11, x11, x15
        ldr     q17, [x28, #7120]
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        ldr     q18, [x28, #7136]
        subs    x1, x16, x12
        ldr     q19, [x28, #7152]
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        cmhi    v22.2d, v24.2d, v23.2d
        sbcs    x14, x14, x0
        add     v23.2d, v23.2d, v25.2d
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        bit     v0.16b, v16.16b, v22.16b
        adds    x3, x3, x11
        bit     v1.16b, v17.16b, v22.16b
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        bit     v2.16b, v18.16b, v22.16b
        add     x2, x10, #1
        bit     v3.16b, v19.16b, v22.16b
        lsl     x15, x2, #32
        sub     x16, x15, x2
        ldr     q16, [x28, #7168]
        adds    x13, x13, x2
        ldr     q17, [x28, #7184]
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        ldr     q18, [x28, #7200]
        adcs    x4, x4, x15
        ldr     q19, [x28, #7216]
        csetm   x7, lo
        adds    x13, x13, x7
        cmhi    v22.2d, v24.2d, v23.2d
        and     x16, x7, #0xffffffff00000000
        add     v23.2d, v23.2d, v25.2d
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        bit     v0.16b, v16.16b, v22.16b
        and     x15, x7, #0xfffffffeffffffff
        bit     v1.16b, v17.16b, v22.16b
        adc     x4, x4, x15
        stp     x13, x14, [sp, #96]
        bit     v2.16b, v18.16b, v22.16b
        stp     x3, x4, [sp, #112]
        bit     v3.16b, v19.16b, v22.16b
        ldp     x3, x4, [sp, #32]
        ldp     x5, x6, [sp, #48]
        ldr     q16, [x28, #7232]
        ldp     x7, x8, [sp, #128]
        ldr     q17, [x28, #7248]
        ldp     x9, x10, [sp, #144]
        ldr     q18, [x28, #7264]
        mul     x11, x3, x7
        mul     x13, x4, x8
        ldr     q19, [x28, #7280]
        umulh   x12, x3, x7
        cmhi    v22.2d, v24.2d, v23.2d
        adds    x16, x11, x13
        umulh   x14, x4, x8
        add     v23.2d, v23.2d, v25.2d
        adcs    x0, x12, x14
        bit     v0.16b, v16.16b, v22.16b
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        bit     v1.16b, v17.16b, v22.16b
        adcs    x13, x13, x0
        bit     v2.16b, v18.16b, v22.16b
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        bit     v3.16b, v19.16b, v22.16b
        cneg    x15, x15, lo
        ldr     q16, [x28, #7296]
        csetm   x1, lo
        subs    x0, x8, x7
        ldr     q17, [x28, #7312]
        cneg    x0, x0, lo
        ldr     q18, [x28, #7328]
        mul     x16, x15, x0
        umulh   x0, x15, x0
        ldr     q19, [x28, #7344]
        cinv    x1, x1, lo
        cmhi    v22.2d, v24.2d, v23.2d
        eor     x16, x16, x1
        eor     x0, x0, x1
        add     v23.2d, v23.2d, v25.2d
        cmn     x1, #1
        bit     v0.16b, v16.16b, v22.16b
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        bit     v1.16b, v17.16b, v22.16b
        adc     x14, x14, x1
        bit     v2.16b, v18.16b, v22.16b
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        bit     v3.16b, v19.16b, v22.16b
        subs    x1, x16, x11
        ldr     q16, [x28, #7360]
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        ldr     q17, [x28, #7376]
        sbcs    x13, x13, x0
        ldr     q18, [x28, #7392]
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        ldr     q19, [x28, #7408]
        lsl     x16, x12, #32
        cmhi    v22.2d, v24.2d, v23.2d
        lsr     x15, x12, #32
        subs    x1, x16, x12
        add     v23.2d, v23.2d, v25.2d
        sbc     x0, x15, xzr
        bit     v0.16b, v16.16b, v22.16b
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        bit     v1.16b, v17.16b, v22.16b
        sbcs    x11, x11, x16
        bit     v2.16b, v18.16b, v22.16b
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #128]
        bit     v3.16b, v19.16b, v22.16b
        stp     x11, x12, [sp, #144]
        ldr     q16, [x28, #7424]
        mul     x11, x5, x9
        mul     x13, x6, x10
        ldr     q17, [x28, #7440]
        umulh   x12, x5, x9
        ldr     q18, [x28, #7456]
        adds    x16, x11, x13
        umulh   x14, x6, x10
        ldr     q19, [x28, #7472]
        adcs    x0, x12, x14
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        add     v23.2d, v23.2d, v25.2d
        adcs    x13, x13, x0
        bit     v0.16b, v16.16b, v22.16b
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        bit     v1.16b, v17.16b, v22.16b
        cneg    x15, x15, lo
        bit     v2.16b, v18.16b, v22.16b
        csetm   x1, lo
        bit     v3.16b, v19.16b, v22.16b
        subs    x0, x10, x9
        cneg    x0, x0, lo
        ldr     q16, [x28, #7488]
        mul     x16, x15, x0
        ldr     q17, [x28, #7504]
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        ldr     q18, [x28, #7520]
        eor     x16, x16, x1
        ldr     q19, [x28, #7536]
        eor     x0, x0, x1
        cmn     x1, #1
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x12, x12, x16
        add     v23.2d, v23.2d, v25.2d
        adcs    x13, x13, x0
        adc     x14, x14, x1
        bit     v0.16b, v16.16b, v22.16b
        subs    x3, x5, x3
        bit     v1.16b, v17.16b, v22.16b
        sbcs    x4, x6, x4
        ngc     x5, xzr
        bit     v2.16b, v18.16b, v22.16b
        cmn     x5, #1
        bit     v3.16b, v19.16b, v22.16b
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        ldr     q16, [x28, #7552]
        eor     x4, x4, x5
        ldr     q17, [x28, #7568]
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        ldr     q18, [x28, #7584]
        sbcs    x8, x8, x10
        ldr     q19, [x28, #7600]
        ngc     x9, xzr
        cmn     x9, #1
        cmhi    v22.2d, v24.2d, v23.2d
        eor     x7, x7, x9
        add     v23.2d, v23.2d, v25.2d
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        bit     v0.16b, v16.16b, v22.16b
        adcs    x8, x8, xzr
        bit     v1.16b, v17.16b, v22.16b
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #128]
        bit     v2.16b, v18.16b, v22.16b
        adds    x15, x11, x15
        bit     v3.16b, v19.16b, v22.16b
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #144]
        ldr     q16, [x28, #7616]
        adcs    x5, x13, x5
        ldr     q17, [x28, #7632]
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        ldr     q18, [x28, #7648]
        mul     x11, x3, x7
        ldr     q19, [x28, #7664]
        mul     x13, x4, x8
        umulh   x12, x3, x7
        cmhi    v22.2d, v24.2d, v23.2d
        adds    x16, x11, x13
        add     v23.2d, v23.2d, v25.2d
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        bit     v0.16b, v16.16b, v22.16b
        adcs    x14, x14, xzr
        bit     v1.16b, v17.16b, v22.16b
        adds    x12, x12, x16
        adcs    x13, x13, x0
        bit     v2.16b, v18.16b, v22.16b
        adcs    x14, x14, xzr
        bit     v3.16b, v19.16b, v22.16b
        subs    x3, x3, x4
        cneg    x3, x3, lo
        ldr     q16, [x28, #7680]
        csetm   x4, lo
        ldr     q17, [x28, #7696]
        subs    x0, x8, x7
        cneg    x0, x0, lo
        ldr     q18, [x28, #7712]
        mul     x16, x3, x0
        ldr     q19, [x28, #7728]
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        cmhi    v22.2d, v24.2d, v23.2d
        eor     x16, x16, x4
        add     v23.2d, v23.2d, v25.2d
        eor     x0, x0, x4
        bit     v0.16b, v16.16b, v22.16b
        cmn     x4, #1
        adcs    x12, x12, x16
        bit     v1.16b, v17.16b, v22.16b
        adcs    x13, x13, x0
        bit     v2.16b, v18.16b, v22.16b
        adc     x14, x14, x4
        cmn     x10, #1
        bit     v3.16b, v19.16b, v22.16b
        eor     x11, x11, x10
        ldr     q16, [x28, #7744]
        adcs    x11, x11, x15
        eor     x12, x12, x10
        ldr     q17, [x28, #7760]
        adcs    x12, x12, x1
        ldr     q18, [x28, #7776]
        eor     x13, x13, x10
        adcs    x13, x13, x5
        ldr     q19, [x28, #7792]
        eor     x14, x14, x10
        cmhi    v22.2d, v24.2d, v23.2d
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        add     v23.2d, v23.2d, v25.2d
        adcs    x4, x10, xzr
        bit     v0.16b, v16.16b, v22.16b
        adc     x10, x10, xzr
        adds    x13, x13, x15
        bit     v1.16b, v17.16b, v22.16b
        adcs    x14, x14, x1
        bit     v2.16b, v18.16b, v22.16b
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        bit     v3.16b, v19.16b, v22.16b
        adc     x10, x10, x2
        ldr     q16, [x28, #7808]
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        ldr     q17, [x28, #7824]
        subs    x1, x16, x11
        ldr     q18, [x28, #7840]
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        ldr     q19, [x28, #7856]
        sbcs    x13, x13, x0
        cmhi    v22.2d, v24.2d, v23.2d
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        add     v23.2d, v23.2d, v25.2d
        lsl     x16, x12, #32
        bit     v0.16b, v16.16b, v22.16b
        lsr     x15, x12, #32
        subs    x1, x16, x12
        bit     v1.16b, v17.16b, v22.16b
        sbc     x0, x15, xzr
        bit     v2.16b, v18.16b, v22.16b
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        bit     v3.16b, v19.16b, v22.16b
        sbcs    x11, x11, x16
        ldr     q16, [x28, #7872]
        sbc     x12, x12, x15
        adds    x3, x3, x11
        ldr     q17, [x28, #7888]
        adcs    x4, x4, x12
        ldr     q18, [x28, #7904]
        adc     x10, x10, xzr
        add     x2, x10, #1
        ldr     q19, [x28, #7920]
        lsl     x15, x2, #32
        cmhi    v22.2d, v24.2d, v23.2d
        sub     x16, x15, x2
        adds    x13, x13, x2
        add     v23.2d, v23.2d, v25.2d
        adcs    x14, x14, x16
        bit     v0.16b, v16.16b, v22.16b
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        bit     v1.16b, v17.16b, v22.16b
        csetm   x7, lo
        bit     v2.16b, v18.16b, v22.16b
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        bit     v3.16b, v19.16b, v22.16b
        adcs    x14, x14, x16
        ldr     q16, [x28, #7936]
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        ldr     q17, [x28, #7952]
        adc     x4, x4, x15
        ldr     q18, [x28, #7968]
        stp     x13, x14, [sp, #128]
        ldr     q19, [x28, #7984]
        stp     x3, x4, [sp, #144]
        ldp     x5, x6, [sp, #128]
        cmhi    v22.2d, v24.2d, v23.2d
        ldp     x4, x3, [sp, #96]
        add     v23.2d, v23.2d, v25.2d
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        bit     v0.16b, v16.16b, v22.16b
        ldp     x7, x8, [sp, #144]
        bit     v1.16b, v17.16b, v22.16b
        ldp     x4, x3, [sp, #112]
        sbcs    x7, x7, x4
        bit     v2.16b, v18.16b, v22.16b
        sbcs    x8, x8, x3
        bit     v3.16b, v19.16b, v22.16b
        csetm   x3, cc
        adds    x5, x5, x3
        ldr     q16, [x28, #8000]
        and     x4, x3, #0xffffffff00000000
        ldr     q17, [x28, #8016]
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        ldr     q18, [x28, #8032]
        and     x4, x3, #0xfffffffeffffffff
        ldr     q19, [x28, #8048]
        adc     x8, x8, x4
        stp     x5, x6, [sp, #128]
        cmhi    v22.2d, v24.2d, v23.2d
        stp     x7, x8, [sp, #144]
        add     v23.2d, v23.2d, v25.2d
        ldp     x0, x1, [x19, #64]
        ldp     x2, x3, [x19, #80]
        bit     v0.16b, v16.16b, v22.16b
        orr     x4, x0, x1
        bit     v1.16b, v17.16b, v22.16b
        orr     x5, x2, x3
        orr     x4, x4, x5
        bit     v2.16b, v18.16b, v22.16b
        cmp     x4, xzr
        bit     v3.16b, v19.16b, v22.16b
        ldp     x0, x1, [sp]
        ldp     x12, x13, [x20]
        ldr     q16, [x28, #8064]
        csel    x0, x0, x12, ne
        ldr     q17, [x28, #8080]
        csel    x1, x1, x13, ne
        ldp     x2, x3, [sp, #16]
        ldr     q18, [x28, #8096]
        ldp     x12, x13, [x20, #16]
        ldr     q19, [x28, #8112]
        csel    x2, x2, x12, ne
        csel    x3, x3, x13, ne
        cmhi    v22.2d, v24.2d, v23.2d
        ldp     x4, x5, [sp, #128]
        add     v23.2d, v23.2d, v25.2d
        ldp     x12, x13, [x20, #32]
        csel    x4, x4, x12, ne
        bit     v0.16b, v16.16b, v22.16b
        csel    x5, x5, x13, ne
        bit     v1.16b, v17.16b, v22.16b
        ldp     x6, x7, [sp, #144]
        ldp     x12, x13, [x20, #48]
        bit     v2.16b, v18.16b, v22.16b
        csel    x6, x6, x12, ne
        bit     v3.16b, v19.16b, v22.16b
        csel    x7, x7, x13, ne
        ldp     x8, x9, [sp, #160]
        ldr     q16, [x28, #8128]
        mov     x12, #0x0000000000000001
        ldr     q17, [x28, #8144]
        mov     x13, #0x00000000ffffffff
        csel    x8, x8, x12, ne
        ldr     q18, [x28, #8160]
        csel    x9, x9, x13, ne
        ldr     q19, [x28, #8176]
        ldp     x10, x11, [sp, #176]
        mov     x13, #0x0000000100000000
        cmhi    v22.2d, v24.2d, v23.2d
        csel    x10, x10, xzr, ne
        add     v23.2d, v23.2d, v25.2d
        csel    x11, x11, x13, ne
        stp     x0, x1, [x17]
        bit     v0.16b, v16.16b, v22.16b
        stp     x2, x3, [x17, #16]
        bit     v1.16b, v17.16b, v22.16b
        stp     x4, x5, [x17, #32]
        stp     x6, x7, [x17, #48]
        bit     v2.16b, v18.16b, v22.16b
        stp     x8, x9, [x17, #64]
        bit     v3.16b, v19.16b, v22.16b
        stp     x10, x11, [x17, #80]
        CFI_INC_SP(192)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmulbase_sm2_montjmixadd_scan128)

// Local copy of sm2_montjdouble (the proof uses its theorems)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmulbase_sm2_montjdouble)

Lsm2_montjscalarmulbase_sm2_montjdouble:
        CFI_START
        CFI_DEC_SP(208)
        CFI_STACKSAVE2X(x19,x20,192,200)
        mov     x19, x0
        mov     x20, x1
        ldp     x2, x3, [x20, #64]
        ldp     x4, x5, [x20, #80]
        umull   x15, w2, w2
        lsr     x11, x2, #32
        umull   x16, w11, w11
        umull   x11, w2, w11
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        adc     x16, x16, x11
        umull   x17, w3, w3
        lsr     x11, x3, #32
        umull   x1, w11, w11
        umull   x11, w3, w11
        mul     x12, x2, x3
        umulh   x13, x2, x3
        adds    x17, x17, x11, lsl #33
        lsr     x11, x11, #31
        adc     x1, x1, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        adds    x16, x16, x12
        adcs    x17, x17, x13
        adc     x1, x1, xzr
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        subs    x14, x12, x15
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        sbcs    x17, x17, x13
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        lsr     x11, x16, #32
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        subs    x17, x17, x14
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        sbc     x16, x16, x11
        mul     x6, x2, x4
        mul     x14, x3, x5
        umulh   x8, x2, x4
        subs    x10, x2, x3
        cneg    x10, x10, lo
        csetm   x13, lo
        subs    x12, x5, x4
        cneg    x12, x12, lo
        mul     x11, x10, x12
        umulh   x12, x10, x12
        cinv    x13, x13, lo
        eor     x11, x11, x13
        eor     x12, x12, x13
        adds    x7, x6, x8
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        adds    x7, x7, x14
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        adds    x8, x8, x14
        adc     x9, x9, xzr
        cmn     x13, #1
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        adc     x9, x9, x13
        adds    x6, x6, x6
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        adds    x6, x6, x17
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        lsr     x11, x7, #32
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        sbc     x14, x7, x11
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        mul     x11, x4, x4
        adds    x8, x8, x11
        mul     x12, x5, x5
        umulh   x11, x4, x4
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        umulh   x12, x5, x5
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        mul     x11, x4, x5
        umulh   x12, x4, x5
        adds    x11, x11, x11
        adcs    x12, x12, x12
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        adcs    x10, x10, x12
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        mov     x11, #-4294967296
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp]
        stp     x10, x6, [sp, #16]
        ldp     x2, x3, [x20, #32]
        ldp     x4, x5, [x20, #48]
        umull   x15, w2, w2
        lsr     x11, x2, #32
        umull   x16, w11, w11
        umull   x11, w2, w11
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        adc     x16, x16, x11
        umull   x17, w3, w3
        lsr     x11, x3, #32
        umull   x1, w11, w11
        umull   x11, w3, w11
        mul     x12, x2, x3
        umulh   x13, x2, x3
        adds    x17, x17, x11, lsl #33
        lsr     x11, x11, #31
        adc     x1, x1, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        adds    x16, x16, x12
        adcs    x17, x17, x13
        adc     x1, x1, xzr
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        subs    x14, x12, x15
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        sbcs    x17, x17, x13
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        lsr     x11, x16, #32
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        subs    x17, x17, x14
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        sbc     x16, x16, x11
        mul     x6, x2, x4
        mul     x14, x3, x5
        umulh   x8, x2, x4
        subs    x10, x2, x3
        cneg    x10, x10, lo
        csetm   x13, lo
        subs    x12, x5, x4
        cneg    x12, x12, lo
        mul     x11, x10, x12
        umulh   x12, x10, x12
        cinv    x13, x13, lo
        eor     x11, x11, x13
        eor     x12, x12, x13
        adds    x7, x6, x8
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        adds    x7, x7, x14
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        adds    x8, x8, x14
        adc     x9, x9, xzr
        cmn     x13, #1
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        adc     x9, x9, x13
        adds    x6, x6, x6
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        adds    x6, x6, x17
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        lsr     x11, x7, #32
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        sbc     x14, x7, x11
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        mul     x11, x4, x4
        adds    x8, x8, x11
        mul     x12, x5, x5
        umulh   x11, x4, x4
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        umulh   x12, x5, x5
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        mul     x11, x4, x5
        umulh   x12, x4, x5
        adds    x11, x11, x11
        adcs    x12, x12, x12
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        adcs    x10, x10, x12
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        mov     x11, #-4294967296
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp, #32]
        stp     x10, x6, [sp, #48]
        ldp     x5, x6, [x20]
        ldp     x4, x3, [sp]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [x20, #16]
        ldp     x4, x3, [sp, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #96]
        stp     x7, x8, [sp, #112]
        ldp     x4, x5, [x20]
        ldp     x8, x9, [sp]
        adds    x4, x4, x8
        adcs    x5, x5, x9
        ldp     x6, x7, [x20, #16]
        ldp     x10, x11, [sp, #16]
        adcs    x6, x6, x10
        adcs    x7, x7, x11
        csetm   x2, cs
        subs    x4, x4, x2
        and     x3, x2, #0xffffffff00000000
        sbcs    x5, x5, x3
        and     x1, x2, #0xfffffffeffffffff
        sbcs    x6, x6, x2
        sbc     x7, x7, x1
        stp     x4, x5, [sp, #64]
        stp     x6, x7, [sp, #80]
        ldp     x3, x4, [sp, #64]
        ldp     x5, x6, [sp, #80]
        ldp     x7, x8, [sp, #96]
        ldp     x9, x10, [sp, #112]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x17, x8, x7
        cneg    x17, x17, lo
        mul     x16, x15, x17
        umulh   x17, x15, x17
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x17, x17, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x17, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x17
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x17, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x17
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #96]
        stp     x11, x12, [sp, #112]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x17, x10, x9
        cneg    x17, x17, lo
        mul     x16, x15, x17
        umulh   x17, x15, x17
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x17, x17, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #96]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #112]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x17, x8, x7
        cneg    x17, x17, lo
        mul     x16, x3, x17
        umulh   x17, x3, x17
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x17, x17, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x17, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x17
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x17, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x17
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #96]
        stp     x3, x4, [sp, #112]
        ldp     x4, x5, [x20, #32]
        ldp     x8, x9, [x20, #64]
        adds    x4, x4, x8
        adcs    x5, x5, x9
        ldp     x6, x7, [x20, #48]
        ldp     x10, x11, [x20, #80]
        adcs    x6, x6, x10
        adcs    x7, x7, x11
        adc     x3, xzr, xzr
        adds    x8, x4, #0x1
        mov     x9, #0xffffffff00000000
        sbcs    x9, x5, x9
        adcs    x10, x6, xzr
        mov     x11, #0xfffffffeffffffff
        sbcs    x11, x7, x11
        sbcs    x3, x3, xzr
        csel    x4, x4, x8, cc
        csel    x5, x5, x9, cc
        csel    x6, x6, x10, cc
        csel    x7, x7, x11, cc
        stp     x4, x5, [sp, #64]
        stp     x6, x7, [sp, #80]
        ldp     x3, x4, [x20]
        ldp     x5, x6, [x20, #16]
        ldp     x7, x8, [sp, #32]
        ldp     x9, x10, [sp, #48]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x17, x8, x7
        cneg    x17, x17, lo
        mul     x16, x15, x17
        umulh   x17, x15, x17
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x17, x17, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x17, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x17
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x17, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x17
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #128]
        stp     x11, x12, [sp, #144]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x17, x10, x9
        cneg    x17, x17, lo
        mul     x16, x15, x17
        umulh   x17, x15, x17
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x17, x17, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #128]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #144]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x17, x8, x7
        cneg    x17, x17, lo
        mul     x16, x3, x17
        umulh   x17, x3, x17
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x17, x17, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x17, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x17
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x17, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x17
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #128]
        stp     x3, x4, [sp, #144]
        ldp     x2, x3, [sp, #96]
        ldp     x4, x5, [sp, #112]
        umull   x15, w2, w2
        lsr     x11, x2, #32
        umull   x16, w11, w11
        umull   x11, w2, w11
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        adc     x16, x16, x11
        umull   x17, w3, w3
        lsr     x11, x3, #32
        umull   x1, w11, w11
        umull   x11, w3, w11
        mul     x12, x2, x3
        umulh   x13, x2, x3
        adds    x17, x17, x11, lsl #33
        lsr     x11, x11, #31
        adc     x1, x1, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        adds    x16, x16, x12
        adcs    x17, x17, x13
        adc     x1, x1, xzr
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        subs    x14, x12, x15
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        sbcs    x17, x17, x13
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        lsr     x11, x16, #32
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        subs    x17, x17, x14
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        sbc     x16, x16, x11
        mul     x6, x2, x4
        mul     x14, x3, x5
        umulh   x8, x2, x4
        subs    x10, x2, x3
        cneg    x10, x10, lo
        csetm   x13, lo
        subs    x12, x5, x4
        cneg    x12, x12, lo
        mul     x11, x10, x12
        umulh   x12, x10, x12
        cinv    x13, x13, lo
        eor     x11, x11, x13
        eor     x12, x12, x13
        adds    x7, x6, x8
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        adds    x7, x7, x14
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        adds    x8, x8, x14
        adc     x9, x9, xzr
        cmn     x13, #1
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        adc     x9, x9, x13
        adds    x6, x6, x6
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        adds    x6, x6, x17
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        lsr     x11, x7, #32
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        sbc     x14, x7, x11
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        mul     x11, x4, x4
        adds    x8, x8, x11
        mul     x12, x5, x5
        umulh   x11, x4, x4
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        umulh   x12, x5, x5
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        mul     x11, x4, x5
        umulh   x12, x4, x5
        adds    x11, x11, x11
        adcs    x12, x12, x12
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        adcs    x10, x10, x12
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        mov     x11, #-4294967296
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp, #160]
        stp     x10, x6, [sp, #176]
        ldp     x2, x3, [sp, #64]
        ldp     x4, x5, [sp, #80]
        umull   x15, w2, w2
        lsr     x11, x2, #32
        umull   x16, w11, w11
        umull   x11, w2, w11
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        adc     x16, x16, x11
        umull   x17, w3, w3
        lsr     x11, x3, #32
        umull   x1, w11, w11
        umull   x11, w3, w11
        mul     x12, x2, x3
        umulh   x13, x2, x3
        adds    x17, x17, x11, lsl #33
        lsr     x11, x11, #31
        adc     x1, x1, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        adds    x16, x16, x12
        adcs    x17, x17, x13
        adc     x1, x1, xzr
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        subs    x14, x12, x15
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        sbcs    x17, x17, x13
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        lsr     x11, x16, #32
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        subs    x17, x17, x14
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        sbc     x16, x16, x11
        mul     x6, x2, x4
        mul     x14, x3, x5
        umulh   x8, x2, x4
        subs    x10, x2, x3
        cneg    x10, x10, lo
        csetm   x13, lo
        subs    x12, x5, x4
        cneg    x12, x12, lo
        mul     x11, x10, x12
        umulh   x12, x10, x12
        cinv    x13, x13, lo
        eor     x11, x11, x13
        eor     x12, x12, x13
        adds    x7, x6, x8
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        adds    x7, x7, x14
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        adds    x8, x8, x14
        adc     x9, x9, xzr
        cmn     x13, #1
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        adc     x9, x9, x13
        adds    x6, x6, x6
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        adds    x6, x6, x17
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        lsr     x11, x7, #32
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        sbc     x14, x7, x11
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        mul     x11, x4, x4
        adds    x8, x8, x11
        mul     x12, x5, x5
        umulh   x11, x4, x4
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        umulh   x12, x5, x5
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        mul     x11, x4, x5
        umulh   x12, x4, x5
        adds    x11, x11, x11
        adcs    x12, x12, x12
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        adcs    x10, x10, x12
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        mov     x11, #-4294967296
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp, #64]
        stp     x10, x6, [sp, #80]
        mov     x1, 9
        mov     x2, #-1
        ldp     x9, x10, [sp, #160]
        subs    x9, x2, x9
        mov     x3, #0xffffffff00000000
        sbcs    x10, x3, x10
        ldp     x11, x12, [sp, #176]
        sbcs    x11, x2, x11
        mov     x4, #0xfffffffeffffffff
        sbc     x12, x4, x12
        mul     x3, x1, x9
        mul     x4, x1, x10
        mul     x5, x1, x11
        mul     x6, x1, x12
        umulh   x9, x1, x9
        umulh   x10, x1, x10
        umulh   x11, x1, x11
        umulh   x7, x1, x12
        adds    x4, x4, x9
        adcs    x5, x5, x10
        adcs    x6, x6, x11
        adc     x7, x7, xzr
        mov     x1, 12
        ldp     x9, x10, [sp, #128]
        mul     x8, x9, x1
        umulh   x9, x9, x1
        adds    x3, x3, x8
        mul     x8, x10, x1
        umulh   x10, x10, x1
        adcs    x4, x4, x8
        ldp     x11, x12, [sp, #144]
        mul     x8, x11, x1
        umulh   x11, x11, x1
        adcs    x5, x5, x8
        mul     x8, x12, x1
        umulh   x12, x12, x1
        adcs    x6, x6, x8
        adc     x7, x7, xzr
        adds    x4, x4, x9
        adcs    x5, x5, x10
        adcs    x6, x6, x11
        adc     x7, x7, x12
        add     x7, x7, #0x1
        lsl     x8, x7, #32
        sub     x9, x8, x7
        adds    x3, x3, x7
        adcs    x4, x4, x9
        adcs    x5, x5, xzr
        adcs    x6, x6, x8
        csetm   x7, cc
        adds    x3, x3, x7
        and     x9, x7, #0xffffffff00000000
        adcs    x4, x4, x9
        adcs    x5, x5, x7
        and     x8, x7, #0xfffffffeffffffff
        adc     x6, x6, x8
        stp     x3, x4, [sp, #160]
        stp     x5, x6, [sp, #176]
        ldp     x5, x6, [sp, #64]
        ldp     x4, x3, [sp]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [sp, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #64]
        stp     x7, x8, [sp, #80]
        ldp     x2, x3, [sp, #32]
        ldp     x4, x5, [sp, #48]
        umull   x15, w2, w2
        lsr     x11, x2, #32
        umull   x16, w11, w11
        umull   x11, w2, w11
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        adc     x16, x16, x11
        umull   x17, w3, w3
        lsr     x11, x3, #32
        umull   x1, w11, w11
        umull   x11, w3, w11
        mul     x12, x2, x3
        umulh   x13, x2, x3
        adds    x17, x17, x11, lsl #33
        lsr     x11, x11, #31
        adc     x1, x1, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        adds    x16, x16, x12
        adcs    x17, x17, x13
        adc     x1, x1, xzr
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        subs    x14, x12, x15
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        sbcs    x17, x17, x13
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        lsr     x11, x16, #32
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        subs    x17, x17, x14
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        sbc     x16, x16, x11
        mul     x6, x2, x4
        mul     x14, x3, x5
        umulh   x8, x2, x4
        subs    x10, x2, x3
        cneg    x10, x10, lo
        csetm   x13, lo
        subs    x12, x5, x4
        cneg    x12, x12, lo
        mul     x11, x10, x12
        umulh   x12, x10, x12
        cinv    x13, x13, lo
        eor     x11, x11, x13
        eor     x12, x12, x13
        adds    x7, x6, x8
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        adds    x7, x7, x14
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        adds    x8, x8, x14
        adc     x9, x9, xzr
        cmn     x13, #1
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        adc     x9, x9, x13
        adds    x6, x6, x6
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        adds    x6, x6, x17
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        lsr     x11, x7, #32
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        sbc     x14, x7, x11
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        mul     x11, x4, x4
        adds    x8, x8, x11
        mul     x12, x5, x5
        umulh   x11, x4, x4
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        umulh   x12, x5, x5
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        mul     x11, x4, x5
        umulh   x12, x4, x5
        adds    x11, x11, x11
        adcs    x12, x12, x12
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        adcs    x10, x10, x12
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        mov     x11, #-4294967296
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp]
        stp     x10, x6, [sp, #16]
        ldp     x3, x4, [sp, #160]
        ldp     x5, x6, [sp, #176]
        ldp     x7, x8, [sp, #96]
        ldp     x9, x10, [sp, #112]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x17, x8, x7
        cneg    x17, x17, lo
        mul     x16, x15, x17
        umulh   x17, x15, x17
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x17, x17, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x17, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x17
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x17, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x17
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #96]
        stp     x11, x12, [sp, #112]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x17, x10, x9
        cneg    x17, x17, lo
        mul     x16, x15, x17
        umulh   x17, x15, x17
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x17, x17, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #96]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #112]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x17, x8, x7
        cneg    x17, x17, lo
        mul     x16, x3, x17
        umulh   x17, x3, x17
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x17, x17, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x17, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x17
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x17, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x17
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #96]
        stp     x3, x4, [sp, #112]
        ldp     x5, x6, [sp, #64]
        ldp     x4, x3, [sp, #32]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [sp, #48]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [x19, #64]
        stp     x7, x8, [x19, #80]
        ldp     x1, x2, [sp, #128]
        lsl     x0, x1, #2
        ldp     x6, x7, [sp, #160]
        subs    x0, x0, x6
        extr    x1, x2, x1, #62
        sbcs    x1, x1, x7
        ldp     x3, x4, [sp, #144]
        extr    x2, x3, x2, #62
        ldp     x6, x7, [sp, #176]
        sbcs    x2, x2, x6
        extr    x3, x4, x3, #62
        sbcs    x3, x3, x7
        lsr     x4, x4, #62
        sbc     x4, x4, xzr
        add     x4, x4, #0x1
        lsl     x5, x4, #32
        sub     x6, x5, x4
        adds    x0, x0, x4
        adcs    x1, x1, x6
        adcs    x2, x2, xzr
        adcs    x3, x3, x5
        csetm   x4, cc
        adds    x0, x0, x4
        and     x6, x4, #0xffffffff00000000
        adcs    x1, x1, x6
        adcs    x2, x2, x4
        and     x5, x4, #0xfffffffeffffffff
        adc     x3, x3, x5
        stp     x0, x1, [x19]
        stp     x2, x3, [x19, #16]
        mov     x1, 8
        mov     x2, #-1
        ldp     x9, x10, [sp]
        subs    x9, x2, x9
        mov     x3, #0xffffffff00000000
        sbcs    x10, x3, x10
        ldp     x11, x12, [sp, #16]
        sbcs    x11, x2, x11
        mov     x4, #0xfffffffeffffffff
        sbc     x12, x4, x12
        lsl     x3, x9, #3
        extr    x4, x10, x9, #61
        extr    x5, x11, x10, #61
        extr    x6, x12, x11, #61
        lsr     x7, x12, #61
        mov     x1, 3
        ldp     x9, x10, [sp, #96]
        mul     x8, x9, x1
        umulh   x9, x9, x1
        adds    x3, x3, x8
        mul     x8, x10, x1
        umulh   x10, x10, x1
        adcs    x4, x4, x8
        ldp     x11, x12, [sp, #112]
        mul     x8, x11, x1
        umulh   x11, x11, x1
        adcs    x5, x5, x8
        mul     x8, x12, x1
        umulh   x12, x12, x1
        adcs    x6, x6, x8
        adc     x7, x7, xzr
        adds    x4, x4, x9
        adcs    x5, x5, x10
        adcs    x6, x6, x11
        adc     x7, x7, x12
        add     x7, x7, #0x1
        lsl     x8, x7, #32
        sub     x9, x8, x7
        adds    x3, x3, x7
        adcs    x4, x4, x9
        adcs    x5, x5, xzr
        adcs    x6, x6, x8
        csetm   x7, cc
        adds    x3, x3, x7
        and     x9, x7, #0xffffffff00000000
        adcs    x4, x4, x9
        adcs    x5, x5, x7
        and     x8, x7, #0xfffffffeffffffff
        adc     x6, x6, x8
        stp     x3, x4, [x19, #32]
        stp     x5, x6, [x19, #48]
        CFI_STACKLOAD2(x19,x20,192)
        CFI_INC_SP(208)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmulbase_sm2_montjdouble)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// The precomputed table (read-only), in the order of use: the top row
// (block 8, 128 entries), then the rows for blocks 7, 6, ..., 0 (64
// entries each), then -G, each an affine point x then y (4 little-endian
// words each), both in Montgomery form, 41024 bytes in all. Entry idx of
// the row for block m with T teeth (T = 8 for m = 8, else T = 7), with
// b_t the bits of idx, is the point
// 2^(28*m) * (2^(4*(T-1)) + sum_{t=0}^{T-2} (2 * b_t - 1) * 2^(4*t)) * G.

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(sm2_montjscalarmulbase_table), %object
.size S2N_BN_SYMBOL(sm2_montjscalarmulbase_table), 41024
#elif defined(__APPLE__)
.const_data
#endif

.balign 64
S2N_BN_SYMBOL(sm2_montjscalarmulbase_table):

// Top row (block 8): 128 entries, offset 0
        .quad 0xf9ffeccf89e26d5a, 0x4917d00fef760b67
        .quad 0xe96c0a941e5e6ca6, 0xfb07b369877341e9
        .quad 0x851d5b9c774d7e9e, 0x685bf18bbb8001bf
        .quad 0x2ec7d4da2c66c1c0, 0x01816b348b37e0a9
        .quad 0x5f60a5ca363975f9, 0x553da64e6a3d5f20
        .quad 0x611380441ec25e1c, 0x954b8a414ea451e4
        .quad 0xcb509b35ab82487c, 0x1d4ab296d75fe812
        .quad 0xe8f7b1cae28a49b1, 0x114425919973cd54
        .quad 0x33e88a0c68cfcc82, 0x66e723d2c7e366d1
        .quad 0x69c00d8ca1c495f9, 0x869631cdbf6b27fa
        .quad 0xb8ef3b0c7d247f14, 0x03482e29cacd7b5d
        .quad 0x62fd292ffc112df4, 0x6e026cf60360f550
        .quad 0x563fafcb74354873, 0x571a85ada814996f
        .quad 0x545b56998c53336e, 0xaa16d0241eaf3974
        .quad 0x724d70ba6dcb44fc, 0x08543dfff4e5d34b
        .quad 0x926bd5a788606522, 0xd82adeb3725d1439
        .quad 0xef0758e211bf4b80, 0x6c3383167d5fa14e
        .quad 0x86a6b60c207ef6dc, 0x044716a7247b7811
        .quad 0xefa5fe723ed63a20, 0x168ce76f812a208d
        .quad 0xb5ee4c7b1f9e8298, 0xc36216eff36933c4
        .quad 0x13a386df2c7b7629, 0x0dd80cb99fffd9ad
        .quad 0x37b7c5dcda8b7f97, 0xe6fd8204546871b9
        .quad 0xddc404516181923d, 0xc262c068d5abc4de
        .quad 0xf322a74c7cd930cc, 0xf3c0294f2eb88d46
        .quad 0x0e6de8bbe1928105, 0xe80f8ca5483969a9
        .quad 0xc6df262b191ae16e, 0x336b284c42281c4a
        .quad 0x780003d76b4215a4, 0xbfdbf5dbd28f5f25
        .quad 0xf2456d72190660b3, 0x705bfb1f80de1d1e
        .quad 0x51cd4dd3e48ce939, 0xc75fd0bd94cfa85b
        .quad 0xe68b81ac8f6c7865, 0x523719d717d8e0c4
        .quad 0x472a90a5487c4bc0, 0xc42ac8753fdef4e1
        .quad 0x5a8d3f4782ef1bdf, 0x33179378ca64357c
        .quad 0xa12abc71959a3c2c, 0x8f5bc247f254dc22
        .quad 0x6fc801f5cd3ca447, 0x4bfef6aaf1e3bd2a
        .quad 0x63792f92e7effde0, 0x3f6c168173bdf5f7
        .quad 0xa5f56a9a39c70ca1, 0xae6c15cd0d847f78
        .quad 0x92790faa6f246740, 0x8fb1f3182a0e7027
        .quad 0x65008c31ef608e23, 0x3e4d96e0a21bb9c2
        .quad 0x0b6b3d6b781f5c72, 0xdd7fa0d968fbae6c
        .quad 0x411aa9cc998393f1, 0xceab3940d7e9c335
        .quad 0x1b7276e674100005, 0xe79ec8c2882d69ed
        .quad 0xfd9ceafe90552f35, 0x5445616049a76a16
        .quad 0xe1d9991abbf176b5, 0x09c55d5c915f35f0
        .quad 0xf548d2e3ead5a475, 0x536a6d9aee5cb08f
        .quad 0x73da3cde680cad36, 0x28d27dd41e1b59cd
        .quad 0x58160b91b2e5ceab, 0x838fbe49e3ef2559
        .quad 0x3aa70741754ed442, 0x8bb9be7efcb67135
        .quad 0x28a009da319cf934, 0x165e91aa720473f9
        .quad 0x8dd1959fd0164292, 0x1c6aa6c4dbed3439
        .quad 0xd1dad90820370ac5, 0x09927016005f3326
        .quad 0xca8bafc78917c646, 0x926e74ae5ebc012d
        .quad 0x644a79a821befd33, 0x198837b5eebae037
        .quad 0x7e613c3c4421fb43, 0x133db16590b0948e
        .quad 0xd849a08f448ae469, 0x1cbc8a180a1196fd
        .quad 0xfc0fc3ac8bd1f7b1, 0xb0f47265e3ee318e
        .quad 0x205b040082c36c80, 0x69929ac3c19e7ca2
        .quad 0xbd7f39edaba8bdf9, 0xd4bb6ad0faf478c1
        .quad 0x2cdbf8b2de7a9205, 0x0c2b33c3aeddd0f9
        .quad 0x4798e75469ee6b83, 0x5caf261ca4a5addd
        .quad 0x2b792a196f76c07a, 0x20f9cddbee3642f1
        .quad 0x5768f4e11368a4f7, 0x5468dbd13f967f9a
        .quad 0x40a08c5daab90566, 0x9820b63ab0a982a9
        .quad 0x0655818e74ca83f3, 0xe5b4dedfb2e118dd
        .quad 0x1be81fdedbad335d, 0xb75262e45ab861b3
        .quad 0xeb0e2b1e18df9b83, 0x626d4da606b9332c
        .quad 0x8d82cc9da71734e4, 0x41a508ddc745754f
        .quad 0x99d93b6071c74923, 0x04bf22cb157b3224
        .quad 0x4297f1ce71781976, 0x6493692b5b6b252c
        .quad 0x91f96324176e4c6b, 0x29c904010ef5b6f8
        .quad 0x3f2a4ab79251293e, 0x293b8a1d70e3a252
        .quad 0xee1b2dee4d8daff7, 0x8f0115099fe731da
        .quad 0x1799a5a1b62ba6c0, 0x5b6e1631be9c15bf
        .quad 0x839ac23f80b7dbce, 0xbfd29839cb8a1bf7
        .quad 0xa0b537357cfb0c21, 0x935be3ffdfa6128e
        .quad 0x1307a767d8dde197, 0xd40ebaf06a9f5583
        .quad 0x719985266a78522e, 0xed6799828e274dfc
        .quad 0x0d7eb49c27ef0771, 0x3e63f27f8d3fdb08
        .quad 0x6b66fe15ba976a15, 0x33db160e7fdb3eb3
        .quad 0x222d0fc515cb57e8, 0x23cd75127c81ee44
        .quad 0x73411893f6896a4b, 0xc526ecd9c2ecfe14
        .quad 0xb0dddd714731698a, 0x7ead50bc56c6441b
        .quad 0xdd18505535257605, 0x2bee05e8db706862
        .quad 0x506616ab0532435f, 0xc46cb16da8e1a84b
        .quad 0xcaba1c43ee5d19be, 0xb284621ea40dd7fe
        .quad 0xaf0aea0553739ee6, 0x76bf51972be4e7eb
        .quad 0xb22699abec867149, 0x052be22606664bec
        .quad 0x4a51b945f37c0193, 0x09419857f995ab5d
        .quad 0x649f163ae28856e2, 0x0cb9045f5b3e6bc0
        .quad 0x2237329b592c5a9e, 0xfb73ac0250857ead
        .quad 0x01b98ecc937edb25, 0x84e7975258b09ced
        .quad 0x137fecc4fe04855f, 0x1a4170d6c93ce43e
        .quad 0x5a27e28727409cf6, 0x2cd52e6a3266a9e1
        .quad 0x4680a23bedc0b8a1, 0xb89d0c1d4f48d2fc
        .quad 0x05bacb466816ad80, 0x4873a3905e5e0fc8
        .quad 0xcf6ab797441fb346, 0x5d58da50d2089e75
        .quad 0x6a4d0534bd73fe4a, 0x9467d31e13e46993
        .quad 0x5cdada73058d374a, 0x04d4704e37c3f3c8
        .quad 0x3e242628893f93ad, 0x5099651bec92fe1f
        .quad 0xba3a66195d75ad8c, 0x7ccdd01fe1d158b0
        .quad 0x65dd7b78ae0070f1, 0x697f817adb0d2155
        .quad 0x8d9f604d9ad9472d, 0xc2784c3746081970
        .quad 0x7dc848181a2d6bad, 0xecbdb61e03e3cc90
        .quad 0x974c2dd823f77270, 0x4b310924983efab3
        .quad 0xa411bd0620746922, 0xff477b8d9f51e0d7
        .quad 0x3f7554f89bda742c, 0xa104ba47b6775dbf
        .quad 0xac2c9afb3679eb7a, 0xbad1a0066be9e09b
        .quad 0xe57de4ee7e7042cc, 0x80c1ccde215dff07
        .quad 0xab0f956ffb4152f5, 0x81d9c5438345170f
        .quad 0x02216d34fa6a2cfb, 0x57d9847786d4010d
        .quad 0xfbfd8bc5e16e9c36, 0x6b2804e09c8f1396
        .quad 0x606644123c310e56, 0xa840182bd8dc1892
        .quad 0xf70e63ea1f0d803a, 0xd0e2a404912a1b0e
        .quad 0xa118864c8663d056, 0x02ef7030c08feda2
        .quad 0xe376bdc7e3a49cd7, 0x39bc7fc2ec210a33
        .quad 0x6cd142750e10705b, 0x77ebf2b04654e983
        .quad 0x9ab3c0bfb25b37f9, 0xd7f89c6acb1c95aa
        .quad 0xaeb764bff4db796b, 0x9004b8b423336e6f
        .quad 0xfe46df19bbe8ae2f, 0x6e64e017e408e0b6
        .quad 0x3c87bd5d094c2399, 0x4f02c4588ba68164
        .quad 0x59740f237ab7d4c5, 0x518517a959b6dc63
        .quad 0x6168912cb27503b2, 0xe8e7b3947ce88c1b
        .quad 0x029b88bee8f6ce73, 0x388dc3a4ae591de3
        .quad 0x4918284090df4bc0, 0x78e0fbf86ca9d47d
        .quad 0xccc428853a0fc482, 0x472e359e8f8aed72
        .quad 0xe6eb53c80162d31b, 0xbecb97386c23655c
        .quad 0x5a321d3ff04f5e6f, 0xb909337b8ec097ec
        .quad 0x3603fed336fde6dc, 0x7d11c64d13dc04bd
        .quad 0x922eb2dc21d9c691, 0x8a6c3c9f0bd087a4
        .quad 0x17b749edfd69ea38, 0xebd38c1a24bde92f
        .quad 0x2af34ab7ce45bb99, 0x1eda317f3e26e4f0
        .quad 0x231ac92c3ba5bb28, 0x8c571cbaf997cfb7
        .quad 0x1e86a8f7c65ed332, 0x8efa6e8f70afb956
        .quad 0xf450db39431151fd, 0x303078243a641e68
        .quad 0xdde582e665cf499e, 0xff876f80fc2ff6da
        .quad 0x2b30abdd5362f8e0, 0xa50d7386d25056c0
        .quad 0xa91a158bb1d36c18, 0x093e03edd46163ff
        .quad 0x253413c8abc99e90, 0x363ad359c4b74dde
        .quad 0xa83b77b0cff39251, 0x41b344f9b1ab5236
        .quad 0x6d78f01346b3ceef, 0x4f1bb2b62381001d
        .quad 0xf2a31ed2dce7060d, 0x3f361416ab89feca
        .quad 0x36276be4fb1cafb5, 0xb2c127dc9dcbda2a
        .quad 0x2f7e3793b19b4875, 0x9429d23fb4615226
        .quad 0xeaa5618e7b08443e, 0x5cc9e7fdd7d76620
        .quad 0xe6a2dd35833422a2, 0xf0f5f3e3f8f67e52
        .quad 0x8b45b7a08446861d, 0xa06b042ba4deae13
        .quad 0x4f22eed5381537f0, 0x24450b3b1ab40505
        .quad 0x3e36b89002dd7617, 0xcea1cd4ca0d6ff9b
        .quad 0x6fd1acbf35b3e0c5, 0x8facac080637231c
        .quad 0xf1e98e17bd024ae0, 0xe48a4d8d7bb77427
        .quad 0x397be3aff0db5886, 0x3282eebd20cb144d
        .quad 0x8da64ed766d33eec, 0x782f33f75764278e
        .quad 0xc6dc294a165226c7, 0x07a54b22b8847895
        .quad 0x12a8c713bde7d53a, 0x50f33f0cecb65d27
        .quad 0x93beab037c195582, 0x2202384f80621100
        .quad 0xcd7c1d1cc38e0238, 0xea89c0928f9a404d
        .quad 0x19004a8f0e680167, 0x749d799be312c161
        .quad 0x4a54b4bbc91022e0, 0x7eb0b1281422988d
        .quad 0xa0026bc38621a54d, 0x7a5e244a89290eba
        .quad 0x97ee9cc33d88b5a8, 0xbef3dcbaaaf70319
        .quad 0xb4fc2eb750c29ef9, 0x53f5fb8a9556b083
        .quad 0x25c38e0d7a6176ce, 0x1d43e359047d5b29
        .quad 0xb6f9fa280aa0d709, 0xdd324b4e163b0afe
        .quad 0x6f40e3883f452662, 0xc35e1da2a9ec0111
        .quad 0x071b00c1a7be76d1, 0xebe6499a64dc0acf
        .quad 0x13ebe130b5418a66, 0x66fb1f5fa9804601
        .quad 0xc4c89bf8ac5860d9, 0x9451d9c29b3084ec
        .quad 0x821332fdb33f7d43, 0xc318aeb3c9f70f6c
        .quad 0xbf8d41d71a817527, 0x5a0ecc4c546cedce
        .quad 0x9355856fee4cb3f1, 0xa0b922d9f18fa8d1
        .quad 0xadf13637b6ba19f6, 0x96f54dd073c45c90
        .quad 0x420448d9d8261262, 0x903cd2064dc2f523
        .quad 0x1a307457abaaad64, 0x3eef0cf061dbd3d6
        .quad 0xfd8eae5a235336dc, 0xdc050cb31aa23e65
        .quad 0x0d508d78a24a9bed, 0x0702cb62940e16a4
        .quad 0x6066c5ceb2ff9833, 0x04bf8df34f8cb524
        .quad 0x44fc801e035f2e4f, 0x4aa770d433f93106
        .quad 0x2493654308faa7d0, 0x32276202d9791e6d
        .quad 0xbadede1cd179c5a4, 0x500d870a14d01bfc
        .quad 0x89c12430e5114c77, 0x98f4337c488189da
        .quad 0x270ef91cda8fe835, 0x1f0690f6482790c7
        .quad 0x06e1f47854752f85, 0xb88b47a6ae93ce5c
        .quad 0x0ddc2748ae7c8ffb, 0x0621bfb0de1a9e60
        .quad 0x8b9963aea9c07adf, 0x59804a8e7e7f3203
        .quad 0x64ae493a7369d33f, 0xdbb79b5659819941
        .quad 0x41bf3a17f24aad66, 0x4db7c6fd91b26f5c
        .quad 0x0c92c0f9c083eed4, 0xca8446b9b84efc50
        .quad 0x1595dbefc7eec81e, 0xf2a02ece3b9133da
        .quad 0xcf7cef269f40af72, 0xd3899fa304353981
        .quad 0xabb31bbca2f12806, 0x6b68b1afabdbd4c6
        .quad 0xde920a3e0f65c2b1, 0x1d8c2eb0e6640614
        .quad 0xb57fb670bcbba832, 0x8e3ea7e4c379f586
        .quad 0x9960d83100907086, 0xc41cacace81bb906
        .quad 0xe822814761fe079f, 0xfab2c69c0c7fbd0e
        .quad 0x654e09805639b2a9, 0x15f6b9890a2c2452
        .quad 0xaea757b417eeb6f6, 0xfce9ec63610f963a
        .quad 0x027e0fde3243a9aa, 0xdf56b36593c757df
        .quad 0x7acd06eeec2d71fe, 0x49e4f94816189ac1
        .quad 0x6306695e4b4cd621, 0x31b52f0a4817334d
        .quad 0x24980731b91f684a, 0x355b015f02de539e
        .quad 0x8a7e12bbf868bc06, 0xa377e7993519f0ec
        .quad 0x0456fadc3c75c809, 0x0399baa6b7f8b2a9
        .quad 0xc0451f37366178e2, 0x3c641e63717281b5
        .quad 0x5b9d7dce81a5284e, 0xd80c38a8f69ab114
        .quad 0x55dec39a3c0c5051, 0x40f5f26d08eb21c8
        .quad 0x90693fedcc2b5262, 0xb57f72b5d3e3f9a7
        .quad 0xdec7a5f4a92a0d63, 0x5dfea3774687a4db
        .quad 0xe692dc22ee20f36c, 0xe209c3bf78726bf0
        .quad 0xfa2987a9ed8543ec, 0x3ca1cab430f84ff0
        .quad 0x751017fe7b218fd4, 0x535883646b45b040
        .quad 0xf3377e8dd6f7cedf, 0x7bb2730546ba24b6
        .quad 0x7775981a9324898f, 0x9feb92abdd494b5d
        .quad 0x15e9162411133b85, 0x8457b73b50a429d5
        .quad 0x555965ba9934f1dc, 0x4e9193bb7f7e8db6
        .quad 0x199cf3deaabb9eb3, 0x993b4ba0d0f53afd
        .quad 0x4f6d06a770943801, 0xe0e9ecce421616a9
        .quad 0x263bae10f141174a, 0xa353a36377d1e827
        .quad 0x13990183dd741fc0, 0x63ee558cefcc2851
        .quad 0x2b59a133277d295c, 0x35d643341051bde7
        .quad 0x51c3e6bafdff3c4a, 0x1e4fe81aebfb1a26
        .quad 0xcd2ac8c8e027f95d, 0xeb3843a39776215d
        .quad 0x554cced8f259d38b, 0xb1be3bd734c8a976
        .quad 0xb679e6d9d39b1e5b, 0xeacec54761113a1f
        .quad 0x86895e8d4531e2ca, 0x685f3e85162cfc19
        .quad 0xa1a387b95179cd4c, 0x7df35d864c3a8288
        .quad 0x9b06dc19f3a61f1c, 0x059b46c1f584bdc1
        .quad 0x7d986361f228323b, 0xb5f52eb838b03c14
        .quad 0xbd66e6113e4efec2, 0xff75ca902d2ebda9
        .quad 0x73616b6443eb4e90, 0xfa4a524ea9f0b410
        .quad 0xee5c8102be241df4, 0x0f56024a4d0a828f
        .quad 0xd5b3ba2eab21382f, 0x6caa838c34784514
        .quad 0x0bf31542ed649343, 0xbc57ebaffaa83187
        .quad 0x0a45c31229b1e242, 0x9c2766d61fedfc00
        .quad 0xc0987c876abeb898, 0x3adb7a0535d106bd
        .quad 0xf0bb41f2ee07ba73, 0x4d8d32fa97290a45
        .quad 0x6ec094d69d4e93d5, 0xd58984a638a14c61
        .quad 0xb9bea348e0b8be5c, 0x26edada6795a8e93
        .quad 0x4f6e81e673a26b4f, 0xab0f86bf1141636b
        .quad 0x104f871530abdd06, 0x6e3ce073eef61537
        .quad 0x5d4e70a4d95e790d, 0x5c274f2e305d8f56
        .quad 0x07b2c0b8817360fe, 0x239cba078d8db749
        .quad 0x190477f59fefb8af, 0x425c728f58c09568
        .quad 0x22639bb3196c1cb5, 0xe16df2dc1987f21d
        .quad 0xc5160347dd0169cc, 0x58f6c9196d0207cd
        .quad 0xc00e2710c04e2d36, 0x12b374e8e4ac4c39
        .quad 0xdf8446f58962bda0, 0xe98f916e56a028f5
        .quad 0x27a9b37ff7fecfb5, 0xfd931e701f351cf1
        .quad 0x6d9e2a801f983bef, 0x15d51f62924abdd5
        .quad 0xc9c953d08375da79, 0x5adcc9c8dc5467f6
        .quad 0x6712ece1a7988c01, 0x09ea1364f7b4983f
        .quad 0x573998a1c362fd93, 0x905d98fa8abf8ce1
        .quad 0xc4eb7c4f5e53896d, 0x34d04c7a35dab23e
        .quad 0x02bf648278a192f8, 0xdde908a0a60f5621
        .quad 0x4dc637e1c6487e04, 0xec00e31628e1562a
        .quad 0xbbdf63e8403344f3, 0xbbbefde3879cf62f
        .quad 0x2f67968441067bb3, 0xac4a993cc19968dc
        .quad 0x0af7d387f08c1a54, 0x9276c0269b05441c
        .quad 0x983f5e2a115d5315, 0x439d40b4395ab516
        .quad 0x46830b684116ec34, 0xd67f1b1f14f355e6
        .quad 0xac0648afbbafbbf4, 0x7a63476d440e8d75
        .quad 0x4191ed786f0ecd0f, 0xc595e039e55f877b
        .quad 0xef489c7ad0e1f331, 0xc67b1095fcf1f390
        .quad 0x41386e5e19744135, 0xe65ff5adbba897a2
        .quad 0x532e7f15939f5f20, 0x36c75f846c9d9549
        .quad 0xd20c9723a8d7a56d, 0xe4f0672550bdf04d
        .quad 0x978a412c7f350f33, 0x7138e9408cc2f998
        .quad 0x69d071fa3ea6d2ff, 0x5cdb6d64740a43ee
        .quad 0xb186f5631c3df0ca, 0xe55b0bdb394dd657
        .quad 0xe270adc5d3b83dc0, 0x99ee4728a7a4700a
        .quad 0x598b7930c8c0f0ca, 0xcc5e7d425678b3b0
        .quad 0x4c7061c20a113ae7, 0xba3c7ab9f71e19e6
        .quad 0x5c940fe21267c95b, 0xa079f41d0a9a4137
        .quad 0x35c3715dd517135c, 0xe8a9c29477f7d579
        .quad 0xa9690a1f4d0eff88, 0xf98185740f20489c
        .quad 0xc3f6496536341cd5, 0x95d5f800339565f5
        .quad 0xe5ce2943de18e398, 0xd5cf1b46996dbe7d
        .quad 0xbeaf37d28db3adb3, 0xa0b1f6bc22720a17
        .quad 0x8347b9e1f7b49814, 0xa3f96818c40fa094
        .quad 0xe9abc04aaef1292d, 0xf1301fa0e57070a8
        .quad 0x6d7b9cb5aadf0208, 0x73fc50eecdf7f486
        .quad 0x60df99323dfeb1d0, 0x90803acf760f1021
        .quad 0xc171c229ebcd1fbf, 0xb4f0aa7c285faac6
        .quad 0xd5d6a45987cebfbd, 0x81a7c630fdbc20c2
        .quad 0x6804b9c112ce826d, 0x7ddaf7f3d1749701
        .quad 0x3483ff246b0e6b4c, 0x519cc68742f9faec
        .quad 0x5190f807c0260062, 0x95273d1d4b0c9581
        .quad 0x685f5aaa132ed088, 0xc2265a9a9879679e
        .quad 0xe847718249bbc676, 0x4ece4d42da3b0a26
        .quad 0x66a71fcffe25bc71, 0x40389f8ca6bda9a1
        .quad 0x0da0a8583effc3fb, 0xe7e166d76cb05f77
        .quad 0x89102012b4897dc6, 0xb8ecf9254089213b
        .quad 0xbbd4217d0cc7cb3e, 0xb393d3b6578b2d92
        .quad 0x75053dcffe29e729, 0xef5a9b60d7c37e59
        .quad 0x585efb0e12b6e093, 0x4954c65b424026d1
        .quad 0x1d50baf5ce419d27, 0xfdbae5803d9d7b26
        .quad 0x83365194cbea4f71, 0x32e4c584386cfcdb
        .quad 0xf9f806753dfd4628, 0xea9866571e1a0f76
        .quad 0xdd4cf164c36204e0, 0x7b0f58e6093d5082
        .quad 0x9db53cd53a94c9fe, 0xb2b485407e036401
        .quad 0xb3f68d8fd47c9232, 0x1af94fe06e10fcd0
        .quad 0xb0c6fe3d54be6641, 0x8d22bba2c7ae5d01
        .quad 0xc571546f1a15d43a, 0xba4272bc03031e48
        .quad 0x9d86c1bf7f91f262, 0xb2ea38012c70b4b2
        .quad 0x738bbfa7b359a853, 0xca8488b727b1f685
        .quad 0xe6ab5a63396fdfcb, 0x2beb241e553c7eba
        .quad 0xaf564274223e74f5, 0xa158e971d65a4039
        .quad 0x36bc6cba38aba228, 0xeab6cb91322aebdf
        .quad 0x91e231aea2e37c61, 0x6e68275a911d203e
        .quad 0x385bae306036dd9d, 0x0c0acf550da4a30f
        .quad 0x7fdb24be5d4b2fb6, 0x608e8510cba14488
        .quad 0xb8fcb2d770632b15, 0x32e7e2406d65dcbd
        .quad 0x68393e8ef5a2c574, 0xe3808c6f72fe9275
        .quad 0x75fb3046970041b7, 0xda14af286d8870ff
        .quad 0x7ccd05e81c5ce670, 0x0ee3d2f5f7add1c3
        .quad 0x07086f78231e5ca9, 0x904231d55a1eac11
        .quad 0x365d63d607cedeba, 0xa1690606cbce0e0e
        .quad 0xe2602071f938ef61, 0x1eddba1d50db7049
        .quad 0x24a80dac41bd0c27, 0xc5232ee8dec53e7d
        .quad 0xff320e2ececeaa6c, 0xdce34bd510fcdcea
        .quad 0x942d9fa0b574c390, 0xdbd0a541979fc5c7
        .quad 0xec07fcd11f46e0a6, 0x199e7d2673825d44
        .quad 0xe9ddbeca6ba8c6af, 0x07885e8ccffd4a24
        .quad 0x028892c876756180, 0xf7a72b829097a971
        .quad 0x642c09bed9effa7d, 0xce5982ea144811bd
        .quad 0xf269768c5c9be866, 0xde5128e416dbe07a
        .quad 0xcf40bcb98be19dba, 0xc2ee7d056e4ceafb
        .quad 0xdf5b6aa636c066c5, 0x01ca583e1a78551e
        .quad 0xd8a3af7230615779, 0x0025d0ed92ab1980
        .quad 0x8782bb538be75d98, 0xa686b4bfc668a975
        .quad 0x8280876ec9bac4be, 0xdcaab54bd61ca1da
        .quad 0xa63cf5e0afbbf162, 0x86d685deb70372f2
        .quad 0x9229386e3bc48746, 0x94f7318677d4339b
        .quad 0xd74a5410f0700f9e, 0x330f9a0262025fcc
        .quad 0xfd2bf12978467213, 0x63fc7cc1a25bd6dd
        .quad 0xdb15adec0792733f, 0x0ce84db6bf0480c9
        .quad 0x9520a69adff54201, 0xf49ab8531c28c339
        .quad 0x4733f771e811204a, 0x8992003e11dce475
        .quad 0x3e0131c89a1dc6b9, 0xea4894411fd87bba
        .quad 0xa983832381e9c91d, 0x0ad3d00a09da2ea0
        .quad 0xe87fc5bae5086419, 0x9154247af6fb0dce
        .quad 0x8df3fda4a8811022, 0x8970fa46f065f2b8
        .quad 0x5b8a29eaf868ed44, 0x7240e48d0b0b748c
        .quad 0xb69ae7bdf06ebf16, 0xca468f9149744f7a
        .quad 0x0f187d5c3973eeae, 0x8d477599dee05329
        .quad 0x4b22e5ec9e99aaed, 0x208d7682945da53b
        .quad 0xd8dbf3cc3fceae95, 0xc2987d102e122392
        .quad 0x0a1b248674b72de6, 0xf491e084b9b26553
        .quad 0xe6c6d104b8c62aab, 0xa3eeb9e1b15384d6
        .quad 0x7b0572df31c5a256, 0x24decd67367d8f84
        .quad 0x75bd8d56609fd703, 0xc7ecdbefc492f0e4
        .quad 0xd733e039f168d416, 0x697f47ce71bf4994
        .quad 0xad15aa67ff2be832, 0x044ede9dab9fdeb3
        .quad 0x07f3a4c1454e4f0e, 0x70e91474dc47b175
        .quad 0x52e860a05af11e49, 0x4f682b235e6af1d4
        .quad 0x4a6108b78e54c67f, 0xc6158fcac05d9007
        .quad 0x7e533da8d608997f, 0xf89ad90c17518248
        .quad 0x8a8473d871615f67, 0x02c8715fc722dc09
        .quad 0x572572183c5a9b1c, 0xa5f4332a7cca77b3
        .quad 0xdb0cce76ee1e2e5d, 0x6d01afb81b4295a1
        .quad 0x047a2e0730dca6f3, 0xf5e73d0558b582a2
        .quad 0x89c209cdb00fd85b, 0xb456e7c2272f6d59
        .quad 0x9bdaf863d49fbc95, 0x3a21115058e74ee8
        .quad 0xb4ff9385ebe1f2ca, 0x047addd8fceeb4cf
        .quad 0xb273d0e1f6ae411c, 0x5d9bff3a35661a4b
        .quad 0x0cf6e66f83cae527, 0xcce8df956243f5a7
        .quad 0xb6a2c9646e5058af, 0x32e1e721aff5b66d
        .quad 0x996833060e182c68, 0xddec5c6d3eb8197d
        .quad 0x235eef5c64d7c405, 0x05b09ed567272758
        .quad 0xd1e4dd14d4576ae0, 0x3aced090aeac1ce4
        .quad 0xf035ec209444a04b, 0x2a107d2f0b109408
        .quad 0xccd842a0c691f062, 0x6122a0a179323060
        .quad 0x712b9257528969a9, 0x2d1d1fee6b623fa5
        .quad 0x362a425e0f374be2, 0xcd0d7d0c72141328
        .quad 0xe23c8bbcd04ef3bd, 0x786d460f35266086
        .quad 0xbe40077afb7a1b27, 0x4c362b5d6bedb11b
        .quad 0x00c777eafef25181, 0xffc43f992390933b
        .quad 0xc10c1f231f98be18, 0xc21a0e92a80858a0
        .quad 0x0dd7aaef12c12cde, 0xf2d80c7341cc8ea3
        .quad 0x7afb4dcb8296fc5f, 0xcb46029f6d28ecad
        .quad 0x6583268966e07f20, 0xbeaf1e17d7655428
        .quad 0xd80c693bf7dc74c8, 0x8c0a60fcfd5fbd81
        .quad 0x25e2d0fcb3471541, 0x66a9d8c2f1d7063d
        .quad 0x68f311a74e1a1c76, 0x624608891129364a
        .quad 0x8693b658cddc88dc, 0x5f60aa710bd638e8
        .quad 0x28f45deb0dec2455, 0x7ff86968edc15ae5
        .quad 0x1ff8efb22030fdb9, 0xb1bcec0b370ca7af
        .quad 0x50e42b9f2af096d0, 0xb8adb95f6c4fddff
        .quad 0x1d68ccb62f53f331, 0x2bb7c731e6afc535
        .quad 0x73eaa727e9ad7ebf, 0x90c562fae4a17396
        .quad 0xc825d4e3a5d2671f, 0x347dc498837b4508
        .quad 0x0bec4c8ad233ebf3, 0x0bb27ad33bab7194
        .quad 0x419f91d33b845246, 0x33d9701b1f306fa2
        .quad 0x7281a44555de68ba, 0xaa897b2fc5bc3208
        .quad 0xe307dd7868308904, 0x812f782cab58a1e5
        .quad 0xaa1fee5fa1ca5f90, 0x95be2ab3d5c2d6fb
        .quad 0x067a62af31ce57f3, 0x8187cb08f3872a74
        .quad 0xed4d444322a83593, 0x4e860610b27531fe
        .quad 0xb6674df7abf9348f, 0x88518f3f26178324
        .quad 0x3072061ea4d5ab60, 0xff378a6e582b5082
        .quad 0x23ac1d9a5fc2a2b9, 0xd537a6255cdd27ed
        .quad 0xa2fe02c2c82a3349, 0x384c0f09c6581733
        .quad 0x2a4b96bcb865184b, 0x56cd40445be4ed27
        .quad 0xaf6a61a8fc9235b2, 0x65fcb1f1e0bfd703
        .quad 0xa2301419e98c3d09, 0xd0c6a8cfb5dc5f3a
        .quad 0x848c4727cf019b1b, 0xe43f860edc317170
        .quad 0x4ac46867ec8ea03c, 0x6f3f381ddfc7604c
        .quad 0x3a6f5b30c4f81ae7, 0xe88c7467f0b1758a
        .quad 0xae72976d87e6f1af, 0x59ec332e2140c5f8
        .quad 0xef95e30d573595d5, 0x76a7fcba8d7d7b45
        .quad 0xc411c241aa2deb97, 0xcebb8a804b8caed7
        .quad 0xc488ad8ea749b165, 0xc669a1fc00c77a61
        .quad 0xea283d568948d953, 0x62fa0ec451187440
        .quad 0xe05eb8c98165fa39, 0x072e84efa3275326
        .quad 0x91ce84f666d490c8, 0x957cf858db61f3af
        .quad 0xb521b1ce888129b7, 0xdca608226a94af93
        .quad 0x7b28a7daa3c488ef, 0x86d90023deb45480
        .quad 0x7d22f14ae34ebf25, 0x273adf7f2c067261
        .quad 0xcaee208a5c0549bc, 0x560d75d6341e5654
        .quad 0x61778f4336c8cb80, 0xc49e8b0891bed150
        .quad 0xe07e81a102d9e007, 0x3ece157902ef4314
        .quad 0xf15a446f025e2c36, 0x875b7574150e2493
        .quad 0x99334e037a259088, 0x1d21a05f334a644b
        .quad 0x3953c8153feb7f3c, 0x678af3403b73cb1f
        .quad 0x1f93ae10522d941b, 0x26a648734ba1627e
        .quad 0xeb1c72121630376e, 0x845586b31937dc85
        .quad 0xca1116a99704047a, 0x4e1b47d51a603c7e
        .quad 0x7c110761a08db532, 0xcf5f2764af099177
        .quad 0x8b48c9ba336f4c13, 0x48ae68312e24d9c4
        .quad 0x794f157467423642, 0xc63cc5f1cdaa66c3
        .quad 0x692a59eebd53758f, 0xe5736abf05f97988
        .quad 0x816295fda1ed52d6, 0x679ed8693054c7ca
        .quad 0x4334d7f1d25e4f73, 0xdc14ad604ad705f5
        .quad 0xf26d8a12602e768f, 0xfc68e1d92e97662b
        .quad 0x3825e9a2ccddc433, 0x3ed1cb83f8f12cf0
        .quad 0x885ac0d62adcecc9, 0xc42bf9e76a4713d1
        .quad 0x24014727d8a735c9, 0xbae635c8d5c3d0a7
        .quad 0x8a5d1f3ab29267e0, 0x5b5f4eae5b4fda7d
        .quad 0x2f3a96d5ecab27a0, 0xc5f8714025546576
        .quad 0x4d94af80fccad105, 0x348b4da05f6702c8
        .quad 0xdf4dd3f8a0110432, 0x78e644b266264fc5
        .quad 0xcccdc704273d077f, 0xe3c2f9c5c8bdbd2c
        .quad 0x54d32c4ec6477f1e, 0x9c30b1d711790b06
        .quad 0xe7baee047ea45af2, 0x2590cdf7e3cff805
        .quad 0x130c688c60f58383, 0x34198f3f2ffda899
        .quad 0x445c392877323e34, 0x74db7d98c46576c2
        .quad 0x95049ec7bc646797, 0x0a19a73587ac1953
        .quad 0x5065571108855d19, 0x54395cf8e5ba5555
        .quad 0xe9b7fc6f02e57d25, 0x3ff35ffe74ee6924
        .quad 0x61f2ec2e1d91b66f, 0x5efd2a4b103df79f
        .quad 0x6f8737c9df1e275b, 0x2b6d7206efd3c63d
        .quad 0x9830cd0b34f2277c, 0xb8cfe3c57a2a01cb
        .quad 0x7249d9231f1d6ba8, 0x740a9dd867706e0d
        .quad 0xeae90b3e81ed5538, 0xd634b9e973aa9efa
        .quad 0xbdde9701d0085dd7, 0xbcae9314e0b2e42b
        .quad 0xe202cdb0d223442e, 0x9e9dbc09c85a4444
        .quad 0xcbdc1b1f2d676136, 0x8befb5d3e210f57a
        .quad 0x8a900166f1d43817, 0x3851f2b51eed2b7c
        .quad 0xcbd61452164ed27b, 0xff99058845000c35
        .quad 0x4dcf3aa595d0db98, 0xb6a20e9dafcc568c
        .quad 0x8d6763e44e3a8d05, 0xfa96fa79d2bb5d5a
        .quad 0xe150662f51927552, 0x66df172fb069016a
        .quad 0x56431ee1c8d542aa, 0xe107cd9c088c1e44
        .quad 0x453608bd81b29e86, 0xef76181009514e0b
        .quad 0x6a1678c2c31d317a, 0x1b27a3bc0e6c043c
        .quad 0x61baad23b4a9b370, 0xf7115168d45c064c
        .quad 0x77d5a1383d0fa71c, 0xe1e9cd3ca2831ed1
        .quad 0x5ab3d4f5cab37fce, 0x742c71ad21d5f19e
        .quad 0xd1b93442c1aaf04f, 0xe399da509a7dfda7
        .quad 0xced76c4777ae93e9, 0x3baa9895386e4038
        .quad 0x06a2ea0cdbd5b75f, 0x408cfa336cbde583
        .quad 0x1b2b7d28f14370b2, 0xf7fe45a1544a3b2f
        .quad 0x830fb6463b6f845b, 0x21280e4d7fa76076
        .quad 0xc7432467c14dbd06, 0x5a922081023cda75
        .quad 0x7ccb0ed0fa52a6f5, 0x19b5f6c787a5a794
        .quad 0x98ca8c63e4498243, 0x2e5725c9420de9ac
        .quad 0x6056bf90f66b130d, 0x589876b31b0f7a5a
        .quad 0xe8f8427563bd1317, 0xc0013d78ceae09f6
        .quad 0x1ac643929a563bb3, 0xb6052ac6a444d10f
        .quad 0x64b2dec42fa657cc, 0x047b6d0d582ad1ac
        .quad 0xc50ab171000c0c86, 0x75a7a6ecfe5bf35b
        .quad 0xe6bacbe5535dda1a, 0xfe476512121c5e7f
        .quad 0x804e7d419db801c7, 0x08f7d25c093508f9
        .quad 0x8b56062a4521648f, 0x86df4ee6fd88f96f
        .quad 0xadea7ffe1b8bd9cf, 0xb4b55fd2236744d7
        .quad 0x0cb266c4ccb184e7, 0xcbee6e381c460f00
        .quad 0x25731c75e356e1b0, 0x53baad3e59fc583e
        .quad 0x48f19ae16b37faa4, 0x7b425ee513181718
        .quad 0x410781f894520aa4, 0xe3ad8e2ba06e8d2c
        .quad 0x0b2ee92e164f25ae, 0xf6d28a9543eabcd3
        .quad 0x320c031c3fc14c43, 0x865757452b900a8c
        .quad 0x4ebb7b1fdec5e637, 0x6bd5c813966a319d
        .quad 0x4108e1ce2c552b49, 0x267c979e3e7ece78
        .quad 0xd0919b6a0ee9438e, 0x5dc2ca0e5a96de63
        .quad 0xac4e159d16f7fd48, 0xd41a4b684df63203
        .quad 0x6b41d1ee4c983685, 0x2f155e0aaae11c93
        .quad 0x1bdc22ec2766c804, 0xd5db1fd3993c50c4
        .quad 0x9c37de8ec0b87fa9, 0x7485c84219db8f4d
        .quad 0x483a01a178a36383, 0xebd5e2f859c92a38
        .quad 0x39003bd8c3b1c0c1, 0x56394c520e1cc36e
        .quad 0xde801456df3a6cda, 0xd67c5f15d97651f7
        .quad 0xb7efa47094326596, 0x485503a64801a9cd
        .quad 0x5762aac070f8045d, 0xa3b1edf3de7beead
        .quad 0x08e9e689898f893f, 0xed5fc70eff79c325
        .quad 0x34baa5416dd01d89, 0x3b40c21771a246c5
        .quad 0x7cd2aeb6736f5164, 0x862cc587aabd78f4
        .quad 0x6fbc8164eaafb199, 0x6c706dc3ce9c09ea
        .quad 0x55a6c95c1f74bfee, 0x616e40be435adf22
        .quad 0xc3a7d52d87c5d157, 0xb19b5166b6252949
        .quad 0x1b0def7af1578afd, 0x82b473e21a07c0fc
        .quad 0x3ee030ed8b2a1cbb, 0xc9318d29e992c22c
        .quad 0x770656069c048b8c, 0x7c5701bc379dd550
        .quad 0x2c2b0a624af64b5f, 0xe5f33acd4cf088f6
        .quad 0x2b3bcb773b80bb94, 0x3c80f7145e93e01e

// Row for block 7: 64 entries, offset 8192
        .quad 0x1a8488b2098442be, 0x9a66bff6200b70ea
        .quad 0x72f611cdb5f80abf, 0x2e16c864ea11ba21
        .quad 0x17ec1b0bcae7f995, 0xd8ee43a5fe523ba7
        .quad 0xa854071fa9648682, 0xac14847365fee7e2
        .quad 0x6d726d7346c23e57, 0xf11ac02529e05dde
        .quad 0x9caace3791ae9a1a, 0x23140ab57575d495
        .quad 0x3c955f14ba1777f2, 0x2973218f3faa6606
        .quad 0xaa14cd4d69fb78a1, 0xa644cd9f9d1465f8
        .quad 0xb9b35646aabeae9c, 0x9b60542ef54257da
        .quad 0x777fcf293fe900ae, 0xdd76637cf6397ae8
        .quad 0x5bbcfb7ccb79da3e, 0x876851c9a6d3ce78
        .quad 0xde552c7ee368f8ed, 0x6f8c8969afc172b2
        .quad 0x5cbb2febe9ff52d3, 0xe1a36d33e4b1475d
        .quad 0xe9ac5747868e99d2, 0x558338c7e502a4e7
        .quad 0xc3c2ac3b33fe3d1a, 0xe5b1ed5755dbae07
        .quad 0xd5c5594f3432921b, 0xe8b5c35b6cf213f8
        .quad 0x5cd7dcb70475931c, 0x2dbb2a3a9b159b87
        .quad 0xb3771252d2c75f6b, 0x1cb9e9543c37a9b8
        .quad 0xefde164c5f53b07a, 0x068706949d38abf4
        .quad 0x0c55598b3d283ecf, 0xc61e98335233f74c
        .quad 0x3fed3109f0ab5fb8, 0xc4838198363101d6
        .quad 0xb89598fd51b52d4d, 0x53abaeeb4240e9fb
        .quad 0x0bd9347ca91a3ffe, 0xbeb2919b63ebcd7e
        .quad 0xd4256bb8f2dcd99e, 0xd796f34dbf229fe3
        .quad 0xeee0f0b20c70a2bf, 0xd06577421a3ae8a1
        .quad 0x35a0817608d0758f, 0xedcdb8e3981c5495
        .quad 0xe07ba93b8c274cc6, 0xcda769196a01e4c0
        .quad 0xe379965043cea18d, 0x709468f3ae6f877b
        .quad 0x69f32db4728803e1, 0x5409c3c4a276f238
        .quad 0x06f0cc5aa99b2e76, 0x86a36274dcd3631f
        .quad 0x31e6bb9ef28b1630, 0xd5b0027d21c5bfda
        .quad 0x38e49d1f25c1eda6, 0x52213da0fe8d9880
        .quad 0x474b573eff99ca3a, 0x7befa3a9ec0ea481
        .quad 0x9ae9be46183d82eb, 0x2e49855733f5a48d
        .quad 0x973097f3c2b1f379, 0x035b20ffd85e406e
        .quad 0x4f3bb8dcdc584a3e, 0xb6efa293bd2cf288
        .quad 0xfca86360e852c979, 0x91d687387b57c764
        .quad 0x4fd91dba9d4bbe2d, 0x5cbaaa1770c5c8a7
        .quad 0x8e2794a3487f5a1d, 0x7b85c46fd46dcca5
        .quad 0xdf7f305e72eed58c, 0x9d4ddc610250ebb3
        .quad 0xd886dfaf5b833625, 0x4b2d6cf9323ec4fc
        .quad 0x645dd7071ecb7f7b, 0xe58ffda1a702ff54
        .quad 0x2603e59a4dc31f2e, 0xedc72d8f6075c29e
        .quad 0xe06b574221e9e2f5, 0xb187009df1ea2f72
        .quad 0x0d0b5c3de7a64ee2, 0xf48efa490fdf6c51
        .quad 0xbf40b18052d60447, 0xe4545c3fa4c25e70
        .quad 0xbba9bb5eeee95202, 0x274117079cadc50d
        .quad 0x18bd3f2e80fe924d, 0xc15859092f99decb
        .quad 0x4fcc39acedfb23e7, 0x029695d72ed9bc83
        .quad 0xa72b10d00ffe49bb, 0x3bbad9d4af7150cb
        .quad 0x02222916fbbdc864, 0x33b58ad9e5794995
        .quad 0x9bc0384d5871f8cb, 0x0c2e3ffa9eeb1c10
        .quad 0x98daa94068ca3982, 0xd05692c8ad3125d5
        .quad 0x2cdf4a01eb8116de, 0xaa7ec16d01e40d9e
        .quad 0x432fba43d892abe0, 0x249f68e4d6090aad
        .quad 0xdb0c5596e8ead9f5, 0x1913917ed67fac19
        .quad 0xc2ec5192ad57f607, 0xf356dd27865264f0
        .quad 0x9a5ad7b45265e573, 0x7265f10b3a02b8c7
        .quad 0x20b1857f7a98dc38, 0xe176acf7d97a09bd
        .quad 0xd646a1c1dcadbfdf, 0x62a563d4757c724b
        .quad 0xa25b9e18bfee441d, 0x50a002f3df3de63c
        .quad 0x41e455dcb40124c4, 0x9661b82de6a84a3f
        .quad 0x638917695e2a1d7f, 0xfffe80afd4097bac
        .quad 0xb01b8eadb9955446, 0xb4ca39d762d1c997
        .quad 0x2777641c57f9205f, 0xa05c17c31fe1d795
        .quad 0x0d656d03edd10971, 0x11b2a96f96fe3bce
        .quad 0x31a1cdd4217b17d4, 0xe35970eb0781be75
        .quad 0x85b7037cdc274c4f, 0x116feb12baf079c9
        .quad 0x8c58bc0ccef1cc6f, 0xb53ac89bc25bc738
        .quad 0x32cf734f7fb7b35d, 0x29a190a41b63864c
        .quad 0xfa95c50558ab9cb0, 0xeeedf8dd799808fd
        .quad 0x8e41d4b053a4d72d, 0x1896cab17c48d2ee
        .quad 0x254f16c5f8622289, 0xd2afdbb8b35963ea
        .quad 0x7fa87f1550cd84bf, 0x4f56323350d47b35
        .quad 0xa453650592f2048c, 0xe9836c0e87f00eb1
        .quad 0x9dca7af15a108612, 0xbd04cbf0caaa94a5
        .quad 0x6cb97c82e332a68b, 0x2ffaf52ebbafb587
        .quad 0xe245cab3e139a83c, 0xc2cc298f02614f5a
        .quad 0xd0f664d0fcf247a8, 0x4dd0c986aba2f8be
        .quad 0xf11d19d6efb739e3, 0xffda0f42c2c9441e
        .quad 0x61fde4ea077f75ff, 0x239a29b1b6e75915
        .quad 0xc9bc7239b9eb0641, 0x3bdfeb2eb0a8424a
        .quad 0x298a32973c467ba7, 0xce1444eba6b96678
        .quad 0xf53831ce7cd308f4, 0xe5242c03079f3b7e
        .quad 0x5319e1ca262f7bd9, 0xff8c2ba569b00d39
        .quad 0x8f079d556237f27c, 0xb6a29ebdf9e001e9
        .quad 0x442c40e60ea0ebe6, 0x637b2120e28ef54c
        .quad 0xfa2f74502c3378d5, 0xf788a025ec4f6270
        .quad 0x6e95f24d7021474d, 0xf3e7a6d223220503
        .quad 0x3dd0778116742298, 0xe555bb64ae711967
        .quad 0x3298787ef7c86734, 0x73ccc7d4d8cc653b
        .quad 0x584c300eda1e2958, 0x494814655bc76dd9
        .quad 0x368cd1b6b10ee3d8, 0x4cefa034127a054d
        .quad 0x3a7609c27d922293, 0xcaf5824ace572337
        .quad 0xe0a15cedeeaa0ba3, 0x0299f6c010dfac4c
        .quad 0xefcfb945c911403b, 0x66bfa27daf2847ad
        .quad 0x88574b9a1c52fc9a, 0xb6aac209bf37a590
        .quad 0x9b30bc557f5a0fd0, 0xb2f8fa832831c4f9
        .quad 0x34eb5f7e0caedca5, 0x01ade81a81fb3c74
        .quad 0xa18035f22d86e674, 0x8c4ce92a266413ac
        .quad 0x3f5b02b7067e9247, 0xd46e1ef44608c282
        .quad 0xb2200635e0a7b0b0, 0x2f4b2273fada87db
        .quad 0x5ea20367f426b601, 0xe0aa44ffd50f0d2a
        .quad 0x731f2849349ec8ea, 0xc497e2e615d78f97
        .quad 0x554282913d5f64e3, 0x94aaa5ab91ff23e9
        .quad 0x25f6f942f760a5b9, 0xccebeadaee12dc86
        .quad 0x09d3ff960ea7cc9b, 0xf9a7699dba332599
        .quad 0x48c75338016ffa6e, 0xf3a9511739ece0b9
        .quad 0x72964fbd77455512, 0x846aafc715883864
        .quad 0xcf3519abbf96b8eb, 0xf932a29b588ebb4d
        .quad 0xf6a76233ead5c3af, 0x18144db93af6c9bd
        .quad 0x9350672a64edb64d, 0xb8da643109721ebd
        .quad 0x23432fb8065f642f, 0xd73d9850f0afe2a9
        .quad 0x21f3e602f9e171da, 0xf14f44aabb103cad
        .quad 0x8ec10c25a54fbae0, 0x10e67aa660f98c2e
        .quad 0x39a769435c6a022a, 0xc8d0d467fa79c985
        .quad 0xaffc8c643eff73c6, 0x91ecff5f62d654f3
        .quad 0xc1447d97032d81db, 0x5d865d5b90d5e6f8
        .quad 0x7ba4f2dc50e68030, 0xbf0bc3cd849e80a0
        .quad 0xe5520f4c377912c1, 0x218cca4707ddf9f6
        .quad 0x1fd9ccba98c754ff, 0x8cea46194bbf6ca3
        .quad 0x649d188d08936a78, 0xdb499f14e59605c4
        .quad 0x28af7910489508cd, 0x0867b9230c32c785
        .quad 0xf4c0dcdedffd7f84, 0xd4a5e268b59037ba
        .quad 0x6637cf53df88a737, 0x4cc526dae1bde97f
        .quad 0xe49b93218443d3e0, 0xcab801253e6c7639
        .quad 0xee3d731e01a14277, 0x54d9d5bcc215192e
        .quad 0x3c9356423c338441, 0x16118cc9ee805ecb
        .quad 0x00bc1455ccb9ab27, 0x9cbf35867162aa55
        .quad 0x25077b66542a8eea, 0x3d0b551900885847
        .quad 0x70498ef373bbe938, 0x1eee5ea91f2adf83
        .quad 0x70d713b73cf4f87d, 0xb26592a3cbeab6db
        .quad 0xd560b0c89bcf5d0e, 0xcf893458290c2df9
        .quad 0x82e6df308a6a3a5a, 0xa68a484bc3f799bb
        .quad 0xfbe68cdbd2ef225d, 0x6af0306aed8b8984
        .quad 0x23e3d105370cfd3c, 0x75e6c429246d41a5
        .quad 0xeb188102d853ca80, 0x932dfeac1941f921
        .quad 0x10f74c6df186383d, 0xafc1718f38ab0b8b
        .quad 0x2a00c397f0caf6a3, 0xee577992fa057053
        .quad 0xef01ab6227ffa6d4, 0x61e258a9ae255d42
        .quad 0x0e93cab22d9d8589, 0xf29c64e18aa345b2
        .quad 0xde2db7a4214d8cf9, 0xd5d35f700fa8267a
        .quad 0x5182cdb07a89cc7e, 0xd26de8d044617830
        .quad 0x6ae6b87d126d4258, 0x9b90989882dc4f2f
        .quad 0x2d0e0d2b0c9c28dc, 0x767a42082f11d73e
        .quad 0xcfad204861202c23, 0x69bdb6aa8532d8bc
        .quad 0x9bd236f86c0e88cb, 0x9a98ac8921f5d660
        .quad 0x73528e7af2ca2430, 0x5bfd419b25afe967
        .quad 0x79f729ccfdb975ab, 0xc2546ed9e6836918
        .quad 0x94407eba4f89b4b9, 0x8e0bf66d81aaa8f1
        .quad 0x8521e69f4918c8db, 0xd0d05ff69591afe7
        .quad 0x8c2211e27b1a38b2, 0x471f58dc52179bb1
        .quad 0x217b540e7aacc4d3, 0x052f471c7d136791
        .quad 0xb45607e3657c7904, 0x5c80c1894623c510
        .quad 0x3e66c89fe3e1fe0e, 0x66bb493a155b6bfa
        .quad 0xc4cde1c6021a183b, 0x18394c8176298b8a
        .quad 0xd14c274e56cf3742, 0x6ec284b44f4c88d1
        .quad 0x9da31bda0afb4b07, 0xfdbed5faa0648909
        .quad 0xcda63ea964a3dff5, 0x8dbbd936bec99aba
        .quad 0x6126073ee6d5b445, 0xc1c15e08d097d674
        .quad 0x7be951f1a209797d, 0x106e481023796e23
        .quad 0x49e80deed9ce3e6b, 0x01f4bf23d20f35af
        .quad 0xee15425208ec8821, 0xc5b9e051a85bb811
        .quad 0xe13261c104e2c016, 0x61b5686a3ea2a1de
        .quad 0x0cffb9a87e41dd85, 0x99b3d239143a6754
        .quad 0x2c73ef98ac08ba9a, 0xb71412a97e39f9ff
        .quad 0xde3cb306bd6b602a, 0x0289dfc96265f990
        .quad 0x8b241b871b29bc44, 0x35879ef37a09a80a
        .quad 0xd771413d6b562e0d, 0x5a0cbfe495c04bc8
        .quad 0x05fb82044d09205b, 0x965d6d3e6db15fbf
        .quad 0x1a2d71fc90ae3e2f, 0xf27f815615c89f11
        .quad 0xefc75032399bc747, 0xdb53c7df06d6ab9a
        .quad 0xbf790a1fc4835daf, 0x674899b8a47b7175
        .quad 0x4f574d30153a2c2c, 0x30046522c2325fab
        .quad 0x414a9704f8707ba0, 0xb2342b04096dc917
        .quad 0x8b8b0f496b6016e9, 0x039c1d8139e0126b
        .quad 0xf80248fc8997a27d, 0x9d52bb66d0d2e811
        .quad 0xe2fe8337c21e0a60, 0x27e14306867b65df
        .quad 0x1db9ef7a7c845ce0, 0x1393418c22ad3488
        .quad 0x46dfa9088ceb43ea, 0xd8e519f204eae8aa
        .quad 0xdfc9a7e2da7c4469, 0x9730f11cc0d1ef5d
        .quad 0xe355f48a856b8f1c, 0x8122b9e5d1f8a484
        .quad 0x13b957032a79f2d6, 0xa255f171ec7aad84
        .quad 0x3628c05671616b67, 0x07cf17e75bbcfad1
        .quad 0xac9c1cebe58d60b3, 0x8f75297f522391cb
        .quad 0xac640515522f71c8, 0x17d33f9c69c61a82
        .quad 0x31b59654e592d221, 0x32897b9c6fe9929e
        .quad 0x311bb534fd7dda62, 0x50915fb21fc3479f
        .quad 0xa241cc930257e958, 0xe546ebe5f63ca453
        .quad 0xb3f279f41b8b0717, 0xd8c482219fa9e7b7
        .quad 0x23b7a9f9d27ab54f, 0xb864dc84f1638bf0
        .quad 0x0a1d717a3af8196b, 0x7289752f0edcfbda
        .quad 0x957c8b9cb1ed9e7b, 0xaa1bac1d7da2bb8e
        .quad 0xcee825bafb54975a, 0x77e4807a6f499e84
        .quad 0xd9541895a10ad90f, 0x485037fd5c551572
        .quad 0x1f210dfd783bf139, 0xa7c63966397f504d
        .quad 0x0dd23f3db71d77f0, 0x39ffd61eb2aad4c8
        .quad 0x37891247a5573157, 0xf34f33ef33d583f3
        .quad 0xf1adbbf931a7ae32, 0xb02a97e5ea8f579b
        .quad 0xef9e7e1180266f6e, 0x0581a034b7e269a1
        .quad 0xc2c38f2337ab4b29, 0xfedc6427cff361f0
        .quad 0x438fce5e8a0c5f4d, 0x2623911395df8de6
        .quad 0x2f3a93338040c7a6, 0x822e9e2186234aad
        .quad 0x1d2015f1e72284d6, 0x7bc9c30a9656fed5
        .quad 0x12a431382f0dd246, 0x9bc2f3fd5564fab2
        .quad 0x6bc28710da0408bf, 0x67c847570a66e3be
        .quad 0xaf38027797bb7b74, 0xc2c9fafe2cb5a55f
        .quad 0x8b6a320a61ee5fda, 0x0504cee49e66b490
        .quad 0xca040874dff80612, 0xe56f590e917bcdfc
        .quad 0x4ba56a00ff48fd16, 0x8b67dfd9147208f1
        .quad 0x487763d6751b6498, 0x694c9606d3b268da
        .quad 0x861a267898ce68fb, 0xf296382ef79a9ce2
        .quad 0x79b73324bfad1393, 0xf3aab548073266c6
        .quad 0x2f173eb13a37d172, 0x1234da7df45b0f3b
        .quad 0x7b67cb1e00afee6b, 0x0903de8733bb9c78
        .quad 0x1768dd2b0fcb5cff, 0x591bc893c5c09f65
        .quad 0xd149758b5d8fb4e5, 0x60e767abfb1e0523
        .quad 0xe5f2ec1bc6403a40, 0x8b7f11821e61c42f
        .quad 0x48291aa39b663c15, 0x50db19ad983586aa
        .quad 0x7d99a676f7a8743d, 0x55c696c4e415d9fa
        .quad 0x11e9d47319e02535, 0x52d289abdbdaf8c5
        .quad 0x6874cd9c696fa299, 0xf8b9325f075eab15
        .quad 0xbf3291786980bb76, 0xb44ca25b530d3678
        .quad 0xf91318054a4d2388, 0xb2efea538d399dd8
        .quad 0xe5725b6e5b3a43c0, 0x446a4fff51be3e89
        .quad 0xefd83123ee29b874, 0xa2eeed0581ec3f40
        .quad 0x0ea9ccb6c5272f87, 0x061f7f610d962032
        .quad 0xf1c30dac2876cc23, 0x0962f53060d6bfdf
        .quad 0x89c394296fe05072, 0xb32fd88ffdbdf4ca
        .quad 0xe9b6bf7d89ebd51a, 0x73755d1efc8db0fb
        .quad 0x4d57e8a39f27bd9c, 0x766ee0e3fb9129b4
        .quad 0x804249add752201d, 0x6f30cb41cc960866
        .quad 0x44fe6fe7781557b1, 0xb88551b4703684f5
        .quad 0xc28d66269b3902bf, 0xa1ab90c6fa9eca40
        .quad 0x4bcf10d38912fe32, 0xeecdac7a9b6f1abb
        .quad 0x65a7a6b4b96ae4f4, 0xa5d81d1ada8f8e8b
        .quad 0xdfb5056de4f808cd, 0xe907ab5f4382c473
        .quad 0x18df12a1e8cdc3af, 0x8174428845223e59
        .quad 0xd7ac1c1130348a3c, 0x6a4bfe37a0ce9c5a
        .quad 0x69f56937f67a8669, 0x67a5d442e9c1c2ab
        .quad 0x0f99f5bda86e1d0c, 0xacb9949c4b152cb0
        .quad 0x6c005d3d7bbe4a1e, 0xf79d7cd916f5e93c
        .quad 0x26b2478ee603e515, 0x81f54dd39de656d0
        .quad 0xac6aa0f1c08e4999, 0xf2142780430b8ced
        .quad 0x139d3c4950f0f510, 0x097b7369fd8a8502
        .quad 0x69d3c5c4612087e0, 0x9a70492a91331f8f
        .quad 0x07ea99a57212b8d3, 0x696382a5c9acdae8
        .quad 0x8b6ec120249e4ad7, 0x5e6d846bf9765747
        .quad 0x612955829264c3db, 0x2400c1e88f4e3b38
        .quad 0x8baf37b6e4726667, 0x1d9d31aa420785bd
        .quad 0xa4e27ba86710969f, 0x139a4945d4c23266
        .quad 0x761f0d3359bc8f62, 0xbac24777c02c423b
        .quad 0x543641d0ebab23fd, 0x0e64f3d4420fbf13
        .quad 0x8ee21346e208f335, 0x87760f1e59ace44f
        .quad 0x85ab5bf6a0825527, 0x98db20d7173352bd
        .quad 0xe1c87d1140bc419c, 0x32a8427f1a3b6c82

// Row for block 6: 64 entries, offset 12288
        .quad 0xb393541875308e9e, 0x0a1af325b97a13b5
        .quad 0xdd5e0ee2905a1935, 0x179e66f04fafcad1
        .quad 0xf17786f17bcb40a2, 0x696ab7da4725cb38
        .quad 0x23face0281e52660, 0x6cca8a8230f9e786
        .quad 0x85f32cbdc5cbc181, 0xee66bf27668a157d
        .quad 0x89ecff8972665c34, 0xc971d6b8319597ca
        .quad 0x13e9135d270ed7d0, 0xd0d19b1cbe29132c
        .quad 0xdf10f41c3041e9bb, 0x6603158c01d89732
        .quad 0x713d70dd56ad1c59, 0xfcaa4e0b1beba0ec
        .quad 0xf5857af0247a0e7b, 0x8d7082ceca6cf227
        .quad 0x5f09668ec8d805ce, 0x95596b89ffb5bf36
        .quad 0x303e65ce2f344c77, 0x8d89ba7cf8794881
        .quad 0xc9263932c1c3a3bf, 0xb86a6301d55d7ef9
        .quad 0x4fc6804b6db859f7, 0xed8672948794c655
        .quad 0x4cd4e0242317f8a6, 0x26146d319c04848c
        .quad 0x541a48bd8831da47, 0xe284178905585b7b
        .quad 0x894b1d43570e1a79, 0x6a228f0b88de6060
        .quad 0x907727b314edb589, 0x603c42a43d8d8797
        .quad 0xb928f2cbcdee6b13, 0xb1a05c9eeea9ce76
        .quad 0xcd9b40a75bba852b, 0x4476eb9775d7f6f3
        .quad 0x6a53be8dcecb0b53, 0x977cd8660f0bd632
        .quad 0x594601c75718df8b, 0x5231187ecf9725d5
        .quad 0x61541011966775c0, 0xa584e4a08518c9fa
        .quad 0xccf7b49680aadca4, 0x2fd1d76008d7b483
        .quad 0xcddea2b23b6f035a, 0x7d99d16c4ce6fc9a
        .quad 0xd6a4e1192adf7a14, 0x913b6f8bc310bc20
        .quad 0xed21bc1e790c041e, 0x8356069b186cb6e2
        .quad 0x37a5f69407d61fcc, 0xa48be1b6b39cdc1f
        .quad 0x7000ca7b786fc416, 0x7b559da2ffa6de56
        .quad 0x011e339a080ea193, 0x119a8629d5caa5b6
        .quad 0xb04e45736a6b3a01, 0x82d8f17a785f8466
        .quad 0xb6403a2cffbe65d9, 0x0357e5e9b7e522fb
        .quad 0x3c86151f41d99c0a, 0x1cfd74c8c6664785
        .quad 0xe4d66a10f27956fd, 0x4c957041f5983fd9
        .quad 0xb058af45128446d7, 0x3c346809aa7552ba
        .quad 0x6865f9df60e496a0, 0xa6ad7ba4cb5f8587
        .quad 0xff684ba80a586898, 0x14321ab54b666f80
        .quad 0x696de9a2ff16afe9, 0x11c48d2263720e75
        .quad 0x33297a16f595b09f, 0xda942d869b0b0321
        .quad 0x7e05c34c3fba0cd4, 0x59a40aad14f176ea
        .quad 0x5c85b11697a3523a, 0xc60b9938ec2ce639
        .quad 0x3d540f49bc5cdb68, 0xd96c1c08340541ec
        .quad 0x66da5ff88c379d39, 0x52622172dccf9e9a
        .quad 0xdf0b4bd2775a7799, 0x05c414f4e1f79b39
        .quad 0xd24e90ecffa400de, 0x7d00d0db57176815
        .quad 0x3ff9381622b4423f, 0x650133b211f2a7d4
        .quad 0x50910ef6d0be726d, 0x83c9283e9e2730ba
        .quad 0x780c63244af36cad, 0x59ae7b94988e9cfc
        .quad 0x7183da2f4d34089a, 0x5c1350d7152f4546
        .quad 0x73607b8e3b1bac85, 0xcbd6e5ff55d64b11
        .quad 0xa3646d480a7047f1, 0x18d35cfe6ef97cd9
        .quad 0x65cfcdfc43fa27aa, 0xcdd8084b0c630ebf
        .quad 0x1092804dc45d6d76, 0x5342ab3c6a30fdde
        .quad 0xe31bef08a879dd5c, 0xff1ade64bc10db63
        .quad 0x487e25d5fe113e5e, 0x87c46aa95eb5aa0d
        .quad 0xe886e5ebd1bdefa9, 0x9f965df0f53514f0
        .quad 0xe4c8dfcf5c183edc, 0xb7edde2323e90963
        .quad 0xb5a75a51895501e0, 0xbc4ddea813d6f041
        .quad 0x4cf2b640ead78ab7, 0xb3129acd524f469f
        .quad 0xdc61c53eb5a729a1, 0xef4bc799d8e7de45
        .quad 0xfb7fb1eb272cf7b4, 0xd8b7f03f77ebebfa
        .quad 0x7b9a6c70de3d6129, 0x6c1a2fa7fdbba962
        .quad 0xe0ac5f265de1105b, 0xeffa3d808103323d
        .quad 0x770a59c5965bbc6e, 0x449dfc19c2ad5f7c
        .quad 0xb7447fc056d0a80c, 0x65b10990df4d375f
        .quad 0x7fe9eee9c428c96a, 0xaafaaab3041a18fd
        .quad 0x51ce5e61a898af7c, 0xfabf15cad779e5b6
        .quad 0x9c6c5b5aba25e973, 0xc4cbc7bb048ef2e0
        .quad 0xf548cab41cf06e8b, 0xd17a6a25530f07fd
        .quad 0x17300507885dac7f, 0x2a7e326e7cf17523
        .quad 0x3998c056c93b2fca, 0x461cec7bb0fc1acf
        .quad 0x24126d6875c312a6, 0xb35d44250144e157
        .quad 0xca66b4a0d2a34dae, 0xcc0672d13140262d
        .quad 0xe30b5f01f508576f, 0x24260ff180c9a79a
        .quad 0x093e6274a288435b, 0x25fb1ba9ff339bec
        .quad 0xe81150ca5d2ef5a7, 0x5b0a08b09f161e8e
        .quad 0xafc1a01c23a289e2, 0x50433d128ad81b8a
        .quad 0x5765d442980d75cc, 0x6fac20da02b20624
        .quad 0x59bf10cccc192378, 0x3a9016f6f2b314e6
        .quad 0xa6fd18de124dd8db, 0x09c57c5f582780fb
        .quad 0x74cd7e2e8e974f32, 0x8a7c939fdf9ed4b2
        .quad 0xe3d566429bcb03ab, 0x3a331d1f0b760b75
        .quad 0x04cac38976abc675, 0xadb7e4eb94e6203e
        .quad 0x636cb5944d3453b4, 0x7489635dce541055
        .quad 0xf18bac7d56e9e4cc, 0xef7d208afc8f1790
        .quad 0x6c77982b0e92f374, 0x0e8ba3c6b587612d
        .quad 0xadd6ab99d395371b, 0x6b78c0d37386ec0f
        .quad 0x4ea3b2b3e2c6aadd, 0x0140f2922d7f8dc8
        .quad 0x08ffdb90a0f2eed7, 0xe1c6d3a12b1b49bc
        .quad 0x715a23767eca48bd, 0xb6c4d3d55fe2e760
        .quad 0x68ca6b1512aa866b, 0xef81b420889ab847
        .quad 0x57010c095ab5998b, 0xf052f822f763aaf7
        .quad 0xbde2093188f4d61b, 0x0fb7b7c1e13bcb2a
        .quad 0x4caa36f887679498, 0x998d3e27b20b175c
        .quad 0x9012eeeb89fef455, 0x1bd1fb809b96e4ae
        .quad 0xbc7e6d16df0496e6, 0xe434780f8447cc7a
        .quad 0x5579f0cfaad8a4ee, 0x7c628c0cecf33fbc
        .quad 0x9d9f4745149d2833, 0xf5ee81770caf1fe2
        .quad 0xe7d3b0239453e3c3, 0xfac97830a64f4bb8
        .quad 0x6885838bfee6e3df, 0x53de9211d43441f0
        .quad 0x771b6ab8e9abcbf0, 0x0af62a3e3b2ff215
        .quad 0x2c9f2d517711cd36, 0xe985c586c4e8bef4
        .quad 0x86777ef54c5192e9, 0x6e3cf4bdaf4c65fd
        .quad 0x5180fff66339283d, 0x521418616a427167
        .quad 0xda2a25aac2b4b9ea, 0x72e9cf214daa9ca8
        .quad 0xcd85e616183d49b7, 0xad3943661a9da217
        .quad 0x8550efdfeced9fdf, 0xc5c67b5eb5639a7d
        .quad 0xf45a922c45d7d30d, 0xf120d27af8476580
        .quad 0x8e76257151ee8010, 0x2dc1e15979ca93ef
        .quad 0x0056f8cd7e81a497, 0xd67817b8cd02bacd
        .quad 0x341bf1acf3600c64, 0xda86ae2be9d7a471
        .quad 0xaa2a0560cfbcadf1, 0x56022e063761386f
        .quad 0xc925655d2ed3d451, 0xc732a9ba6290cb03
        .quad 0x24d66e02a33283e6, 0xf8f7da411cae80c1
        .quad 0x0f8b33acfe388c26, 0xed07c049e5a6e0a6
        .quad 0x5c30571098584a2b, 0x5ed8aec0deb1bd9a
        .quad 0x506724b7c8e13290, 0x4a87c696a92f1336
        .quad 0xe802c60739ceafc8, 0x5a7b187f8427cd00
        .quad 0x4dbfbd5ce971741c, 0xa0d18022ffb05e80
        .quad 0x91604b68f4576380, 0x7f1e6cab8c5d03e8
        .quad 0xc1260a2d95bab8f5, 0x8a1e58b849d7e4a8
        .quad 0x72d54e5a183a5555, 0xc32791d7cf5b14bb
        .quad 0x09bed2d636ae172f, 0xc13843885e0be46f
        .quad 0x03f56e37deef96b2, 0x95d778d90f7732eb
        .quad 0x03d05de6630b481a, 0x179989f9c5089710
        .quad 0xe601f879274a2fb3, 0xdae6dfd4c9c6d188
        .quad 0xba2a249624d37db5, 0x9ab9d21bc2ab0353
        .quad 0x6c7fd8d8db9e9df9, 0xa37da3d9a086feb1
        .quad 0x05eb88be9c8812d4, 0x229765dc93b9d95a
        .quad 0x950c5ecf210452e3, 0x70392caf392acd05
        .quad 0xac34e60d8e8e2466, 0x29c7d294cf0dbf62
        .quad 0xfa27f596144cb44f, 0x55ed6e6ab9437c29
        .quad 0xfc8b8d6f6b49c550, 0xceb62e1d7d74d3d8
        .quad 0xa47c42b25903358e, 0x3c9b3a8492d39459
        .quad 0x25ec2e2dd3c12df8, 0x55d12ca475d66442
        .quad 0x1fbbf2e281207d5a, 0x9f58ce8a1d987eb7
        .quad 0xa12d162271bcdf1d, 0x180e73e8492f6fd1
        .quad 0xcdd91d9629351631, 0x63a26b8797c1c4a7
        .quad 0x987d0d02fe032812, 0xf1fba9d3b83b555e
        .quad 0x2d649b050442151b, 0x1c35f7395a706ab6
        .quad 0xabd1c3ab69dd6b78, 0x05c6a8d8f8505419
        .quad 0xfa5f3e9586cc5e5a, 0xa4e8e1dbfbe23417
        .quad 0xe6186023072a71fb, 0xff2b5fa723d26475
        .quad 0x93ff1dd7b88e97c8, 0xbda91bb7afd971d8
        .quad 0x4562d7a5095ad58f, 0x999badf3119812ef
        .quad 0xafc67a08b9d979cb, 0x8747f7f04a0458a4
        .quad 0x79ce4c0c0ef11d1a, 0x891dc27f0645290e
        .quad 0xddd48c52009d8f34, 0xac8ce46e0017d2cb
        .quad 0x9bb4d560173c6a22, 0xdd72b45696401c58
        .quad 0xd21d2caac5ebaaa1, 0x81cbdebdf15b27d3
        .quad 0x927ebe6ac3f20658, 0x756eafb8ce4f05c4
        .quad 0x44051ce2bbd1cfb3, 0x32923d21831fa7ec
        .quad 0xe73fee4582831cbc, 0x76ca6ddc1b4f61d4
        .quad 0x0699cdbf0cb2a41d, 0xb4c0fa495c884a14
        .quad 0xae46fa94b379a25d, 0x4533824daa15ec7e
        .quad 0xcd2e16a8ba5574f7, 0x63af02d30f3b7492
        .quad 0x2df01696605f51ed, 0x53dc5f9112953caa
        .quad 0xec60d32916340c8f, 0xd1cb9537ff912efc
        .quad 0xd49c319a18f1f2c8, 0x97fc28dc2c4b98ba
        .quad 0x4536082599c9d853, 0xbd1e9fbb2707732f
        .quad 0x09bdc6f5dcab003a, 0x05888680d769fe1c
        .quad 0xc59d6cbd4b881809, 0x05454bf5c44dfcbe
        .quad 0x57b237cb2c4dfb55, 0xcbe4984a42963081
        .quad 0x72dc5989ff7ddfae, 0xb4c6f939f059e0a8
        .quad 0x90b9170c16f83d82, 0x33b8ed9738aa9264
        .quad 0x034ea63ec0ff2abf, 0x997c86630e39b544
        .quad 0x65acb6d6c6c4fcfd, 0xc77297b14178e958
        .quad 0x60ef0a1e7e9c6420, 0x5ace70d67aa87d1e
        .quad 0xacaaea5a69554373, 0xb92437b374da7d74
        .quad 0x9a6c6eaf6d741259, 0x71fa965f13b259c3
        .quad 0x450792ce8a62b3d8, 0xc958e514f32615cf
        .quad 0x6f32cba8606cff2b, 0xb19b507675c11af2
        .quad 0xf3cf2b7bbcea5991, 0x2bfe789aff178c1d
        .quad 0xbe32307421303cff, 0x82075c3b26d4c8ef
        .quad 0x632fbff0442ea5ee, 0x4c5372ce45f3e72b
        .quad 0xce637266cf0f9091, 0x7b6606d222078d85
        .quad 0xc6f6b66d61a7f15c, 0x03a7d67122e92c4f
        .quad 0x8bf65257467809a1, 0x815f82cfbd238f68
        .quad 0x0b3329652bf1bfd6, 0xb98d2205aba854b1
        .quad 0xd40b95c06ca665b7, 0xf9a3d076f8945824
        .quad 0x5796be20c83b94ff, 0x402964fcda239445
        .quad 0x9eb0354dd63cf8dd, 0x369049e76cb09db4
        .quad 0xa7251c48a99a62a3, 0x27fe24ea5e14b31b
        .quad 0x9c8f36e069a5419e, 0x8a49c4d0fecf3789
        .quad 0x59a30edc60a992b7, 0x2e8d416fedd432c7
        .quad 0x45b22410eedfae7a, 0x54be693021547884
        .quad 0x392d503e133d1af8, 0x8eaabdd3022a77f1
        .quad 0x19f4481d40ce6d05, 0x45906e7547ab044f
        .quad 0x8013a80c4141e1b2, 0x3c6d81b434785ad3
        .quad 0x839c8f570bf29dbb, 0xcd4ff8d210cbd8ac
        .quad 0x857fe39ada4d4101, 0x7c017770ed82603a
        .quad 0xe7fd39352dfeae2d, 0x92430632734e8cc7
        .quad 0x64f52ff8ad1081b2, 0x9c9093cf17b1b683
        .quad 0xa1afa13b943f12e5, 0xde676bd9ba18dd9e
        .quad 0x1826ed0218758962, 0x650f45fb8fe7123e
        .quad 0x9b507b042cd5cf6a, 0x2373b536423d1dae
        .quad 0xac80d8fd7c7d9f93, 0x381016d296a6840e
        .quad 0x6c6cc64605c4de06, 0x4cbca587cd0287fa
        .quad 0xe1277bffdd32e6aa, 0x2c538fd655024857
        .quad 0xf4320390d0ac5023, 0x61071fa41fe33aaa
        .quad 0x7d41c21b078ac155, 0x90f37b9f69dd5651
        .quad 0x7c76a44317872545, 0x429a29538139933a
        .quad 0xab2d84ffb3e0b92c, 0xce3c3b48616d0849
        .quad 0x45289136d0f5f49b, 0x399930cd904f2f21
        .quad 0xbba83c074bb7b7c8, 0x9acf43daa0edb9e1
        .quad 0x1016bd7291321689, 0x60a8dbeadce649af
        .quad 0xe06860a49b14f74f, 0x764d0354e33cf6f7
        .quad 0xf54951f96567b793, 0x659b3f4d540bb321
        .quad 0x913327d38f4215a1, 0x824d8159f4cd5ab4
        .quad 0xd01009aaedc1db2d, 0xd4414281aec7d376
        .quad 0x3a93572054e932fb, 0xd26aea5a19a37b99
        .quad 0xae8013bfec289abc, 0xce293541723d7524
        .quad 0x00e1a8f368f95e15, 0x85c9c23aee91db1e
        .quad 0x8145c43923be4729, 0x941681b34e1d8476
        .quad 0xee0db74bd7d173b3, 0xa9076467bc8ca397
        .quad 0x81ccbbb776d677af, 0x8b642f160da4b016
        .quad 0xf4f2c59ad3a4e8ce, 0x9e67a485395a45d3
        .quad 0x6d64ea09c0135d79, 0x9179150795388521
        .quad 0x662d260aa66e574f, 0xaa777b47f5d9fd0a
        .quad 0xfdcc6a3c267375bd, 0x000fcd55fb4f3914
        .quad 0x04de73feda7caf6d, 0xe8b5254a597b915e
        .quad 0xec446eaa9ad1b7b2, 0x3ffaac0441175343
        .quad 0x5a91ca960f8734a5, 0x427f023e7be1ebe9
        .quad 0x51ba59614d29c540, 0xb5b59409aba205c6
        .quad 0x9879750f0e15a701, 0x79fbcd94352af24b
        .quad 0x5c4b1d2db7591284, 0x697de43737752edc
        .quad 0x07b46e58eeacf7d7, 0x418094f15914c542
        .quad 0x2834a38df3bd9acf, 0xce3948f6ac47839f
        .quad 0x218f75d11ca23326, 0x47810d2daf4991c0
        .quad 0x6a932ea7c3ce4284, 0xa7ac1f1c1f10f187
        .quad 0xf1369421ded53091, 0x4f06a46dfe44af27
        .quad 0xab9b1c91b213454c, 0x5b578ebef3860042
        .quad 0x1ca2e506c32504cc, 0x4b4eef3d2c383ee0
        .quad 0x6531eac4005b3671, 0x77a62ad3ffd43e6c
        .quad 0x3bb427fe6ea64ccb, 0xe90fc976bdc9930c
        .quad 0xe202354eede1e62b, 0x1feeb2cc6e9db1f7
        .quad 0x8863356b1b706aa2, 0xf21600d7fac4b1ab
        .quad 0x35613b65de10eab5, 0x4c3d4ad2af29127c
        .quad 0x6f77f00d4c682a3c, 0x808d54f96132e742
        .quad 0x2a99a27f25e38f79, 0x46d3dbcde41d8b5e
        .quad 0xea665f1bed22fe35, 0xffa29db7ad54f3a1
        .quad 0x7f32f3590468dacc, 0x3e4d6b09943b7732
        .quad 0x754da703e02af186, 0xd40c8c3113305748
        .quad 0x4d4ab9e551a86917, 0x57e6dbf0fc7b8dac
        .quad 0x64cbfe68f34e1098, 0xbea37d4d2b4241f7
        .quad 0x973a5c9d606fa822, 0x9bc7f9bd43ab1fd4
        .quad 0x60311092384cf602, 0x2e37ab4ad1ab4c7d
        .quad 0x25614c02d0a687bb, 0x01fcace1bd4b7ef3
        .quad 0x8e3f6fc519bf3616, 0x996f989bb5e6117b
        .quad 0x04ecf4d3e370f56f, 0xede9c18fd78f105d
        .quad 0x3a2bc94ddd22a456, 0xeeec473ecc260d6b
        .quad 0x29012f039626c7d1, 0x15a812fd229bc301
        .quad 0x5298d9e35eed5c0a, 0xa78c53fcda1ab469
        .quad 0x91129411cdbe9d4f, 0xebe8438289207dcb
        .quad 0xec945375444b60c8, 0x5e7109df4af2d1a0
        .quad 0xa9dcd2e843167e91, 0x67bd3e317e77d3ac

// Row for block 5: 64 entries, offset 16384
        .quad 0x013b6da710bf1051, 0xf87574430b968dd7
        .quad 0x112108094d0528b1, 0x0b768e8bf511246e
        .quad 0x2315067b79ac6b24, 0xe88ea1cbc2213eb8
        .quad 0xe751124540c018de, 0x2c2de5cf7a9661d3
        .quad 0x632beae3d8a4a4bf, 0x7425f516a749ff6e
        .quad 0x65833cf8ac29608d, 0x539432cc95722aff
        .quad 0x9a86a530fa979614, 0x2c0dcf0eb8a9f963
        .quad 0x04e255028ec3b03a, 0xa15bed0a2a2f4758
        .quad 0xf9b81ca03f55aa05, 0x503e2a8e16a864fb
        .quad 0xc659ba6ce85266bd, 0xa7994fea8511fb39
        .quad 0x6f6df4f84184645f, 0x9d42a9441eddd5e7
        .quad 0xfb7f5129ebf57625, 0x0525012ad87ae20c
        .quad 0x4acc2480df63dd1b, 0x2e817d1cb12b5799
        .quad 0x6c9589ee28b99dc6, 0xa8f3a428b21f22b2
        .quad 0xee3aaf5c60352627, 0x014c730371e1ad84
        .quad 0xf8829c9a20f3b00e, 0x357578cf619077c7
        .quad 0x24b1e4bf23bde3e2, 0x88b1067bca3913ed
        .quad 0x9bec13614687850d, 0x40b888284ebd595c
        .quad 0x9fd7c1574990de93, 0x9eb62d694a34699d
        .quad 0x18a979bfe033be8d, 0xb59a954a034aef6b
        .quad 0xad758cee94f744e0, 0x63b85faf1cfbe4c4
        .quad 0xf24650eb0183f5af, 0x111a3c0b3538ce74
        .quad 0x0840f4dfdb5b3b4c, 0x51e8ed265d90d03c
        .quad 0xb31b8cc924f44941, 0x01d030711f131a49
        .quad 0x5c1e4647a110f654, 0x4dc9d06a55af8283
        .quad 0x160bee67fb64ce41, 0xe0fc9ac6073f0f3b
        .quad 0x18f9bdd2caa3793c, 0x72511e1000cada06
        .quad 0xc24ddb4f60d7a00c, 0x66d53525dbf024dd
        .quad 0x19513294ac07399f, 0x5f5cfcf903b112f5
        .quad 0xc046dce2145e5ba3, 0xaf1a48b8595c5cef
        .quad 0xced169429cd2e2df, 0x0ddd9ab66d225c1d
        .quad 0xba0e6178a7e3f8ca, 0xc2529826c27b2f17
        .quad 0x5a29077daeba174b, 0x7237f02bca14a129
        .quad 0x5af1836e25f723fb, 0x5d609e0daff76e91
        .quad 0x588b7af23574791e, 0x46f9fa18f4ec78cf
        .quad 0x9ae2114d5ce41076, 0x93658641ae378d49
        .quad 0x518a490fd5d06431, 0x3b608c89322faf97
        .quad 0xc6a0c3c2b05d5f68, 0xf2b9a1c63b5cc37d
        .quad 0xdb080df0cacae0a9, 0xa4ee037ff72dbd67
        .quad 0x73613e2f590f7bc1, 0xb49e6894a1173b84
        .quad 0xe74b3412d78c0980, 0x94fec480e5cc8309
        .quad 0xd780d65526578e5d, 0xe91d13f8cc0ff41e
        .quad 0x66aa0ef3ee89c9ac, 0xb0241922bde09a0b
        .quad 0x28e51f73e79d280f, 0x3fb66985b846bd03
        .quad 0x5829cac313678759, 0x9073c49dc9dbe80e
        .quad 0xb0668dd74845745f, 0xc833596fdb409724
        .quad 0x89e00a9ef8b23e3c, 0x71459b6294460109
        .quad 0x031b22b76bd5684a, 0x2638ce6efb2f0ed4
        .quad 0x996b638fecb8c427, 0x86b184de1f4638f7
        .quad 0xa7546c2a84514a1e, 0xaae05b80362f5e3b
        .quad 0xa51e457e4f941c0e, 0xa1900d293d811e12
        .quad 0xcfa374c742e96dc9, 0x29bc5ea4a0163989
        .quad 0xd159251202e7da8d, 0x0da11c9c38dc2565
        .quad 0x86b5cf4e2800a6ea, 0xe42c92cca578a5bf
        .quad 0x9a28ec17204bad56, 0x195fdb61c76b3138
        .quad 0x3a140fd52acfa4b4, 0x1b63b7757f4bf16f
        .quad 0xa78025c7c2ea723a, 0xd33deecf06ca951d
        .quad 0x6491451cdc10bf80, 0xf81049eb1a0fc137
        .quad 0x9e84266232d6e071, 0xbbc9d0e3145317bf
        .quad 0x38e8ccf4327cd14f, 0x601cc7b63847c555
        .quad 0x1674b379ae29a979, 0x73e3b660cf249a04
        .quad 0x50abae36ec82f015, 0x07320163f84421e5
        .quad 0x7f543bb52b2c700e, 0xa49d60e0593affe3
        .quad 0x7c6b9226afa00036, 0x342a16c3e1e41926
        .quad 0x32ec86ae96d2fadb, 0x4594480e5adc245a
        .quad 0xe15bc85962d0c2d2, 0x4d1a10a85827eb88
        .quad 0x74a9d7de6be8ca5b, 0x7b6fa2d602a97695
        .quad 0xf48e47687aecb2e4, 0x5b4956a0f476e8c0
        .quad 0x32d796ba2281e314, 0xdcc8182e657adbcc
        .quad 0x3993057a9d9d0514, 0x390648aec2b57bf1
        .quad 0xe1e01be6a60822c3, 0x583e267a36ee52ce
        .quad 0x472d6efe871a0ef6, 0x87160297466b32ac
        .quad 0x088131ece29b9f6a, 0xe116258b87681156
        .quad 0x335a334d9072395b, 0x776e25a48880c193
        .quad 0x6e443a0688ff44ac, 0xb6bb961b13e60747
        .quad 0x7519f16010e28d7e, 0xa55638c28599957a
        .quad 0x7a8215e1d2a07e61, 0xbdc441e7fff489b4
        .quad 0x7fec7042b6332496, 0x5b0c46ee99420e69
        .quad 0x3ec79f2b8d286e62, 0x788211a259b229ea
        .quad 0x0865f31644cd0b35, 0x125dfc720ed96df1
        .quad 0x1b41f8d7f85080cb, 0x0b74a42662343bd5
        .quad 0xb713b53770c04fd6, 0xcf01cfa8e315cd7e
        .quad 0xcd88c89a51813de3, 0x792452faf978deb6
        .quad 0xe506b35a53639fd3, 0x2f93a81f1d8beaf7
        .quad 0x8c54ce50cac0fd36, 0x3b5b0ab78d0b421f
        .quad 0x22611905d0f09f79, 0x421cbdfc59dccf6a
        .quad 0x37562d0753e73a15, 0x81d36452c6e2d6fa
        .quad 0xe82169e608891a97, 0x4dab01ce9056e708
        .quad 0x0dbdd79780fb3c62, 0x165def346fa6157d
        .quad 0xb29949106984aaf5, 0x83f656ea43c51292
        .quad 0x8f9218b4d4521ecf, 0xf28ed7b035c35f33
        .quad 0x526ab9397e13b92b, 0x36b0c542ad5a0563
        .quad 0x3a495c4fa7ca4335, 0x7321307adee05a9a
        .quad 0x59fc4e7cfdfc6e6a, 0xe710826c95e6857b
        .quad 0xbba8c382f709ae4c, 0xb0055bc64e7d13f6
        .quad 0x47af41cb4287001b, 0xb8192033b5965716
        .quad 0x463b0341efa32950, 0x4377cbf16f3d65ab
        .quad 0x6cfffcefb22a053a, 0x5f848c9f2920e630
        .quad 0xf06443b0e626cdbf, 0x055086f0b6052042
        .quad 0x307f0dda421416f1, 0x761d2f43ec917606
        .quad 0x901c4bcccb90bbf5, 0xdce05d100623a092
        .quad 0xe6d397d8207f4956, 0xd93c595dbbefe3be
        .quad 0x0447012ad9f479f9, 0x56ad84d53517721d
        .quad 0x32e6db7447adf9f2, 0x53b1a43a6296a3c2
        .quad 0x375fbc34f2b02422, 0x8f2dc4321751ea30
        .quad 0x70b6ed6b2975ce4e, 0xd943e6a8c6227ff9
        .quad 0xde6731d7e6bb860c, 0x1e0be84e16434a78
        .quad 0x2acb3619f55aee46, 0xf8bb4c8259364726
        .quad 0xfa8035b09216e697, 0x2dbc9820289a0910
        .quad 0x9b538ae30b1a29dd, 0xa4c43c73d8d390c8
        .quad 0x33ee27c7a031bcef, 0x2c9d8cf1099e55b1
        .quad 0xba53d2b3ae1148b0, 0xe9a51c51f8cb1ef7
        .quad 0xd0f8ab0e76e94062, 0x5f0e768751b58ff8
        .quad 0x488d5ed93b0c00d6, 0x77788369983914dc
        .quad 0xf404b747df8338e1, 0xc8ea13283ed0a75b
        .quad 0x4b8a040244f1ead7, 0x38f9aad2e5723f75
        .quad 0xa04fa64e116d4278, 0x9a34454bfd564554
        .quad 0x2b625e2c1b68a988, 0x238ed57d1a8a4d81
        .quad 0xe29ea6bffabd2355, 0x6d44d8114fa11cd5
        .quad 0x1cb65b17e5ed7fb3, 0xdf858ba7d5423573
        .quad 0xa7ac6a559696102c, 0x066b4877cd08dc57
        .quad 0x406dcf8834263eb3, 0x58969e1c395944ea
        .quad 0x0a46f49015bbb317, 0x19234efefd4867b7
        .quad 0x902e205738655ad4, 0x5522a07e731e4573
        .quad 0x9b042cdbb67174e6, 0x4b5bb0e7e22eabf0
        .quad 0x7d19d21be44b847f, 0x9fe9e7aae971b316
        .quad 0x96c378fde85da2d6, 0x07ed1d48708bbba1
        .quad 0xcca1a2e517f0a53a, 0x126ab4661dc638fb
        .quad 0x3d084ea5f5dbbfbd, 0xd98630206a642c08
        .quad 0xc1bcdacba27a26c2, 0xa71e6a52ebbf5ba1
        .quad 0xe93c5405e28809ac, 0x2e15a1a34ed27efd
        .quad 0xa04d213f41af6069, 0xcceef5df1dd253d3
        .quad 0x33180626a3846309, 0x5a55d9cac47b7c78
        .quad 0x172f22e52c94e8f4, 0xdebd96092d83ff30
        .quad 0x9a0e7c130ba96df7, 0x512301eef2858003
        .quad 0xa1cedbc426f00527, 0xd12412fc7b975375
        .quad 0x6e2e21f8fea00a1c, 0x42686aaa862a44ab
        .quad 0xc3daf803ca6a3c60, 0x5b94e600afde0362
        .quad 0x75daecba981fd639, 0x66f6eca18fb1d12b
        .quad 0x8de212d1d570ec32, 0x88805c846e2174ce
        .quad 0x37e3de96e42093d8, 0x52c8342bb895cdd8
        .quad 0x111fd755ce857ea1, 0xfc5e1974935a7439
        .quad 0x8c4ca8b4a4b83088, 0x6743d3c5ea7dc915
        .quad 0x865d1b90ef1fa3c9, 0x6748c845e70818cf
        .quad 0xc836f5a851cd46db, 0x69c6d7c2b7c9c0e5
        .quad 0x5858f5f57a801a75, 0x057f5e61dc61a1c1
        .quad 0xdc8ea56d4b1ee2e9, 0x3b14dc6ca1b6184b
        .quad 0x94e5c102a18cf300, 0x10cc41d7dba18e29
        .quad 0x6d26773e26b194a1, 0x407d0874745d4155
        .quad 0x2a395c65fe009dfb, 0x7825f0a3dbf1fe71
        .quad 0xcecb49b4f8050b4e, 0xb83207a1f56db1aa
        .quad 0x1c750c0b8c753820, 0xd5a95b1dc2c9d8a5
        .quad 0xc71d595e876efc19, 0xc3f8ff2efdae3fd6
        .quad 0x1981c62dd7afd48d, 0x9f5440e8917f38b2
        .quad 0x63f0281fb3c7f848, 0xf64c462fbdf225cf
        .quad 0x97d0dc5e1b5b903d, 0x38785a529d134e9a
        .quad 0x6418a5cf46c0bc18, 0x66702aff2ffd88b8
        .quad 0xe2f4584fde7dd967, 0xc82725dcdf219949
        .quad 0x82a71420a8a821ba, 0xdef850efd417adeb
        .quad 0x891b3fc07a38bf97, 0xe3f396d814d614da
        .quad 0x6dff3e0fd1316fcb, 0xeaad9c9b56405d19
        .quad 0xdb134b0eaf917fd6, 0x0ef1eb6229454bb3
        .quad 0x1713b81dca6cf194, 0x080b10694d40ab01
        .quad 0xeb84f02a64c38e66, 0x483b2267d13a50c1
        .quad 0x5e93e32ab2a9282b, 0x8e436c8bcded17f4
        .quad 0x1212ad8bdc46f6bf, 0x392818b90ebaf1cd
        .quad 0x00b24b86dd6aa402, 0x4274994554e072be
        .quad 0xe0275fd1c85314ce, 0x1b5c02604a8e225c
        .quad 0x389f729a872aa362, 0xddb4442addb7d751
        .quad 0xaa4b14be00163b5b, 0xcc96f9f9f7ed5868
        .quad 0x37518872280d84d2, 0x0264396be89f86e2
        .quad 0xe00785c77c2226b8, 0x43e754ab383b25a8
        .quad 0xd9a2e999f1c9c4f2, 0x9f904112bd5a774d
        .quad 0x547729b655e935a2, 0x8b1af851624f19df
        .quad 0x8432a24ccf380b1c, 0x4ca688abfe8c7a90
        .quad 0x25fa19c512ce8909, 0x76ab75a425e7362c
        .quad 0x8eca8c419afd9b3f, 0x57fb970aca98c43e
        .quad 0x9d22b52e96ae075d, 0xa0313b991ae174c5
        .quad 0xd69fc72024dbddfa, 0xae93bdbd4dfe846c
        .quad 0x8be4cb144416b9ea, 0x31425b4c25876389
        .quad 0x24dcca0512ff2cc5, 0x38379b700b6d6c8f
        .quad 0x949564f1920d133e, 0xb5d5f6e50bf3ff80
        .quad 0xa6eaaffe2a0651fe, 0x4176b0e2bb9b46de
        .quad 0x90dfb6241c9250b1, 0x1a196c2c4946b5df
        .quad 0x0faaa70badc1bb65, 0x91fbdb0cff820038
        .quad 0xcecb07258d0feb03, 0xd2e5f957093c10f1
        .quad 0xae782574371d01b9, 0xdca6c72f3778d2ae
        .quad 0x6da1af1d292d6782, 0xb18c18141eca00ba
        .quad 0xfc06fdf68ba8e4cc, 0x6f769d64ff6ba27c
        .quad 0x5c27a6a1601971f2, 0x1ba1f7ffdb83aadc
        .quad 0xf39807c4fd22aa59, 0x7079b78efecaf4c4
        .quad 0x87e98ff52c2b7f0d, 0xf051cfd4524ac906
        .quad 0xf89957ddd235eb0c, 0xf30961825cf22760
        .quad 0x5dd6af15f64fb78e, 0xfaaa836a8a2282b7
        .quad 0xfb04fe15493b1ce7, 0x90e248ae13005fd8
        .quad 0x330d6100977cf808, 0x625928e03e12e71a
        .quad 0x66bc2f07d81a619c, 0x0a47404472bcfa01
        .quad 0x27b4ea8a52830833, 0xb259e62f9e401f5a
        .quad 0x7748c935e8307711, 0xb2177500d76f2d89
        .quad 0x74233860bcbe3003, 0x2a64e0e58986fd89
        .quad 0x11c351cf64b1ab00, 0xa52f3fa7cd79fd90
        .quad 0x9778a3f87fb7467c, 0x60517cd2928204f5
        .quad 0x1529717627e5462e, 0x046fc190e8a475ad
        .quad 0xbfea5e36debb0ab0, 0x303c38550abdc854
        .quad 0x5ffdca6700e34c4c, 0x50e52112d1e5ecc1
        .quad 0x46fb35424b0b5987, 0x1ae6723c00c5fb8d
        .quad 0x5aad59a29daf2bdd, 0x258eb5aab6df9b3d
        .quad 0x4b7bdc2a27a5c70b, 0x9ad568a0bb7b1652
        .quad 0x2d313ada670b38b8, 0xf6c56766c9b852a9
        .quad 0x327c69084224520c, 0x137331ce1a2dc19a
        .quad 0x64896cbde5b77a7b, 0x2fd3b3eb2238ef7e
        .quad 0x5811ee6c761f8e14, 0x851d85e71b0d9136
        .quad 0xfd74a6124a577a8d, 0x7d893f4192ae048d
        .quad 0x4d501cef1be97768, 0x5ab7344cc0104020
        .quad 0xb15318eadc47d016, 0x5cbd3d80893ed902
        .quad 0xc41532e453604921, 0x21f65d8b0008879d
        .quad 0x7e24040de2f46e6b, 0xa838fe33af4b173a
        .quad 0x8be03d10f088a1cd, 0x639b74006450059f
        .quad 0x443d74af08444288, 0xdd84f461b1ba650b
        .quad 0x4eeed57df1e0ceaf, 0xb11b01a6b35159e0
        .quad 0x4f6da88e45654779, 0x09e7786efd4b2eeb
        .quad 0x372340f6fbe9a326, 0xa7ae2e348d67d304
        .quad 0xc492a3fe9d0ff058, 0xf68b8f9d260cb755
        .quad 0x3c537e6e5d7c9157, 0xe5ccd0220b073bba
        .quad 0xdecfb8e98d883b3e, 0xe06361afd929edc8
        .quad 0x192413583ebdf6b8, 0x682bb0cb678d9a74
        .quad 0xdc76cfc24a6fb756, 0x82f745fafa45f927
        .quad 0xb986da141a23e742, 0xeba9b05ea3491b11
        .quad 0x61e8368b47663e9c, 0xf34e297bfa73b2ae
        .quad 0x90eb25c6e25902c4, 0x559a38299251d0f3
        .quad 0x46f93e3ab9fff0f4, 0x681f144beb319228
        .quad 0xb94eda6313eebe31, 0xa4b25ca7f617e58a
        .quad 0xfd42cb420e258e18, 0x78fa09a1460e0c4b
        .quad 0x734bf93b65579d00, 0xdaec20381bd834e8
        .quad 0xe520f0c8f59fd8cf, 0xf6c63d6b4e30f1b4
        .quad 0x2f88abf81607925a, 0x7f84daac8f6a4fd4
        .quad 0x918fdf7a0b66a8d2, 0x80c929dfb53c5137
        .quad 0x10d6bb3e6a6097f6, 0x2d42289d1d3a1419
        .quad 0xf907735b52ec5915, 0x83d56e6dcaebe220
        .quad 0xd92b67453b6c8753, 0xa940c73c5969b101
        .quad 0x101572567cc32ef1, 0x24d8511aa5f9fb6a
        .quad 0x28e293fd10406037, 0x69a1000dcd78fcfe
        .quad 0x34a5c8ba0d6e9f46, 0x7883b30599b78acd
        .quad 0x3e71e059c4242882, 0xd36e1ea1e76213c2
        .quad 0xeff53d071d8e8b93, 0x7c4caad03f801cc0
        .quad 0x420201054ae2d2b3, 0x299d22116ff00d9f
        .quad 0x3cef7d21d2633e70, 0x06f6282bc1ed6393
        .quad 0x8262785e06abaaac, 0x41393216a410372e
        .quad 0xebc8035e01495d21, 0x013e1225f700b11a
        .quad 0x474d9af835ed0081, 0xc1a362dda53ad411
        .quad 0xa3f250710b5e81b0, 0x49f53a54df05d1a1
        .quad 0xa90c399395adf90e, 0xc19ca436a4cb10ec
        .quad 0xeac7db5812c3bada, 0x43c43702a128ff20
        .quad 0x897637925334e11d, 0x4cdd8c2c73932bca
        .quad 0xac2c41bc3c801324, 0xf9ff0181da90b19e
        .quad 0x2c586fd060526275, 0x067ec34b9d35b1b6

// Row for block 4: 64 entries, offset 20480
        .quad 0x1a099704da419313, 0x55a6acffe3b039e7
        .quad 0xfcf96c7d2dd07f92, 0x7e5854312306ac02
        .quad 0x3fd1ee9d7a313039, 0x308335605e20ba94
        .quad 0x6a63449eb8c29749, 0x273b1c1eec56ca8f
        .quad 0x1d4dda68886316dd, 0x37604ccb3d0e2c4a
        .quad 0x50636431fb3da674, 0xa067b9e7e56e8d70
        .quad 0xc700ed674c41a86a, 0x1990e1bde1a5ebd5
        .quad 0x31f855d46a428cb3, 0xa54f6c7197e7bdfb
        .quad 0xbfbc51722601d12c, 0xb0b13a0bede57dd3
        .quad 0xc371e9cd2b2d726b, 0xbb7151eeb811bfaa
        .quad 0x65f8c12c423fc5ed, 0x5078ebd48babc028
        .quad 0x82882c077405ee6f, 0x37de382cbc852afe
        .quad 0x72cb14c0b1bc9dd6, 0x3faba547f69085cb
        .quad 0xd4df110e5b199ded, 0x8a5d19d76014610b
        .quad 0x95f4e47603038112, 0x4be17d94bed904da
        .quad 0x9b188c15c9ab0960, 0x26e512901f564441
        .quad 0x8311f29fb49b1c09, 0xe3b82bc0e2223596
        .quad 0xa262320f3ff17fa2, 0xa1abf5bbebcc3237
        .quad 0xb788d9f652f92f2b, 0x7d08d02c0f3619e1
        .quad 0x82f26ed3477c06d9, 0x680d6ffa3f8cc538
        .quad 0x377c07ea46cd927b, 0x2e935b3b55e9611e
        .quad 0xacf6f012efba2050, 0xb6fecd0f3d846020
        .quad 0xe666676aef1e10f8, 0xe8a977dad512a798
        .quad 0x7f7edd64612cded0, 0xe2dfc69b19ec7769
        .quad 0xf1b7b62cc34bb1b2, 0x8a153ce1972bd9d6
        .quad 0xf115d2e7023378c6, 0x9678a392481d8860
        .quad 0x1b60c318283eb242, 0xb2e9a76f84252e3c
        .quad 0x7c0d0bdd909f8e4f, 0x0d0df09934fe3af6
        .quad 0x3d886715c7cb3da4, 0x13a4af3a1eda152f
        .quad 0xb0cf11408e860fc5, 0xee57016f4bf02e8f
        .quad 0x0f8b0163c7542610, 0xccba157076176012
        .quad 0x9f180f3c46f2aa8d, 0x70893abfebe8ab3e
        .quad 0xeee6be112fb276cc, 0x9f8d07f5ca753442
        .quad 0x3ee069d1b9e9ba30, 0xb26403b455aef680
        .quad 0xb4769186bf808717, 0x8cba009fdf5b7e95
        .quad 0x6e66595e4ac2bd20, 0xf26a37967c552896
        .quad 0x666171f2820b5f2a, 0x9c449630e2eb6ed1
        .quad 0xebe1e2cf60661ceb, 0xa3196fb1db5c9bac
        .quad 0xd5f0c757360c61c8, 0xfcc2f00becaa79f6
        .quad 0xdc38f53c4a143e17, 0x8bcb46d4f701378d
        .quad 0x0def6c8718d6f242, 0xd5ab18e7103146a4
        .quad 0x313531a5b1dd9f3f, 0x9175701e0fe64628
        .quad 0x397f687cd4effa3a, 0xca93a2e5056c9611
        .quad 0x4f591d6729917fa7, 0xbe019e5f296b9cb8
        .quad 0x598a829b89d6be58, 0x38afc37594440a12
        .quad 0x14a8fe574f2c7b3b, 0xef40cdb9b7da3c7f
        .quad 0x06a054cbae291e4b, 0xe837bef919fba8ae
        .quad 0xc5a0b2f8b8be06ed, 0x4e6449050de1e9d2
        .quad 0x41fc373398579940, 0x74a408b0536cfb19
        .quad 0x422496fae662607c, 0x2b178c1f09707115
        .quad 0x191bfd3585c73511, 0x73d440e8adb30dcc
        .quad 0xc67e8a645186e058, 0xc5bead4c91628ff6
        .quad 0xa67704ae232a3bc5, 0x27c772f8b21e2e82
        .quad 0xd40e7378e4ccf39e, 0xf0beca4fb84bbd71
        .quad 0x94ade57c0dbdfb84, 0xb25928780ebf5f09
        .quad 0xd7c5ebb5b0a256dc, 0xcf72e2d5e5b4ffef
        .quad 0x2c1478e6f1eef31d, 0xcc9b65fa7f31248e
        .quad 0x9f7797e0de3cee06, 0xddecd982c9e649a8
        .quad 0x925e4157185bfeb7, 0xdd88656d46400e44
        .quad 0x49f32bd9da00a1f2, 0xfea5587f6aa03d07
        .quad 0xef8273b1adec4f42, 0x23aad569377d36de
        .quad 0x97359870db5b8ae6, 0x99e3b1e6d07f06e4
        .quad 0xc551d5093f68c9ad, 0xb3e678b6f6e3beb0
        .quad 0xfdd0162f049376f3, 0xcaf73043e0726d82
        .quad 0x4fd677582c6780ed, 0x5a701fb9452c9e31
        .quad 0x1a2ab808b746bafa, 0x385f2d1fcbcd9c7e
        .quad 0x23de235ee2fba275, 0x87afb4e56e215b41
        .quad 0x03b6beb001393f2f, 0xca335f13bdf57a9b
        .quad 0xf14e0cedc6f9cd14, 0xc955dd7c986948a6
        .quad 0x2c75ecf39c4126bd, 0x63d76df77312d760
        .quad 0x85f0d302b0c04a45, 0xe47385de6c1a783b
        .quad 0x4eb3c32c7b76cde0, 0xd50d7e1faaefb8a5
        .quad 0x5a1f4770ae9712a7, 0x72281ff0d3a51c10
        .quad 0x4719996d73156ea9, 0xbde8b5eb7367312a
        .quad 0x22d05737aadc16ab, 0x6e916517de278af1
        .quad 0x5d87c8fd58c1b634, 0x23873c0383d1949f
        .quad 0x8ce60600167efb28, 0x0bfa195b536687de
        .quad 0xbd8cdba09ced5e54, 0x8c46b6c1bf65ea40
        .quad 0x33d065696dc48799, 0x78f53c90d0a8f56f
        .quad 0x20d41c059881a344, 0xc42a4388772259f8
        .quad 0x252c4a36bd535af3, 0x0ef005e288326c24
        .quad 0x9311da7f45227812, 0x9ae81868966a06cd
        .quad 0x9d827371d4ae498e, 0x9185262cb4ce7016
        .quad 0x252518fdaf97abc4, 0x3cff8f597f5c25e1
        .quad 0x57e63520b2177f3e, 0x5e0eed0e930652ed
        .quad 0x4d4c1fc98a1f088f, 0xb4493ca01bddbc42
        .quad 0xab1a6ca2bc15bad6, 0xb58802ebbfba6343
        .quad 0x102e0f8642b8a3c3, 0xc209c309ebb19c2b
        .quad 0x7b27281109bb1216, 0x7ce1c00d874e543c
        .quad 0x461483122bf44239, 0x1263c2047c54a5fa
        .quad 0x9066eaa9dbe3c084, 0x2d298101bcd38b67
        .quad 0x722a00f7c6e0fb35, 0x6b426d1d977d3e1f
        .quad 0x1053cef71846e1c2, 0x9067ac45162852d7
        .quad 0x2b599041c7f79994, 0x9c10d8bfef60d85c
        .quad 0xa31fe7187761ab92, 0x3148a3fcb71d7d72
        .quad 0xbd3ebbddac91155e, 0x733a53710e54c31b
        .quad 0xbb27e8e737785785, 0x14febfbeae6743d9
        .quad 0xb7e6b8ddfb0bd13b, 0x16d8d530c0139727
        .quad 0x4d3ee60cac4c0019, 0x2bb98af3e14bdd2e
        .quad 0x32915167c9b2fde1, 0xbe5290e87900215d
        .quad 0xce858c677bcfc8ed, 0xde4c4e0e5d3ddbd1
        .quad 0x8f3ece9fab0c045a, 0x49bea6293628ca4d
        .quad 0xbe976834d9f2d53b, 0xe859a57734cf8b05
        .quad 0xa0ee3dcce5c3095a, 0xeb22c17e479b5374
        .quad 0xef23d28cdb9db17d, 0x90f6b1a821f4a6f2
        .quad 0xe7d9e4107a44ac4c, 0xf230cf624756797e
        .quad 0xfcdc1c366fc58ed3, 0x9ed06722125c7d10
        .quad 0xfd3b4d582fa5a8f9, 0x744d8322063e4a16
        .quad 0x2eb0d6ba4f954b71, 0xa2a4bb8d0038e457
        .quad 0x604a5c2935080a94, 0x5589eda0c91901fe
        .quad 0xccf764781dc95d84, 0x2048c8b481c3bbeb
        .quad 0xa92f5f9ab06fa11a, 0xecc140b400508c88
        .quad 0x3f874d785edb8f12, 0x1dcf6f45ab0b298d
        .quad 0xa014813465f863a7, 0x43947afb233f7861
        .quad 0xe985fa63e8569353, 0xd6c598763f760a93
        .quad 0x2655c6cc28a08128, 0xc2e66a037384ec43
        .quad 0xb6d7c91528d33659, 0x150ce63afb2f8715
        .quad 0x7fcb7163b46a77c8, 0x266b6947d7daa5dc
        .quad 0xe445337881063d78, 0xf04d2a3848b5020e
        .quad 0x684059ea54b8dfd2, 0x89eac53f70ba9106
        .quad 0xe76246fea0af117f, 0x3d3bd5f87325a694
        .quad 0x8fc3a031d6bce06a, 0xa5af42b871aa8eb1
        .quad 0x447f325cf9c39126, 0x4f89f5773f0f3019
        .quad 0x7de92f5c50f940ee, 0xfed3bb5cd98485ce
        .quad 0x35ea8c51aa20cc64, 0x1d3c022939d11194
        .quad 0x35bef2032636ad60, 0xbf0b6d1be5cfb0ea
        .quad 0xdfdf493925da68e7, 0xa2263099f9b4c467
        .quad 0x6fac2cc85ec7452a, 0xa45738eee6b59d2c
        .quad 0x53a0c635835c31b9, 0x014fff567441934a
        .quad 0x1aed3e64fb125dc5, 0xbd7cb7625b22fc87
        .quad 0x74310a01ec698cdf, 0x491a6211f2bc30b4
        .quad 0xbfad73cb7c8cdebe, 0x1d70d9e7302f3ae4
        .quad 0x4cf2981092ddbba1, 0xbdda161cf736f159
        .quad 0x7c05fcaabed2525d, 0xcdcd3e6071ec40c3
        .quad 0xbad45a33e984245a, 0x088b6af53efe7bfa
        .quad 0x9415fe6cb2eb17ed, 0xa1cbd422a4099414
        .quad 0x2435b3bd565c556e, 0x5895dfb91d4be381
        .quad 0x591221807b75fcc8, 0x46199979eec943ff
        .quad 0xb2678de98c0bd4a1, 0x98b631279dd56cf7
        .quad 0x1576602e59b2d0db, 0x5be99a17f59d1cb0
        .quad 0xf8fca7aef20150cf, 0xc3a67e8dcd0a97dc
        .quad 0x90475ac320c4d77e, 0x43ba5f6d2d2aba26
        .quad 0x4900b7cedb08cc89, 0x706fc7c7444f63cf
        .quad 0x5607914e0cea97bd, 0x8bc048d6c30e728b
        .quad 0x2a2253527331ecdd, 0x155d79f8056d78ac
        .quad 0x464123f9cb77ceee, 0x92753b51478a11b2
        .quad 0xf2c26087753d17b1, 0x369c950dfbf5f961
        .quad 0x73d1b11f0de21c37, 0x08cd44c02a125910
        .quad 0x740ba62e8fed2d5e, 0xedea3c0168707a0c
        .quad 0x8a0345ac08567d42, 0x7b501b1da7a1ae98
        .quad 0x47392dd3d2cf49e0, 0x110b5cb129b36b88
        .quad 0x06d77d57af9776f4, 0x696fc0cfbeb5a2ca
        .quad 0x2425c77f15fc4c65, 0x45260b06323c6926
        .quad 0x0eef700b8f238226, 0xd569597143cd1089
        .quad 0xcaed80eb614cabc8, 0x8a61831649579dc5
        .quad 0x5e40e04ecd821fa9, 0x966676d5ddbe739d
        .quad 0x776f63e12ed6472c, 0x01f75f854e624824
        .quad 0x8f4f38a2b13b3c58, 0x63bd458574c296b6
        .quad 0xc356adcffd81be70, 0xf1cba3b5216bcb97
        .quad 0x21884b121ff26f8b, 0x47fbde4df7f54f9f
        .quad 0xde9416529853d67f, 0x5482e57d47115083
        .quad 0x980a4f9e1cadc6d7, 0x5a4fd07da8a83488
        .quad 0x39e421603638b49f, 0x16a99c6c20a0d14c
        .quad 0x201a59e0e0973248, 0xe7041d8a5dd217ae
        .quad 0x37c06b757cb565ef, 0xc4e6e1fe35857ff6
        .quad 0xd50e371f20044cb0, 0xf6fbda520c310a6b
        .quad 0xe2a5abacf2e7af92, 0xff5945e50513959d
        .quad 0x38d9f64610ea32be, 0xf947084152c4d269
        .quad 0xf63df1da673ab829, 0xa4a4bcc8135e048a
        .quad 0x257beac981f1810b, 0x392240b596f1a317
        .quad 0x32d527d5343a2fed, 0xda5e5602404297e8
        .quad 0xd2fe307c0f3d9a5d, 0xc1fcb0d05c7a2228
        .quad 0xa05e0070fb4347e7, 0xbe0eec08e4d87b8d
        .quad 0x06c7113957742e6c, 0xf4f4f86b996a6f89
        .quad 0xda133c3bcf590da6, 0xc84902499393e22f
        .quad 0xcdb2f9e3d4676969, 0xf6ba3ef777283aee
        .quad 0xba316631be34a124, 0x6cf6b5f7efcc511a
        .quad 0x5e1981640262a9c0, 0xdaedd70779e14d86
        .quad 0x218a4e2d970f8c17, 0x82e98181931632c8
        .quad 0x787bf58aed37a326, 0xb2ce287e509f53a8
        .quad 0xa13d0739317da649, 0x3b0cd9f4d9dbdb14
        .quad 0xcf7ec8ad46ead638, 0xaae79fb801b53c61
        .quad 0x2e311a27219aaaa4, 0x5e8373c10fea06c2
        .quad 0x8616cbcd09d5dd64, 0x7542b592e688feca
        .quad 0x6b847f09edcbc9c3, 0x26150782cddf00a5
        .quad 0x875dc67b332330d9, 0x99a420d835bc6ba9
        .quad 0x91c6aa06a84daf59, 0xab74d9926fea9d2a
        .quad 0xb1d01af8e2919433, 0x9e420a6079ea6df2
        .quad 0x8424923d45024a17, 0xffba1d5e41d7e933
        .quad 0xb74868d86af407d0, 0x775c04b65245a8d8
        .quad 0x72799bae74733b67, 0x4441500f5ac66519
        .quad 0x6574c504e7e72bd2, 0xc940ac13a730bad4
        .quad 0x2ee54f3214e619fd, 0x50cdd6ba5165216f
        .quad 0x0f7f38f296b65a95, 0x513879f3a8e06040
        .quad 0xe9749eb71deb8d31, 0x9b81fcd4a35dc425
        .quad 0x4e8eafd8c229d4ee, 0xa8e0230a9523fee6
        .quad 0xd5f535c95a7a0599, 0xd497c3f1e4782787
        .quad 0xd7ff07e1135c2cf6, 0xf66d660d8db2e4e8
        .quad 0x122ced50728497c3, 0x35516ad00bc1da21
        .quad 0x48ca2c4bddb45d22, 0x67e7b03117aae563
        .quad 0xd39c1694cb4936cc, 0xb0abab2af46337c0
        .quad 0x8fd77d6a27a64ec0, 0xdb549d7d1ec12074
        .quad 0x5f302107d1dcf65e, 0xa85a340b6edf21ac
        .quad 0x778294598e107b58, 0x3a7fc8510da3a91e
        .quad 0xa0e4dc485b14c156, 0xdaf59e2a39347daf
        .quad 0xe2685818638b2d14, 0x2e869c4b1ab99129
        .quad 0xf403566b42d46e79, 0x50ae79624642a4ec
        .quad 0x6e3b4dd94b4a4c24, 0xe7a5d08525d63476
        .quad 0x1e8bf0165ab123f6, 0x3c7a143e4658a47a
        .quad 0x8e21aad20358974a, 0x0426ed1865df3593
        .quad 0x5df21add371e9030, 0x2ccbd130a929be36
        .quad 0x5fbef49aca923e0c, 0x9d52ca3d2673b5ca
        .quad 0x0338ec92287a0410, 0xcf33c042b8ad2566
        .quad 0xb05839bf9fcba4d5, 0x06cd811962e737ec
        .quad 0xe6dd894aa2e303b9, 0x855ece83fa3e5735
        .quad 0x2b11057eb7bfd2de, 0xa8ca5ade6917b4be
        .quad 0xd86e9530f29e0807, 0x60b71f52cc99d333
        .quad 0x9d51fdef71599ab1, 0x5ad30b232cb1f233
        .quad 0xae56b7da50a6868d, 0xf2e71c0f95e2180b
        .quad 0x3b73e68c6e8045cf, 0xc04dace8c4b37d2f
        .quad 0x4f983a3cc59fcc49, 0xb163e75bed39424e
        .quad 0x68fd423c15bf7ea0, 0xe6f89c20c174166d
        .quad 0xcc7b4bc3f177dfa6, 0x21fd45d94d3f8bb4
        .quad 0xd71e44c8fe67925b, 0xde887e089ca9aad3
        .quad 0xe99e7ec190633098, 0x4ff5d231073da820
        .quad 0x5026bdfc089d978e, 0xec17e7fcbe3dd0ba
        .quad 0xca4ba0e5bdceee2a, 0xdefd02a3b8bfda74
        .quad 0x284b40b916f335d9, 0x4e547f4d96ffb123
        .quad 0x30c545894fc6848f, 0x7cd806c30e2b9acb
        .quad 0x569c8fe3a1851c48, 0xbefb6a59d967f043
        .quad 0xf63896c4e9003e47, 0xbb6ce66acd3e6747
        .quad 0x1ecb3ed0f81d519e, 0xbb2bd0b04a4885a1
        .quad 0x094353d430991e49, 0x744424816fefa66e
        .quad 0x8305344cd1cf8dfc, 0x80ed57c3daf3e668
        .quad 0x03c6fed7428a1bd2, 0x7c5f45d4a0fdc4fc
        .quad 0x3c536afb1e6734e3, 0x569061425d494fb2
        .quad 0x70e6f142afa1c748, 0x3a6ab6a37ac3710e
        .quad 0x153b80acacbaacfe, 0xab0e782a4d94079a
        .quad 0x3697b89221bd41d2, 0x34f1c14ea8db9082
        .quad 0x5aa497a0a438f16b, 0xd821826e559f8f7b
        .quad 0xd9c4a26bb34fc41e, 0x8a9b0517736eb3fc
        .quad 0xc42cc930abf4b5b6, 0xba9dd83bbbcf22d8
        .quad 0x7d755530935cb8d7, 0xa774d2987266a185
        .quad 0x13c538b8e0a6fb9f, 0xb34f9a8531a3979a
        .quad 0x6b8ac2e5bb31583f, 0xf549b26d34e6b925
        .quad 0x4fa14fde73641d55, 0xb401e6d490f628e0
        .quad 0xc317387676200178, 0xc417642b5aa01970
        .quad 0x06dd489f903b71c4, 0x13df864021c4e722
        .quad 0x5f46472bda339da1, 0x96894da6d083f489
        .quad 0xa77f645127df1030, 0x391c8d306c1b9915
        .quad 0x56bb09ff01fd4d38, 0x3363c094287f3975
        .quad 0xab2dcbf55dbbf4cb, 0xdc5db23bc09985d1
        .quad 0x89ebf50c020d46f3, 0xfa53a62db73f1529
        .quad 0xba071989f45443db, 0xdd2c4d36c51bba0f
        .quad 0x2d495b455e1a3b56, 0x781c3eddbe1b3897
        .quad 0x47886b71eace1c31, 0x463b2961afb30ee6

// Row for block 3: 64 entries, offset 24576
        .quad 0xd628d392ef24df9c, 0xa9c6c2343b98856a
        .quad 0x901b5430896839ed, 0xee627c3b8dde9f6a
        .quad 0x9f4a3057202a82b8, 0xb572c8faad96d54a
        .quad 0x5b0434a2e6f6e9a3, 0xb43730439afbd01f
        .quad 0xb9db4c7e48c98ea7, 0x9b55d373e404faea
        .quad 0x7f269dfc40091ce9, 0xfd5e475d3149a322
        .quad 0x2712f3ffbd88309e, 0xee9c23e8d4ba2feb
        .quad 0x9ec6f8d6de11c7a3, 0xbc60c95cc293fe2b
        .quad 0xdd374af516d242b5, 0x237a925992afcbf2
        .quad 0x7f04473407fa4a3e, 0xe74e87e464088890
        .quad 0xf0b67de5303fc4c5, 0x0c7f626448df2740
        .quad 0xffb1062ac365b4b8, 0x9f8b8dbea1700b94
        .quad 0xceb62fb35879e471, 0xe3f4c79f2a338ac1
        .quad 0xa931bccfda685450, 0xcf9c1bce6087bb49
        .quad 0xce39d96ff76dac0a, 0x2ea69b20de3e4f41
        .quad 0xf7a61650fb8b4ebc, 0x52c98aebca22246a
        .quad 0x7417bed424f6b252, 0xbfebad7722f0e103
        .quad 0x3aa969d9e85e298d, 0xd0a4acd97a888d5b
        .quad 0x988836e519e2918f, 0x0acdce319538e200
        .quad 0xf106e43e278b0c30, 0x675591165e4481aa
        .quad 0x3ff3b24da9bf43f3, 0x4586b18f6b819458
        .quad 0xf3fddce99d5fa189, 0x947153ba2903c06d
        .quad 0x139565d59630dcfc, 0x30ab413f36395da4
        .quad 0x8e241daf6919dec6, 0xdcfce0e9ff590fc0
        .quad 0x99c6b92d4a478c16, 0x0ed5d2c90115e8d4
        .quad 0x5326dcbf7978af5d, 0x15bddca2a5414354
        .quad 0x8da6ff4cdf666854, 0x719935941a0539f2
        .quad 0xa32ab0e7dd8ec7b4, 0xa9b04347b7ae7a8f
        .quad 0x7815df0ccc5ea40e, 0x4bfb3e243541ebda
        .quad 0x8a3efa0fe5a70cb8, 0x5cea8c267ee4905b
        .quad 0xac78d73d1dab8510, 0xc103583ce43b8bf9
        .quad 0x83a822228e4e6b55, 0x5b956a79b6d65cd6
        .quad 0x208199572ff82cb6, 0xdff86af8e0550937
        .quad 0x8faa5b5ec22a7433, 0x820b052139e219f9
        .quad 0xcd85fb95e74ad0c6, 0x1327b3f1d8373ad7
        .quad 0x91ca8037dd7961e9, 0xf9011fa00f6a8558
        .quad 0xbf5382c9436bf280, 0xb9622e7b7ac73457
        .quad 0x2c608123ee1989c3, 0xaea43fe0259b944c
        .quad 0x7ce91a648f4eb48c, 0xfd613220f4007715
        .quad 0x188c2a15cb2724c7, 0xf704529dc9234cf2
        .quad 0x0f735b9eea409c21, 0x08c85cf0f9cc23b6
        .quad 0x991f8c166b070790, 0x71e11a06740f829f
        .quad 0x04eca5f56d2f9ff0, 0x16db76bd97fd005c
        .quad 0xc13db89940284cf7, 0x6d63ce3ac6b47d05
        .quad 0x0045fe929303808b, 0xc4abb2322462826e
        .quad 0xb2342083574348f8, 0x156c14801afd940e
        .quad 0xd34491460290daec, 0x89f2c9e0c382ff17
        .quad 0x8fa16fe230cce3f5, 0x02236b07dfde3b12
        .quad 0x4c664f730162e346, 0x0e45534d9eec91ab
        .quad 0xd6687d70d95ce9f1, 0xecdf6aed86a8ce4b
        .quad 0x74350c3d03cae17c, 0xebfddf2a2ece378a
        .quad 0x6fd64d653564ef1a, 0x89d9777028f993ff
        .quad 0x320819ae3f6dc9ea, 0x9b00be1a6f65d9a3
        .quad 0x2f5e86ddbad2dd02, 0xd74117cd4517560d
        .quad 0x63775fcee786f0e8, 0xd43612b3ebfbd4fa
        .quad 0x957387c0443f8861, 0xd9e153137e6a190e
        .quad 0x4255f7a45daf80b5, 0xd845f168d1eabd14
        .quad 0xf6661a0bfdd58c6c, 0xbecc5b47cfa437d2
        .quad 0x22a79db981580eef, 0x9136bc238a2323c8
        .quad 0x672f0c950e703c1f, 0xea2010f1db097da9
        .quad 0x3127da244ab33bc2, 0x1512bef59a749ad7
        .quad 0xe9495bc1733ed654, 0x88b4c629119013ac
        .quad 0xdae3244a3edd4c97, 0x4eb6af55345a1ea7
        .quad 0xb7353d38d17ad868, 0x68cd3d353aef2e3f
        .quad 0x1e5c82fa69ef4991, 0xe49f8c620886d31d
        .quad 0x209f6443f424a5d8, 0x31657bd27ac6c9bd
        .quad 0x87d48bdc172aa8ee, 0xc52027a67e717fc7
        .quad 0xceec493a548ac534, 0xb7b05026c0787366
        .quad 0x4395cecdc4b6e5c6, 0xb7fd2b6f763d3934
        .quad 0x6b28061451b293de, 0x8b76c594442a3311
        .quad 0x223026b6a21f9825, 0x197eb4c88a570a89
        .quad 0x6870f2473e8de30f, 0xa05e4f0c011fc701
        .quad 0x91a5480fd79c77f4, 0x02966c4ddf58bac1
        .quad 0x964ade6d3c69fa61, 0xb9fb03e6d1210850
        .quad 0xccda87441c5edee5, 0x31cb8212b79a6f5c
        .quad 0x1046210bbef329c7, 0xbc1b9defcaf4a5e4
        .quad 0xba52b81f41836b2b, 0xc7b7900953621098
        .quad 0xa1794526601c1fe5, 0x8c241532557bb2c8
        .quad 0x73922665c0dce57b, 0xa97d57c3a7f54c62
        .quad 0x8158311e1a5e44b3, 0x18ff2e36e2aba5c1
        .quad 0x519144faef308dbe, 0x369e998788366136
        .quad 0x998edb94a258a4d5, 0xd667c84489d0258a
        .quad 0x3a97d3e48a704140, 0xe5cad41a3c00b857
        .quad 0x4b2c92f55d8a9610, 0x0b7b806d4deb1524
        .quad 0xf874339b29f8010b, 0xf8a120219320388b
        .quad 0x871730f414f93641, 0xebe28f0a64c44757
        .quad 0xa72ec816e89023cb, 0xbd390bffb6feac41
        .quad 0x095d3495e0080d1c, 0x911636a18b5f94b2
        .quad 0xe4eb9fcb3fae8a23, 0x2f99fcfa11c1ac14
        .quad 0x8ff4987fd0a87bc2, 0x99f08290f5f7a20c
        .quad 0xcc5b8a3e037582c8, 0xd4df75c8cd5da8b9
        .quad 0xd68a4f84142cc4a3, 0x351371598e382bf6
        .quad 0xe06f3893205e0c1d, 0x0b0118631976da19
        .quad 0xe5200823e944cc6d, 0x1249848bb6dabc8d
        .quad 0x695cb8e51d671549, 0xde9444dcb336e318
        .quad 0xaf57b20103164afe, 0x91451fd5e82071ce
        .quad 0xc7951af94da5e88c, 0x9f6c8821f365758b
        .quad 0xea59d993cdb8e314, 0x285a2828495916ae
        .quad 0x8dbc65e63381d7bc, 0x166800424fb83fd7
        .quad 0x86227cacbfff424d, 0xebfbdf3aeb8eb864
        .quad 0xc4fe5dc1664259d7, 0x15547d8ece896735
        .quad 0x142f3f7e5c2b2180, 0x61a5ea53a6815bb2
        .quad 0xc641aa819f2c8ac6, 0x42fe24bebd357f8a
        .quad 0x5dda094a8414438a, 0x76e1d7fc9b04f395
        .quad 0x4470630a5e2e87f5, 0x6ec6237996b3f300
        .quad 0x60bb89b70d5ffa37, 0x2488f4bd591c4b2d
        .quad 0xaf4820f4bf5d812e, 0x0db5dd38de6fba58
        .quad 0x6dd2b1b52e1dfec0, 0x10554f39c36f604f
        .quad 0xf1221731a2daf98e, 0xec605f5c88b355bc
        .quad 0xbf263546de235638, 0x6e2da0795e7f8472
        .quad 0xe72bba4e4ddc0e0e, 0x7e543905cc1fc07d
        .quad 0xbc19a9b3e5c1c7c0, 0x650cec0b01be08ce
        .quad 0x1b230a84277d5e53, 0xb61ebc49580517e5
        .quad 0xefa0d8c73c01fe63, 0x2c19dd8f449c6c7c
        .quad 0x924fa3b0b969f625, 0x5000270893a69609
        .quad 0x6fd97c7ccb3ff267, 0x029260561c38cf70
        .quad 0xb5c6085c1d2b0c96, 0xa4e95b32d417fc7b
        .quad 0x7c865c714a245633, 0xf2a59b065fbb735f
        .quad 0xf087627be36c74cd, 0x3d7b93824a1491a0
        .quad 0xd522194c23432ebe, 0xb2b59bc5bab4f275
        .quad 0x5addeba2dc81a7d0, 0x241a684d67336a85
        .quad 0x1597e26c34a6aa08, 0xca14d1587eb69697
        .quad 0x87612c4c51a08c7d, 0x628808073a8bd15d
        .quad 0x7b9481158f321c07, 0x1da17ba1a7b0f980
        .quad 0x528fd4dd1f4720f7, 0x39ea6702f9b06f03
        .quad 0x5eee2d3f84d55813, 0x280200a240dab879
        .quad 0x82e9098e5d5c0977, 0xf386151cce27a2a8
        .quad 0xdcf0a2fd8df6e175, 0xe7880026bb99a6e3
        .quad 0x2fd47d45cc23c026, 0x3e607b8dab3e0bbe
        .quad 0x8b7b6c3ee223ae9d, 0x07a1e5a44b5cc502
        .quad 0x0413e88ff4af009e, 0x333ccf851354d815
        .quad 0xac2ed3f16ad4b72b, 0x4e33e2057751c8a8
        .quad 0x96335348ee0cf8f9, 0x9fbb5a9c9b951fe6
        .quad 0x79286d9577469574, 0x2e7baf0d3f3203e7
        .quad 0x41ba0b4899915107, 0x579cbc45afbd7c4e
        .quad 0xb2fdb17422fd49cc, 0x9d915939438909ca
        .quad 0x134dd8654a7c2189, 0x5a7526da6ac891fe
        .quad 0x58f3e8e24822af02, 0x5c0f2951346c9919
        .quad 0xca47d7c3d8361cb6, 0xba3f927f48247375
        .quad 0xcc913baed79b1332, 0x0ff71a7a4a8cedab
        .quad 0xb04d942538553c6d, 0xf94c11ca70aec3bf
        .quad 0x464ca2efb45a507d, 0x05bc43dc2f07d606
        .quad 0xc45ed55058e7f560, 0x587fe290ed1dd5f4
        .quad 0x788a37a9836436ff, 0x17da1ccbdb09778d
        .quad 0xd3ed75ca5970a3f3, 0x74f6a0b47370e98d
        .quad 0x7819f66479c6e57a, 0x1fc948e1322ebfde
        .quad 0xe1a8cd6f638dadb5, 0x0728572d94e8a36d
        .quad 0x5e121c35a74b5d52, 0x694632fe4d95bb81
        .quad 0x9a545a39b177b86b, 0xdad21d45682c3511
        .quad 0xbf17dc81cfb18b71, 0x3f3ae4e619390a20
        .quad 0xc8ab0c976772534d, 0x45c49cf61030ac60
        .quad 0xe55bb9719c374e22, 0xf7ef46ed6725a4e8
        .quad 0x1d3ae1551f32ab39, 0x98c035e3d40cc3a1
        .quad 0x41f7bf7cfca2bada, 0xd9adc43ab0d0e287
        .quad 0x54dbe28f41836574, 0xa3109f7c4c460f86
        .quad 0x308e0dfb1adc9133, 0x4d70e39c604c4c6e
        .quad 0x20e723ff2941c8c1, 0x927048457e86150e
        .quad 0xc3a08683682cb289, 0x473860ec0acc861c
        .quad 0x16b4a473d29cef42, 0x830fc53e3031a29b
        .quad 0x0ccc8444ce21f3ed, 0xce04c6bf3569f11d
        .quad 0xb10079b2c61b623c, 0x9c7617c1a2c3b8a0
        .quad 0x580518714f6695dc, 0xe35f03ae85d0e322
        .quad 0x23d724eead307c20, 0x8f9110968cc8ed09
        .quad 0x88e3f1787bc6e176, 0x2440bc483d6eca42
        .quad 0xa02e021b41f1a2db, 0x9e07221ef1b1a20e
        .quad 0x1b09d58f8e4b1914, 0x47fed7b4baea638f
        .quad 0x8b7165bff73eeb53, 0xfd06b7cdae4e081f
        .quad 0x9fc97c12b30cfd5a, 0xbee1646b30d9140c
        .quad 0x369b4695c0db362f, 0xda1a136103baf128
        .quad 0x8cee17dbea6c397a, 0x2bb72e6c84b9248d
        .quad 0x6527d3300d1f238b, 0x7627b6125e3112fd
        .quad 0x6f6744ca57976eaa, 0x3532eef3f793e7cb
        .quad 0x6020214b88aec01b, 0xef1b69888405e55a
        .quad 0x741150fee15b05d0, 0x55b1411dd506245b
        .quad 0xc1408f9b1c453257, 0x664bdb9631e1e668
        .quad 0x479f6dafadd36d30, 0x7536dd3c8c891186
        .quad 0xf579c1d43f0d3324, 0x868c4d28498d31ec
        .quad 0xe2e877f151e57328, 0xc0e613c1c1acd62d
        .quad 0x8cb1ecec2e45cbc7, 0xc3ce315e7b31fc91
        .quad 0xa1a3b0948c9b5f97, 0x8025214274c773df
        .quad 0xb227d05461f485f7, 0xd6a7bd4db993c2e2
        .quad 0x452202f4c58593be, 0xa64fd956d29b00b6
        .quad 0x5ce16dc1e5f389cf, 0xd74839b1eb984475
        .quad 0x72d241098f7144a2, 0x83900fb03d516e8a
        .quad 0xb7eb6dcc1628a811, 0xad7a3aa7e5a52c40
        .quad 0xc3cf275a59a2dc2a, 0x1749334fe8148131
        .quad 0x103018e4b7d030af, 0x37464aa466626ba2
        .quad 0x50185c3f45c2a38e, 0xb37e914127f990a8
        .quad 0x9461bd4c5212f6c6, 0xdc902c679fffc826
        .quad 0xebf524145265b196, 0x47f7b205de152eb8
        .quad 0xa3c5b5ab2086584d, 0x92ad4fdbed1ba2c7
        .quad 0x59f8d4292fd2ff97, 0xda7f79825d2aa8eb
        .quad 0x7acac481d842ccd9, 0x6cbb107d2707e589
        .quad 0xbb1fa023ddb4fbd9, 0xf8787b39b6f37fcd
        .quad 0x99626e846e690e1f, 0x4fb1b4851a94958e
        .quad 0x879b179b9d7df506, 0xe3927b878accd9c4
        .quad 0xc27c26eeebb69683, 0x9f408cfcbc3230ba
        .quad 0x5d91cb9a50f102c3, 0x5f095cb53315dd4d
        .quad 0xa95de9135ac28ccc, 0xfdd1babfa8425edb
        .quad 0x30b08d941595ab65, 0x26df228510e9321a
        .quad 0x41387290bc0a5a11, 0xda8f0029ccc195df
        .quad 0xe412aaf02e8d8ed1, 0x71681b7c80481eb5
        .quad 0xabd2654089e363c5, 0xe73a75375e9397c7
        .quad 0x80b16312127da8f0, 0xc1085a01d525a19b
        .quad 0x903f3a2fd566895f, 0xa754baa4f51e9bbc
        .quad 0xb3ae54509051b8d8, 0x5b4da6ce1f912b09
        .quad 0x8ebeb74526b52b74, 0xcb9752808251097d
        .quad 0x8fd2fd2b14f13fb7, 0x7e9e3420ea8c90fd
        .quad 0x2d06a6b157d1ae16, 0x63e4eb8b11927080
        .quad 0xe09342638ec7a647, 0xad3c99312062da50
        .quad 0xad0ad6b481954609, 0xdc81c563a57486b9
        .quad 0xf5b233054540846f, 0xfe9d31d665c2aefb
        .quad 0x02d9c81fcf86024a, 0x713572b1930b0c53
        .quad 0x832120bf19b354c6, 0x1b07c1bcbf4a9506
        .quad 0xa5b37dbed23ee55f, 0xacb48cba3e67034d
        .quad 0x131b11e6fdec72d0, 0xb16c4630e0044e4e
        .quad 0x26f92df1ce5808d5, 0x9a52fe45924c9d49
        .quad 0x342d6d17e84d868c, 0xc3a40cd37b2310e0
        .quad 0xf2b89c819757c657, 0x889cd56f49510d25
        .quad 0xcde22e5b3c85c841, 0xd2134ef5df01f203
        .quad 0xcbebf09b66bb1963, 0x0f2ae32d3bbae330
        .quad 0x669da221f9a8b0b7, 0x416bbf3a667f5406
        .quad 0x264a34205c8af711, 0xfc8d016666c8677e
        .quad 0x82120c1cedca25f5, 0x5711945338dc9b0d
        .quad 0x052b1a7a1afea360, 0x3bed322aa2f1a56e
        .quad 0xcdccf92dcefc130a, 0xa4bfb69426d338ad
        .quad 0x1712f1bfeafae472, 0x53a07197bc577b6b
        .quad 0xbe693cbc2ca688bd, 0xfd588df7bdc009af
        .quad 0x6415026826331b18, 0x2b1b9ff33075012a
        .quad 0xccc4441c511a62aa, 0x49455262c0403830
        .quad 0xadf4eee95849c2a2, 0xc46cb1f1497a3ffd
        .quad 0x68bd5574077d3aa2, 0x4b9b3196de5973e3
        .quad 0xd6ae45833f341ff6, 0x579de6cf69d66b27
        .quad 0x598cc12df86159c9, 0xba274c3ef292a438
        .quad 0x0b17603264fab71b, 0xd10bd401c0055774
        .quad 0x5aa58ef6d5d0e4c9, 0x415614585bf3053f
        .quad 0x9df6ba9f65e7f7aa, 0x1e919568dcaf4402
        .quad 0x1923b34587e3c391, 0x1ed324d8187fa49b
        .quad 0x9ece31a1a90f4495, 0x7475c5537d22f1e8
        .quad 0xbbd9aa2929deac3b, 0x81aa5c34fefe021f
        .quad 0xfb00cd8be6a02940, 0xbe5a3004f4037ce2
        .quad 0xe45e0ea37ee563bd, 0xd36cd0e1d95de68e
        .quad 0xcdec77cf7a3ce27f, 0x55eeda105228da7d
        .quad 0xc8933181950c037b, 0xa7c1d5acc9319c8f
        .quad 0x41766a54cbc20bba, 0x2ae264f215e81349
        .quad 0x1022bd9b700e7f44, 0x61475958d138a9c1
        .quad 0x798839fc58e40f1f, 0xfdff957b43ec2bae
        .quad 0xd6d140a89dd8331a, 0xed5937141a14964e
        .quad 0x614a422d9792589f, 0x6582ad9e9b3b51f0
        .quad 0x56f42fc1a8e4ae22, 0xfbdf80ccde775a03
        .quad 0xaca20627b56c4f82, 0xf44077fab7a8cb19
        .quad 0x39648548528e8ea6, 0xf04b8bab5a3239b7
        .quad 0x32a79b64d010dd1a, 0x345b0c31e7efc381
        .quad 0x18fa7d7458ecfae2, 0x37f540ab52c7a0ee
        .quad 0xba3389658dc3e460, 0x7206bab6d702f659
        .quad 0x27565f60a625df94, 0x4e14607a17388e40

// Row for block 2: 64 entries, offset 28672
        .quad 0xcaa7352174c16044, 0x8fb21318deda1e2b
        .quad 0x86b887dc7f26be02, 0x0d8acaa8269d08ba
        .quad 0x3bbb36971211baef, 0x043aec3d8e762cba
        .quad 0xeeb0028a3352d3a4, 0xcf9609fbf4bdc88e
        .quad 0xb3c17ff4090ce351, 0x8f3f036f9467d3b3
        .quad 0x2ac94c4282d8e939, 0x5dc3acdbb86585d0
        .quad 0xefb088d05758f858, 0xe0dbef05e6a58f7d
        .quad 0x177715da57c14312, 0xc27770e47e90e593
        .quad 0xef1fc78cc405e3bc, 0x89640ba9909d99fd
        .quad 0x0db04c1debfe6dc8, 0xc617e06a092b51ab
        .quad 0xb4041c346fed58be, 0xd6fe80768b6b411f
        .quad 0x5744bfb202769bcb, 0xc8e33e766aac3fb8
        .quad 0xeac54b9827fe1161, 0xc97805ccc870534c
        .quad 0xd3f7f26e31229006, 0x1e1c1c0573f9fcc9
        .quad 0x50ee3a064bd20ba6, 0x8bb3fb9ee1ba32f6
        .quad 0xb1cc50b8a30b1db9, 0xaa23b971d2a0f1af
        .quad 0x67547d9914e5e7de, 0x219d9ccdac312e98
        .quad 0x3b3eb33a0d2e4310, 0x48fb775131414a72
        .quad 0x1d0eb211d9ddb6a2, 0x6396cf13e4dfecbf
        .quad 0x04baaad5de5ea619, 0x4b6a53edf49bb219
        .quad 0xf80b40c1da0d130e, 0x77e109554bcc0fe5
        .quad 0x3b4de2995a78aeea, 0x1f55f90d0a04c729
        .quad 0x9a3496a7a9f37c81, 0x9946eb5b3faecf25
        .quad 0x46bd31e260607c70, 0xb44355b890786233
        .quad 0x375493cafc19a205, 0x3f5aec01b5009b92
        .quad 0x8dde091df4457d6f, 0x4baefd098c956c68
        .quad 0xdb8869d66f615006, 0x722a451222f19c44
        .quad 0xa67c2967200947f0, 0xb4c11948ff7defea
        .quad 0x479bad9424da435a, 0x0f4c97daa5e2e60e
        .quad 0xf774350abeafe2a7, 0x91cf36f6ea56d683
        .quad 0x462962cad1fdc94d, 0x897789dc55bef5a5
        .quad 0x85e7c41124db803c, 0x30e3be4df3ae6e08
        .quad 0x6d5847f573604636, 0x66f1d8d92814c47b
        .quad 0x5cd3c7876668c62a, 0xeef95bd3034199df
        .quad 0x7ff557c7c0b9d6b7, 0x87853b6c136bca91
        .quad 0xb770b32d7d32059c, 0xcd9ec4d8f0273804
        .quad 0xf15c406e184168d5, 0xa3cb4fa2fcf1a222
        .quad 0x5159a5a5b688e30b, 0xe1a789cd1c967ae5
        .quad 0xbedad838aa5ca6be, 0xc381db66fc573898
        .quad 0xbbbe35e65c0fc508, 0x6a5c5e9f7c85712f
        .quad 0x13c549cf81b85046, 0x592434fc8b984672
        .quad 0xa6956dc9e26af36d, 0x035fa57d7e2bbbe0
        .quad 0xc83fbb17403ade48, 0x7a387d7d1e5c260c
        .quad 0x156f115a53b23095, 0x775b003707b0215f
        .quad 0x226bec0f759f3e41, 0x6274c60567a55a44
        .quad 0x853a7a3aac0be93c, 0x51b77ae70ba50158
        .quad 0xfd67303216723470, 0x1a9d47d0fdb2418e
        .quad 0xb8f2437c40e42242, 0xff8622c95c18e376
        .quad 0x1ac5105c9a5be275, 0x6b9e398e74c9b254
        .quad 0x869e9dbc213ae042, 0x81e1e63008166893
        .quad 0x0fd67d4777c26d47, 0x0d4f1f42efe64958
        .quad 0x90441067d1e641b8, 0x82f24d711984c6b7
        .quad 0xa92242383d8abf00, 0x8e319107a5c5605b
        .quad 0x9ccc0cccf365c564, 0xe7512b43bc72334a
        .quad 0x7bcd00f97a5b14d7, 0x443c94866c3f2661
        .quad 0xb394f1b222ee3cad, 0x2efad08fc4048ee1
        .quad 0xbd549ee0528dec79, 0x8fabd19bd2288503
        .quad 0x7aaff46c7b3b413f, 0x384c7cd4a456c3e8
        .quad 0xb42c924a55d7c48f, 0x8eb4b7ecfa4f4a77
        .quad 0xb228ac611a658c5c, 0xb10b41a353eb028d
        .quad 0x0b38dd6c75fdd3d4, 0xffa138d4d5667604
        .quad 0x626b1d0490e8e5f9, 0x81ea23b707de48ea
        .quad 0xf53df64e1f9c5b75, 0x81ee797572be20ef
        .quad 0xd56e32ca3a87847c, 0x31e46aa1d3e8b657
        .quad 0xec291908a01043e8, 0xb81629e31f96d340
        .quad 0x505e369d3f7c5b36, 0xb9ca7ef3ee9f384b
        .quad 0x33fd3c1080eb1d70, 0x3534a3e74dea169a
        .quad 0x9a1cb6ed35629c9a, 0x91ed1b9430f243fc
        .quad 0x569f81b79dcf10c3, 0xf1fd25acf856f5be
        .quad 0xa2a78fa3f274818b, 0xd1cd530107ee4db1
        .quad 0x49a2d42e13ba50e1, 0x23cd80bcae172443
        .quad 0x8134427e0e567aef, 0x9b3b94b20a888097
        .quad 0x8e238480d058447c, 0xe4a8e69c4dff88be
        .quad 0xc5f39287da6722f1, 0xb63c75ea3770cee8
        .quad 0x129f1df253a13d7b, 0x4c99e0f49bcc9208
        .quad 0x6402146f4d39feaf, 0x4cacfc2131fd2961
        .quad 0xeaa3d940bf74f363, 0x982aab3ce953066e
        .quad 0xcff0018bb3f92a9a, 0xceac1057aabcb46e
        .quad 0x020e67d5556bf5ad, 0x52b08ebdf9186708
        .quad 0xd5ac8b69bda63a85, 0x9e078427a936bdbd
        .quad 0xe78300fa91fe74f2, 0xf9d911ff0fc40bcb
        .quad 0x61ba67a26f75f3f2, 0x8ca125e6c4891c20
        .quad 0x79c0d771c7d06d56, 0xaa340532b71f5990
        .quad 0x3ddd57b2fee9e609, 0x17ccee85098e3051
        .quad 0x1e4e8a92afa827e2, 0xe3bd9a8b4b0cc090
        .quad 0xe14f283500b72ad2, 0x515ce38a63edccb7
        .quad 0x19a84f612d6f15ca, 0x55a33392818c425a
        .quad 0x60e0aed4e63ce463, 0x4efeab9ae679f9e6
        .quad 0xc847c49c5ca302e2, 0x8854bfe7b71464d2
        .quad 0x2cc20a32564d034f, 0x6e7095a771a99f64
        .quad 0x85e916f2d86abe0b, 0xfb7998d18fdb008c
        .quad 0xffa4a2523fb1ecc5, 0x9c9ab8364b86c1e3
        .quad 0x9341eaed7ba19433, 0x6f1e110f9d159762
        .quad 0x10c63736e57622f4, 0xb9d8495fb9c0e268
        .quad 0x98a2cdeb8e623bd4, 0x7fae5b78dfaeb433
        .quad 0x1f6455d610c57fca, 0xb23da1402eefa8d5
        .quad 0xef7ceea3c96acdc7, 0xb55fdb17a7fc847c
        .quad 0xbf9a519e88e92b7b, 0xc420b06d320f4487
        .quad 0x49c6e86f9ba59135, 0x1f9e8e520afd34a3
        .quad 0x25290c6f1d51cfe9, 0xa39817dd5e86742f
        .quad 0x07cc3ecee6d00fff, 0xc8ee11ce90b6524b
        .quad 0x6662cd146d792dba, 0x24950fe16351dd8c
        .quad 0x5d42b9117e86959d, 0xb5a99f67cc7c8726
        .quad 0x9ce9722bcf02d137, 0xa494bf1a4b7c82ff
        .quad 0xd8ca4bca1fb6bbd8, 0x0e2ace508270839c
        .quad 0x2f88cc4c00dfd33e, 0xc014603f9b33570e
        .quad 0x4da318478bf62899, 0x1f404f300e7f4ada
        .quad 0x77690a74f9549a60, 0x2a2a75f7be485ffd
        .quad 0xe6fd7cd803134ffe, 0xbbf27f549db5f082
        .quad 0xabaa6de381230a86, 0x83a79b31f8c44749
        .quad 0xfc801c40df79c012, 0x830446b577bd7d4a
        .quad 0x5afcecad87f1740e, 0x95577bcfe7f36792
        .quad 0x97608f7e0f2dfc98, 0x6710395c58501f23
        .quad 0x7483240ad811f113, 0x54dd1549ebac7d27
        .quad 0xd9a7a63f4641f991, 0xdeb7efde1dbb09ae
        .quad 0x36e5af60266f83c3, 0x5580340d0b1ad2dc
        .quad 0x0c78ce7323fa5ee7, 0x2eee3017154ea1a5
        .quad 0x77bcff368f1f28b5, 0x6eea6187c52e649b
        .quad 0x7653b704cac2ed4f, 0x28e76efceb454798
        .quad 0xc1d16945dfe4e873, 0xe65b10070da7eaf7
        .quad 0x0cb2801bf23388a7, 0x9a17df3a557e1d0c
        .quad 0x23630d85e73bb9fd, 0x57cce1a65cba6b7d
        .quad 0x10cf426ecba206dc, 0xc3806a3cc1793585
        .quad 0x46e729f17ae172b3, 0x7474e3e2271a0575
        .quad 0xd87471a483a4e9c5, 0x822c367f42401adb
        .quad 0x7441b7823b665b39, 0x76b216d8c0c15a69
        .quad 0x51f8ecb2511e92a0, 0xa42661908098bdba
        .quad 0x4c5f18a79823ef1d, 0x0dc541d39fe87315
        .quad 0xf5e95f46ddb1cf16, 0x6047c2bef986b308
        .quad 0x14802828d4607c52, 0xbe6eebb1f00480ae
        .quad 0x798114408218022e, 0x6316bf8734642fad
        .quad 0x64ab63b8e435dc76, 0x7555dd7c6f02a22f
        .quad 0x75f72762b9e49f4c, 0x63947aa1e036d934
        .quad 0x596f3c77e44ad5fa, 0xd7955953a0e04c9f
        .quad 0x6af45594661aa815, 0xf64a1fa6676886dd
        .quad 0x80acc062cfe9fa33, 0xe786a787941f0553
        .quad 0x1f2feb9ca6c73736, 0xafaba0f1427e50ef
        .quad 0x8947b6f86a283b17, 0x160523a94b638763
        .quad 0xca28e9927845f8ef, 0xd8e88a8468e819c6
        .quad 0xee38c0d91873b5f2, 0xd899da6ad32c4a67
        .quad 0x07cf5e360a05731b, 0x52b858e84542fd23
        .quad 0xb04273aa47eb4052, 0xa15698697e72b81b
        .quad 0xdfbe1d04223cbfb0, 0xc373ec06f61d5526
        .quad 0xef9129196894616c, 0x1dd7752f227763b2
        .quad 0xe515364a16f370bd, 0xbaa19dc24ea79339
        .quad 0xa8f3254a988b0e46, 0xb55dd9d9b9b30bc5
        .quad 0xf93de26bd6448a7b, 0x8721ca3f1e6c7eeb
        .quad 0x6e6259d3fab9eb6b, 0xaf1493b1b0d456ca
        .quad 0xb8cf44197d0a2121, 0x38107fc615b78714
        .quad 0x14939990932cec53, 0x2d06554dde385ee0
        .quad 0x5ad5c6d54fe1a56f, 0x7fc882737f7308a0
        .quad 0x6d56be046480f7d4, 0xf438fc35abc53ccf
        .quad 0xed4f9e58b78f42b0, 0xce62e9e5fe0360d9
        .quad 0x8b5db7305de3b26c, 0x5b9fea280249aa16
        .quad 0xb7c11026ea270864, 0x16857f516bbec11d
        .quad 0x129948f0320fabae, 0xea4c9983dee6cf4d
        .quad 0x2f013b713ae193be, 0x4a2448a8497e74fa
        .quad 0x52d431eddf3414b8, 0x4041582e58387806
        .quad 0x80f8a8077a7d6a0f, 0xeafbf7b31b5dec12
        .quad 0x906e4c3a7b623ad2, 0x491d2a91e3d29d5e
        .quad 0xb5a9e213fc9fda5d, 0x8bcf7f31adf0a627
        .quad 0x5bd93f549a853722, 0x6b97c1cc884aa9d2
        .quad 0x52c3e5ac5a3cf9a0, 0x4f494e6c047b5af8
        .quad 0x4c7cc82ffe0d83df, 0x95edb70eb128e7cb
        .quad 0xab658d244d7e3156, 0xd9267cf97636435e
        .quad 0xfc9166ce6084e9aa, 0x67dcd8f578cc151d
        .quad 0x3e60840b1b759a81, 0x52916701d56666e0
        .quad 0x5dcf6a83aba84876, 0xaef99d151eb3ad67
        .quad 0x331b1ef4156a5f7f, 0xe8c55e75bac7a366
        .quad 0x099f53242a49f5d1, 0x9dc2977ef00b2a33
        .quad 0x5ff9d9234b1e172e, 0xc4944af59cf40a59
        .quad 0x177dfc1294d3377c, 0x014583863ecf8a64
        .quad 0x1415798452ec37b1, 0x2e037cc834905c7b
        .quad 0xbf47898da39c3e4d, 0xabfbcf9fb611b5f4
        .quad 0x044ffca249fca97c, 0xb0538be36ab20159
        .quad 0xfc046ce90e4788ec, 0x8ea63aba7a1e6467
        .quad 0x8088193a21a554c0, 0xf8e3cd8e4cff5eec
        .quad 0x60be4a9d5b0e2cd7, 0xf186808b07bc7579
        .quad 0x994c123200e767e9, 0xd00252710eec5aed
        .quad 0x52242d47dcdea5cf, 0x2343c7ab4943850f
        .quad 0xdd03f53ab0b442d6, 0x211b191b7fa52fce
        .quad 0x308dec89fc3168b4, 0x0464b0b6967c2ec2
        .quad 0x05ef0d1f2e12b115, 0x131b9af4f0829a1d
        .quad 0x8292e7e08dfa6fd6, 0x7679396150a2fe50
        .quad 0x6140d4d600242c49, 0xddd21afdba020a59
        .quad 0x9787e8415d372198, 0x31bd145d767699c5
        .quad 0x992b7d871ea1e31a, 0x167f8f4dab982ecd
        .quad 0x9092cbc567acffe0, 0x62fc6669a922bcaa
        .quad 0x55067bb998434445, 0xeb210d041145b7f1
        .quad 0xf412a1d96059a5de, 0x5d500d7d2580a136
        .quad 0x34580db4c7b2cfbe, 0x114866b1fd807474
        .quad 0x639e079e4db968ab, 0x4585799a9cec9523
        .quad 0x9bb690385f1b221d, 0x160311085faabee3
        .quad 0x85b69f7f373a99db, 0x7eaea3a9d2aaf990
        .quad 0x6a749dde7c723cef, 0xc9b6c347f7c2f83a
        .quad 0xac067efbf83caa1d, 0x7f61ea3cf573e30b
        .quad 0xd7eb2688f4ceaa9b, 0x434c33b6bfa1f272
        .quad 0x3da5297a365aaf33, 0x36101bbf8ff79515
        .quad 0x6c7d56bd9ceefe56, 0x8ebdbb85a0b3372e
        .quad 0x7ad0933d6cda125a, 0xee19acc4d566a410
        .quad 0x649200ef94f41407, 0xd92188583c3673f1
        .quad 0xcb9e4adb4829926d, 0xe8def814bd912f72
        .quad 0xb76f5ca4cd611d5c, 0xf3ab76985618fac2
        .quad 0xce15fedf24b7d07c, 0x00b1b88c34cc4b48
        .quad 0xba512918814fea73, 0x4d612a52d5f03b3e
        .quad 0xd35caf11707cf649, 0x5a05bff2e73c58da
        .quad 0xbd2f76c3e4e225b0, 0x45728bbf5cfbc987
        .quad 0x10cd360c5f0551b9, 0x3dfc2195054f94a9
        .quad 0x678b55175319a579, 0x0e1ab805ccc69eb8
        .quad 0xcbff3c4bf0ab2bf5, 0x22ccaef3063833f4
        .quad 0x887b49c955fd7a8e, 0x1294e8594f7139e9
        .quad 0x83e8ac7942d8e04f, 0xfc648ba83ed7c954
        .quad 0x94e536c8b8b99ce9, 0x5f8fa2d4f8d2b66c
        .quad 0x3d7c26e4d037051e, 0xc0eab24ed2a877f9
        .quad 0x2c6b7567106a33dd, 0x6a6070633a419c5f
        .quad 0x1d3fb25892da1b6a, 0xa4f0bcbcea929eb9
        .quad 0x62b4cc084dcd9078, 0xffad853bfff05181
        .quad 0xedf276a44292f458, 0xb67dfe1ac0059baf
        .quad 0x6ed4d14222292928, 0xf704f170c02270bb
        .quad 0x4867e9dddbc653a0, 0xe1cf11d8ebbf7d15
        .quad 0xc5bf842b1a606e6b, 0xa37eb3a0cba13952
        .quad 0x9dcddd65d4141c3a, 0xea82d402bcb6ee49
        .quad 0x893ed449435708b5, 0x15c51aedab8ebec2
        .quad 0xd5903c3becb85e01, 0x0a707de8d8847a15
        .quad 0xae83d239de5b9599, 0xff6f632ff890f524
        .quad 0xc169a0658ef12edb, 0xfa2c3629e17f484b
        .quad 0x34d668b89d87c51c, 0x1ab00edbc7da5d57
        .quad 0xf4c257d5cd241138, 0x8948bd799e5d5c7f
        .quad 0xf24f8292110efa68, 0xd1e97c22775313b3
        .quad 0xe91cbce0d96b58b2, 0x3c7494cd4b41d555
        .quad 0x8052115e102ea81b, 0x4efd2f2216b8f607
        .quad 0x4032c16d3365907c, 0x92d01825e102ba9b
        .quad 0x8d62da87249da242, 0x4afc28f5223eaa13
        .quad 0x8d4d947744147701, 0x3dc123d98447a1f6
        .quad 0x645a5c0985a84c90, 0xb8898fcfd3ba6359
        .quad 0xa83f34238c2ac77d, 0x4b4d87cb95414fad
        .quad 0x03d9d739c8059804, 0x89ab56e6699d8b9d
        .quad 0x982905bd9d3820d9, 0xbae40d0cf0c53367
        .quad 0x4231db51a8a668e9, 0xb6f6b44b6fb580b1
        .quad 0x54c1e61abb38d616, 0x24ffef6eb512e133
        .quad 0x708c55c548597398, 0x2a2bc65d5d48d2b7
        .quad 0x01cad248970f47b1, 0x8cde464151a77c2e
        .quad 0x13944d300e1e7f50, 0x3ab9f9adb3ec5499
        .quad 0x87287d8f71a9306e, 0xa44e07de32112097
        .quad 0x4a69fa70f91f41b6, 0xb44802e0c017bcf5
        .quad 0xd2026f9b6a900c31, 0xd327fb906d641219
        .quad 0x8a305394f95878fb, 0x062c6fec3644a10c
        .quad 0xd651a2da17a501b7, 0x6df0e871e1c55d8e
        .quad 0x58257ef697a02219, 0x6f37fb49150f28cf
        .quad 0xa7ed6353ded082d7, 0xf7a9b075a3880421
        .quad 0x49682d53fb0b754a, 0xc283e5f8ad5ee460
        .quad 0x69877d3952525bf2, 0x4e7f0a073ae07b5d
        .quad 0x7369637e65c7bfc5, 0x1345d4e3ee868f3e
        .quad 0xbbcc4b2b121436f4, 0xb24225cf0d1bd681
        .quad 0x38e25ebf578c3ddc, 0x680953b9f1fc8e77
        .quad 0x24f34dbc5ad1d712, 0x46fa8adef8ff6281

// Row for block 1: 64 entries, offset 32768
        .quad 0xf3c830aa8173e2fc, 0xaee9306f08cfb38d
        .quad 0x3ce3fd8e0efb10bf, 0x9690d6e855ef7222
        .quad 0x42cb611dbf739142, 0x24f6ad05412f5659
        .quad 0x55bb10ca7b5b46dc, 0x53ecc611170f1b8c
        .quad 0x87c0c4acb9e63fb5, 0xad701af2e1ac59cf
        .quad 0x0f1b11683189adb4, 0x3cb82668939fc4d0
        .quad 0x5d92f86b769ec809, 0x22d0a5206199a41f
        .quad 0x949678a70382ffa6, 0x21c7209f792d6ffb
        .quad 0xfd3ffdc78500e3c4, 0x0e3f76d1027b7778
        .quad 0x3001bbe619327f82, 0xe853483ad5d1f896
        .quad 0x50782c971982ae2d, 0x1c87e1f232b84870
        .quad 0xa61f5c0e51ba5372, 0x6edd90a88e770a37
        .quad 0x3f908c269b987e3a, 0x2770744634515eb6
        .quad 0x3f998be390a2920f, 0xbe7d498f170bcc32
        .quad 0x29db4e0a3eedcb35, 0xd035f8b1ef6cde76
        .quad 0xee67dac96cb02de0, 0x507518acc0622e52
        .quad 0x9ab257f459793194, 0x979e68acc4208dfe
        .quad 0x539d4f1cbb32ce8b, 0xe0991bea041ff7f9
        .quad 0x06cde6e450b37ed5, 0xecb7c4fa9ea369ea
        .quad 0xb131783203bb7c06, 0xccb53375a66e145e
        .quad 0xaa4ec2d5b131bece, 0x1e67bc673a0edda5
        .quad 0xf08fcce7c3f0203d, 0x894153c4bfb4fddd
        .quad 0xd0afca8129ed9885, 0x4cfbe2a4c8749b52
        .quad 0x4b73bcb084682418, 0xd932e6243bf50c15
        .quad 0xf7ac0270afa3c727, 0x2bd9efb63c1dedcb
        .quad 0xa983b9cc81cd27af, 0x85888c0592853a24
        .quad 0x1714569738487e70, 0x0cc004aea8988c75
        .quad 0x967d73e1a1b287cc, 0x56793636ecf24319
        .quad 0x82812e34c781b8e8, 0x046c2e8375bf200c
        .quad 0xead06cdc6061c27d, 0xb3d0bbd78dbb82d5
        .quad 0xa855ddaf6e7c4b55, 0x46510a5138f90fb9
        .quad 0x8c609b6a451c3e61, 0x4f42dd8af48105ea
        .quad 0x9b87be168ec19c07, 0x25e6be87b44c16da
        .quad 0x687f885f00054545, 0xdf08ec99611d3e1f
        .quad 0x3e8fc41573c84693, 0xef112addd955c59f
        .quad 0xa5dfa6b39ed15f48, 0x746732b74ec7b906
        .quad 0xf23ccac517e8a1b1, 0xb567e719e12d2a6d
        .quad 0xc1c1f969282e54c1, 0x5da8e9697bc84221
        .quad 0xc7bb0fd37667e070, 0x2332a86fc3c3c1d1
        .quad 0x03c1cd3bb2dc2e5b, 0xe93ddb79c964c797
        .quad 0x7123e94741e1bf9f, 0x0a9063cddff48a90
        .quad 0x6fed8fe06424d415, 0x39a9981e49bf7fa6
        .quad 0xd6739e4199156bb2, 0xb3492746e3d911e7
        .quad 0x69fad6aae3778873, 0xf3ab739fb30159fd
        .quad 0x2fd860837900e8e0, 0x76585586edbef170
        .quad 0xd4a6be19d016b023, 0x6358750cb3270fb7
        .quad 0xadf223542cdd4fa3, 0x2431ea8fdbd01b71
        .quad 0xe27ab363f9d2660a, 0xf2323e8ad5adf40a
        .quad 0x26cbb915f980b10f, 0xc06a15c5e41d10cb
        .quad 0x501fe7323533202d, 0x498d312599f24152
        .quad 0x12ea3b52e746e769, 0x2a585bd4db3744b5
        .quad 0xe22f2c3f61fcbb45, 0x66ee858f51ee5af3
        .quad 0x0d06146d19df2361, 0x5174bf8b8194b00f
        .quad 0x8be57e3787f7a73d, 0xec9714519ab20eb9
        .quad 0xb9a2c1b30574c708, 0xdedc31bde276ec95
        .quad 0xf714e7882591d11f, 0xe5db129d8477f584
        .quad 0xdbee7354fd0e5692, 0xc481aaba7d7aabb2
        .quad 0x838145e60ecf23fd, 0xc99a7ca454530fe3
        .quad 0x26120db65e487fc8, 0x81bced5bd7619068
        .quad 0x2124470215995090, 0x578b7b71743cd584
        .quad 0x389648f0c921ebed, 0x04bedfb993d6b2ec
        .quad 0x40d8591cb7b63739, 0x3de25ac8f4757aaf
        .quad 0xcae5327d6ec0d6a8, 0x4de030447d0e5b98
        .quad 0x8f47cb78c5afe1d0, 0xa1b36353d8d6386e
        .quad 0x02200e7b4c37f7ad, 0x61c9342b9f44a240
        .quad 0xb59acd89ebb26215, 0x78e71ac609966f81
        .quad 0x0f5f1d45e1b34c41, 0x6287571efaff4072
        .quad 0x56b20248cf680e8c, 0x7ca2a1b3be616f3f
        .quad 0xcf306972666e7404, 0x6decf0ca541e04dd
        .quad 0x241d1baa6b15e0f5, 0x4fdd5cb086c931ba
        .quad 0xa8b0597abaa9066b, 0xc71ed5144bc9800f
        .quad 0xb257dc187895e1c9, 0x26f11419601f68e9
        .quad 0xe10a77e072beab32, 0x5f5d27c01effa368
        .quad 0x17f2c53650d5b2bf, 0x2f14d1429b5101dd
        .quad 0x62226fa90c94d631, 0x4c6950ac9c467701
        .quad 0x51504e35d22bd2d7, 0x0d2700f811d58b4e
        .quad 0x389892637d33c86f, 0xc11595500377abca
        .quad 0xbdeb49cc7e110928, 0x5cd3d45023643190
        .quad 0x3415ae795e9b854b, 0xe1d01dbfdec7713c
        .quad 0xc4a6e390ef419ddb, 0xced14b88b6cb17fb
        .quad 0xaf56d26d77f9202b, 0x000711095f9dea1a
        .quad 0x038784e1a16050e3, 0x15bf5db5c7530d29
        .quad 0xb95502670ab84ec8, 0x5a392e3b30fcc270
        .quad 0x3c3797df97c69baa, 0xb73ffdfa35248277
        .quad 0x9fea609e2246b1dd, 0x81542c9234d177d6
        .quad 0x2fbf71dc215d5989, 0x1fb0f99249e5cc25
        .quad 0xb95c44676cd25857, 0x4ae76baa63da273e
        .quad 0x5bb128bf11cd5bc7, 0x6b7243029a0d8e9e
        .quad 0x4e177619205fa544, 0x52a62366e5a8949a
        .quad 0x3c6e14452693021b, 0x4d8d3356dc92e8b2
        .quad 0xd367a3d55e2f1fc1, 0x800ee047403966d4
        .quad 0x8d97b6bea6a1bd2d, 0x13a86e8b95f79eb5
        .quad 0x3d9f64b1f611f697, 0xfec8d0f3e2241732
        .quad 0xce3aa98807c74721, 0xf1fb6494b59257f3
        .quad 0x5a7cdde8d7e1015b, 0xa05e733483c7d430
        .quad 0x5af0a08e16f553a4, 0x648b7d467548b0c9
        .quad 0x96816dc4d9451132, 0x6c4e59d9854ff335
        .quad 0x19217df27fc6ca00, 0x0baadc864228b28b
        .quad 0x0b2b239bfcbc79b3, 0xbff50738899d9668
        .quad 0xf75ea7c550381008, 0xae4c1413518624b4
        .quad 0x7acacbdf15f1a49f, 0xeb3b0427a69ef82b
        .quad 0x53a75b1551e62de4, 0xd9cd9b7ee50b815f
        .quad 0x22fbe0f311087061, 0x056a9001ba113c3d
        .quad 0x0a83ff3b96f17670, 0x4fe57a5af1e50661
        .quad 0xf9e86a9c4b78a949, 0xe109c7880997c3a2
        .quad 0xd61d201326bddaca, 0x181552d6a44ba719
        .quad 0x69b74bf9d2c57c82, 0x0e4677d4bc2a2cd1
        .quad 0x64b59e18b35bf24a, 0xb59b753187564bc2
        .quad 0x6a53ee903f1eddac, 0xf3eac176a4ad2a2b
        .quad 0x66c45213da514aa5, 0x7efe68db499c6b03
        .quad 0x4efaa99cfa0176bb, 0xac84d88d93ffbd2c
        .quad 0x74a6e2a32213732c, 0xf0474abbe9144731
        .quad 0x82b073998f152752, 0x339e9af1c143ddc6
        .quad 0x05dd350abfb8f5fe, 0xd149421b3887bbf9
        .quad 0x3d87bb5c121a1e7a, 0xf66ebceaf5c8048b
        .quad 0xe0f8f35231a5e039, 0xa8f4f5780eba4254
        .quad 0xcaef95ff3a6b2d80, 0xdcc3e6f565905536
        .quad 0x93ebde55c24b3e28, 0x8b4912cda44ef786
        .quad 0xab6f76cdf6d2568f, 0x2bc6b92c8b32a79a
        .quad 0x2863fd2b910f26df, 0x4ef027bb3a0ce1a5
        .quad 0xbf12f6dc7f4fbc27, 0x281e41e471448a29
        .quad 0x90688a0324e58e20, 0xb79dd08894cb1985
        .quad 0x4c518eefe800a7b4, 0xf63099c9f13a466d
        .quad 0x664b1dad8e7a860d, 0x8af5cdd74bdbdca7
        .quad 0xd01f13c22f05873f, 0x3fa94e123b35b984
        .quad 0x6eb9efe3f66d75b5, 0xcb108732b8aa3eb9
        .quad 0xf4520caadc5d7fe4, 0x15ca610753ff662c
        .quad 0xc981f73a87adeda7, 0xcda48a712d9a33d6
        .quad 0x569596cef49a9102, 0x82f521e380c219e0
        .quad 0xcb850f3b34ec7001, 0x7e2c2265f2eeef3f
        .quad 0x450eb2e0ef5c557f, 0x17e529204c9420c1
        .quad 0xc8079d7019bb4d55, 0x9885c30530e533af
        .quad 0xae6c366329881701, 0x437b196663ea1373
        .quad 0xd1bea649cabbb9da, 0x0479ac8299ad0332
        .quad 0x83e593ad946f5bc2, 0x77edeaead61a97e1
        .quad 0x262c1203e742e457, 0x4afce972356c9c51
        .quad 0x083eac440d07d499, 0xf5c03922d4c4e4e6
        .quad 0xd5ac88abf2787c86, 0x07db287ff80aa189
        .quad 0x8d2d2c6d7d341606, 0x7b04c9deb3cc18d3
        .quad 0xa980f55c411166c1, 0x6b97030423deb602
        .quad 0x1fea15c07bbc2010, 0xaa80e82551a24674
        .quad 0xbcb39ef7fa412a8a, 0x3f9b7e8ee0c1363a
        .quad 0xfb5d0fe1f1e9a435, 0x1e89b63a88302992
        .quad 0xee582e0271a81ae0, 0x25cec190d88321e3
        .quad 0x41c80fd6c356f38a, 0xae1ce6927fb7245c
        .quad 0xfa7272f4d179cffc, 0xe8deaca4866c2820
        .quad 0x033b7fedea065c6d, 0x012663caa1adf36d
        .quad 0x4c4e45824ce94d69, 0xa2d80ed8c89d46f4
        .quad 0xa3f0fdf7436fc3f9, 0x2737c0a50e4781fb
        .quad 0x6d76d0190a7a9149, 0x300b4a742cb8ae09
        .quad 0x3ea5b313a7c9ffd7, 0x2181ef3aa3b53721
        .quad 0x48c56e9b27acb4a1, 0xda3789b3137a9ec4
        .quad 0xa0069babeb6917e3, 0xaa0149e282cd631a
        .quad 0xec619ec241aee35b, 0x6949c3d5d9c19fe2
        .quad 0x58e244dbf4e9f4cc, 0x15127ba96a1c3944
        .quad 0x1d975706424f5700, 0xa43f4ad21f183174
        .quad 0x3e11dfb564d7e54d, 0x6aab0efddaefdbe8
        .quad 0xc62082b0548e9f63, 0xd0b9e4901338dcdb
        .quad 0x0922041df76be22f, 0x9a0159f03851b207
        .quad 0x64fe27ae2ae4083a, 0xdbdb0d0fa40bc614
        .quad 0x9cc617c4aa162d88, 0x73674db28d2adfed
        .quad 0x98501d9643d87e38, 0x5e8dc12dbb057659
        .quad 0xec1d121c176f8b4d, 0x4b1054eac2ba10e0
        .quad 0x4790927c1eff6902, 0xd29e82d1df11a642
        .quad 0x14ce093542328ef4, 0xb0088184d1846455
        .quad 0x4a04f0dc47021feb, 0x2a5843bea902312d
        .quad 0x73ce75030a149a49, 0x3eeff0dd34fd6020
        .quad 0xba7634bec327b3d7, 0x859519a1c4350000
        .quad 0xc09cb7235a8289db, 0x065b59a9e5513e16
        .quad 0xa611511f5cb36263, 0x605439f0cc4ec181
        .quad 0xc5c90c78b8741daf, 0x0ca612dff4bd03d5
        .quad 0x33ec60c0abf0ccf8, 0xf5047698879ffa1d
        .quad 0xe60064682196d82b, 0xfca7f5623d9cc006
        .quad 0x8d8241e7f5789df3, 0xb6294eb1323f516c
        .quad 0x054e1360be28fcec, 0x8b3a802be99ce646
        .quad 0x42ed1f0b3ca3d420, 0xf40d5f6736a1fc74
        .quad 0x0a308ae7754dc944, 0xcb809971b556068c
        .quad 0x7b541e8654cbb2b5, 0xc13843b4bfc3c01e
        .quad 0x2d1ee328f93386e3, 0x7deb872efb2953f9
        .quad 0xf0c5e58ec8268acb, 0x9a6cb3092a28c9b9
        .quad 0x4121e5faf8fccddc, 0xa1230561f4e3462b
        .quad 0x1432f6d2ef744c12, 0xe436f5f32e605d6e
        .quad 0x4a75d009f9c4d63c, 0x258ab775771d0f4f
        .quad 0x50e22ba6e1e628a4, 0x0fd8bc8297f2175d
        .quad 0x32dd5a5394ca4f77, 0x3affbca6fcf4c4ed
        .quad 0x9c6ad4abb41a976f, 0xf18b9fec68bd5490
        .quad 0x5727520dde627013, 0xbf3c0355cb843d40
        .quad 0xa31844264bb305f4, 0xe4b51f0f1a5e05a9
        .quad 0x35b727f98628c869, 0x54dd7c9ddb318694
        .quad 0x8b1e35541f1af4b1, 0x0d54f222d80fb25c
        .quad 0xe33eb2f59a0ebed9, 0x440b5d5ad2fb4e7f
        .quad 0x5dd492cb723e90c4, 0xaaadd930d553faac
        .quad 0xf1ddda607ad48a46, 0x75ce50c33f9b171a
        .quad 0x8db1044859d601ed, 0xe08ff633c3435f71
        .quad 0x2cd32a6b5ba61e83, 0xf44f1cc22984ba53
        .quad 0xea9d69305c238f9f, 0xa304f47f9c695931
        .quad 0x302fd293748c259b, 0x78322079440f21b8
        .quad 0x9433c55d273e5240, 0x514544f080ed61e9
        .quad 0xd52ac159ca3e2752, 0x115111be42245637
        .quad 0xad2bfbb8fa869ea3, 0x499f4ef536e56fb5
        .quad 0xdaf494924bbbca3f, 0x787782168e137a77
        .quad 0x4e6ccc51cb31662a, 0x3e229145dfe9b938
        .quad 0x60a4e9a22c7f8313, 0x5d240ad3e44270cd
        .quad 0x4fb2313178657d2f, 0xcdf2ab7c79827e77
        .quad 0x66e0c5cf754407c4, 0x8518bf5e542179f4
        .quad 0x567fc0fa0b95ebbc, 0x783bcb42e65e17ee
        .quad 0xd0e67c4c3389da10, 0x2a3dad2552940935
        .quad 0x99e70d1a6d80f9b7, 0xfa21e0f2a6186dd2
        .quad 0x7537e8e2c3b140d1, 0x97d31fa5beefab82
        .quad 0xbe18fb7355d05b7a, 0x63e89c7d717400c1
        .quad 0x8e2964f48d46c519, 0x76cda0657962ff6c
        .quad 0xf39c15149838ebbf, 0x6add9325c6e50291
        .quad 0xa47abef79a34a913, 0xf58fce260a3f85dc
        .quad 0x019178cbff2d6b50, 0x57a8ded6f005fc38
        .quad 0xd43443faa8a973dc, 0xd2625e67484c8e6a
        .quad 0x2df2d3942e0104f4, 0x70401f480b5f8ff7
        .quad 0xd84d8f99755486e6, 0x7877983272680ea8
        .quad 0xd519d4c9c2f7eec7, 0x82f9fc9f94b12d50
        .quad 0xbfbda56eda22f497, 0xab8bf64b56592757
        .quad 0xdaaa77f34c161068, 0xb731acfe876792ff
        .quad 0xf2bd5a793494fcd0, 0x53d85feffbb0eca2
        .quad 0xdc8c44f36f4ee3b6, 0xda4aca7654a60981
        .quad 0x5a9eb233f9f978c8, 0xc89411bad46743fd
        .quad 0x37567aca8c4cf436, 0x9306a9d59cd6a609
        .quad 0xe4c6f0994e326ba7, 0x325a7e2e773329f8
        .quad 0x6d38cc0408b06384, 0xbcd4d0c24698af0f
        .quad 0x87399759feb61505, 0x23bbbd62d6de2eff
        .quad 0x737e6d6dd275a7c4, 0x67fb815032644c97
        .quad 0x3233e9a2ad195a7b, 0x206a4f9b7f75586d
        .quad 0xa451cf075ca09bfc, 0x7bda288105275e9c
        .quad 0x75873cd3ecfbfad7, 0x04caccc1e6cfc3e6
        .quad 0x31a14bf167646681, 0xa573ea36dc7d4833
        .quad 0x988b2090041c5c32, 0xfd627aece640d256
        .quad 0xc697d6d216334e9d, 0x48df5fc6ddf6733d
        .quad 0x60a98b6e1a217530, 0xd0901bc89ac47141
        .quad 0xddc780577599da9e, 0xbcfe25a12b4ce673
        .quad 0x49ba0f808d1ed7ad, 0x16bdef44d1cbd721
        .quad 0xaf52e22696b6b729, 0xd35544bb2509d4f8
        .quad 0x4c5c6a3feee61369, 0x8d65e56f3faf3d0a
        .quad 0x5a0c7e76b52d91ca, 0x591ac99702a7330c
        .quad 0xb14a9696b43f0a37, 0xf169e1d80e24dbed
        .quad 0xdfd4c2f2d2c0253a, 0xa0190a19a1bb97a5
        .quad 0x84baeb132a940c72, 0x1e005ee3e93bb1e8
        .quad 0x2203fb639d4bfb72, 0x1d20274e7203ccd3
        .quad 0x922e638deba52ae0, 0x46ee46c6d50e9280
        .quad 0xb1802af79fdbab15, 0xafffba4a1ae61e50
        .quad 0x8c658d48f5f17f0e, 0x935d8a514bb40007
        .quad 0x3e0fb04a19382744, 0x5faa8b5d7d457ebc
        .quad 0x8565ca5fad14c1d8, 0xf5fc89607a155270
        .quad 0x7526658df99dda5d, 0x445d2ecd79ee6d4f
        .quad 0x4eb98655bc0b5638, 0xb5f1c2603d7f9000
        .quad 0x004df1d646f4b026, 0x3372bd86d3c5a960
        .quad 0x03e39e022c67351c, 0x989f42e566bf887e
        .quad 0x6fcfe6968d50a021, 0x79082e2a6680889c
        .quad 0xc987503e612b0d5d, 0x23deeb8f32b39bac
        .quad 0x118354835a76e51b, 0x5f6de2e4a64c5225

// Row for block 0: 64 entries, offset 36864
        .quad 0x9c241c56aa2c7889, 0xc1dc83be24630253
        .quad 0x64e2f4a80a3c2ed8, 0x5af48f4113c73526
        .quad 0x19b6311782473f76, 0x5f4236498fa00d0f
        .quad 0xa70c1dfc79d4d3d3, 0x217178ac7a1a2a68
        .quad 0xa7d22fc162623121, 0xbd585d93d3877b33
        .quad 0x7d14916d65fed106, 0xa2e630f20807e567
        .quad 0x303d3b3e1e701e5b, 0xe686131ac0a66e74
        .quad 0x1f5381646bb3b2d7, 0xdde56c655be1ab60
        .quad 0x0ee8b1047aff173c, 0x6d4d3eef4371b60c
        .quad 0x7cdf719491ae20a4, 0x309aa8abc6d1828f
        .quad 0x5418d274d9dc5aeb, 0xeee0d280b50c05c5
        .quad 0x8322d6d74600328a, 0x37877e3adc3bb8dc
        .quad 0xe24103055aab8bbd, 0x3136983ab55fddf8
        .quad 0xcfee958c64e8a1e9, 0xd2b4faef876c097f
        .quad 0x3a5d70bcff033cb7, 0x0651ff1bc897fd95
        .quad 0x9b60a4b167f6607b, 0x8e1af8b8213d0a88
        .quad 0x2956a32c08c64936, 0x40a61be7fde03bdf
        .quad 0x8569d78d3bdda3c8, 0xde8587ae0476ef20
        .quad 0x612be85aa9d4466c, 0x4cba6f8c07313316
        .quad 0x8b696d27ce3099d2, 0x285850d79582ceea
        .quad 0x085f2fd6e140bf18, 0xae9da2d5d58ff6c0
        .quad 0xfbe277da6a0fb414, 0xd2b9eaed6b465326
        .quad 0xf255c56904460dc8, 0xca8199deba4dbff7
        .quad 0x70fb5d91c99338a7, 0x923d9272a590392e
        .quad 0x1af7a66339647464, 0x21edd77f6ca23b3b
        .quad 0x7d89a70ea294ad4b, 0xd8ebabe87834e720
        .quad 0x7455454a3a71c5bf, 0x96c5c3b180a4f691
        .quad 0x8fe2059faafc55cf, 0x543af784a743cbc7
        .quad 0x7a371345b3b19b97, 0xbbbe50c0a90d5f7b
        .quad 0xe204e961fcf6d860, 0x19e04077085d05c8
        .quad 0x42eb3464fb0e0a5b, 0x250191c096f3af96
        .quad 0x63fd01b4a4690d8f, 0xfb5beb5dcce3af3b
        .quad 0x975af9292f35acc5, 0x536c7df125210fc9
        .quad 0xb4579b0ef33ca872, 0x10b9f13bfc11738c
        .quad 0xa7720ddc120aba10, 0x956e2193c0fc5cac
        .quad 0x6caa1dfdaf8e3296, 0x6c41f3ce90363cc9
        .quad 0xb666395499a795d7, 0x69f206402b505c6e
        .quad 0xa2fd7ae9429aea82, 0x5bfe4fac9d335913
        .quad 0x4d0a5cd0bc71146d, 0xe6136afd2f6e395b
        .quad 0xcd17178a10d41651, 0x7e2042202a47ca0e
        .quad 0x85627c84a4c6e433, 0x001f51d5c142c0bd
        .quad 0xbefd229c0918fb96, 0x39cfdbc73fe63b29
        .quad 0xc713f3e455562ee6, 0x6753875de82d1877
        .quad 0x87d3c2f0c6a38483, 0xcb13fda8ba44aa7e
        .quad 0x7905eba4a91b5d11, 0x8a53d017c7214f79
        .quad 0xaf69344ee2baaeb0, 0xa13dc43e8a7dec49
        .quad 0x66e65979932f99e3, 0x00ff69fc597b68b3
        .quad 0xae48f8be6389fb8d, 0xdafbce3b91a88d55
        .quad 0x51a1e59820218612, 0xd190b0c36bc8d9f2
        .quad 0xe16ffd318961f93e, 0xea3be43ffa3f682c
        .quad 0x8d99cbc33096353e, 0xad007ae106f3e12e
        .quad 0x5fee5f6456181e0b, 0x871d0ce5f06f3f68
        .quad 0xef6d8c3a366cd07f, 0x5be61debd40ceab2
        .quad 0xf3c44f6c70fcfcda, 0x2e65f859844aef93
        .quad 0xa0ac4ec0c86a26a6, 0xf7f127f1bb3da003
        .quad 0xa1447c2a6961ac9d, 0x795269013c252540
        .quad 0xb594eff9c1004081, 0x054cc13d7c11bf1d
        .quad 0x9b0fc170b7ae0352, 0xbdf0baee0882d624
        .quad 0x690edbb48479d577, 0xcafcdbc774d75043
        .quad 0x2b9f434f19567a4c, 0x90577510e325b226
        .quad 0xe1c25800e35c30a1, 0xf738e11f3dcb284e
        .quad 0x808282c2b7b2219f, 0x71660f6f6029c9a5
        .quad 0xdc403fb3c17f14b0, 0x2c18a84a1bd5971c
        .quad 0x8d6d668029909272, 0xc66cefdd96bbdbbc
        .quad 0x5f9a2f16ca81295d, 0x36fd92b7a7787dc6
        .quad 0xc6eb61118cd57987, 0x48773ea37375aea1
        .quad 0x1ccdd02fde8f7173, 0x7b359959a9beb2cc
        .quad 0xfdfc0bcff94dffad, 0x94c184c85ded3411
        .quad 0xbf4d73e7c470b2c7, 0x21fa7226aaeed359
        .quad 0x8d1e7319d82dc782, 0x523bcd0511f49750
        .quad 0x98813c87d95262fc, 0xa94ba773b43117a1
        .quad 0xd6f1a25e99820b5f, 0x39c497d262fbf5e8
        .quad 0x6654cdf069227ad6, 0xd83e861d2481edf1
        .quad 0xc5207a6db40da4c0, 0xe0474747d8eac2f6
        .quad 0x210b262def525a27, 0x0ea98a54b8ec7a03
        .quad 0xb967e43b03a2e49e, 0x8650d7ce83e9bcf6
        .quad 0x36144434b2c6df42, 0xa72fbd06938dd119
        .quad 0x1d4182ee7fdcaf7a, 0x39b4884b7516d3cc
        .quad 0xb76d768d8519132b, 0xed44ac1e57d0f895
        .quad 0x923ad22ba92596c5, 0x6bda06515e591138
        .quad 0xdc94ff8c28b6db99, 0x75700f7d9f33b776
        .quad 0x100db9f0056b6ff9, 0xcf96c4daa2053166
        .quad 0x4a2de09674e54aec, 0xe535a17c53477b2e
        .quad 0x285a27aa11e55430, 0xe3ff6c910f23250f
        .quad 0x9486986805bcf61f, 0xcf46e2a0103ad8df
        .quad 0x0ddfd8766000fa26, 0xf7f2ad71fe6c19c3
        .quad 0xeb82f838f3760fa9, 0xfe59823c4b8c7a79
        .quad 0x27ed1c4cc06326b0, 0x636a3de1c294e49f
        .quad 0xbf87d491faf83ca7, 0xfa6944be3e9383fc
        .quad 0xa65ea512ce2b07a1, 0x97aaa2beb2c0afd6
        .quad 0x373814d6fad76489, 0xafcf1de84d6afa29
        .quad 0x78647c4095568a6a, 0x9c029bb9e0b0a03e
        .quad 0xd9bdd13949e60493, 0xb02431f27ea9f078
        .quad 0x91d57cce706e6d0a, 0x35f758ccf5521593
        .quad 0x85e392f8e0a54953, 0x1ae92e5bb080e193
        .quad 0xad08148e4f6879ea, 0x73107058d95eeb8a
        .quad 0xee28ed6bba6b2dd7, 0x8613812e428f5895
        .quad 0xacd53e6e8498cdf5, 0x27f81ad2860a38b5
        .quad 0x8709929e1bf9153f, 0x60441de12fae5317
        .quad 0xb17eefb4f7e4c9db, 0x6b3edab3ad61699b
        .quad 0xaaf11e68a5cae375, 0x54aa3560ce2a7d51
        .quad 0x99b62cc196365aff, 0x17358c5874f1117a
        .quad 0x3f6d7a374535a32f, 0x46b41eb14e0d4efc
        .quad 0xe81ef15250e09a7d, 0x0da09fbef684536f
        .quad 0x92446e688c2bd6e4, 0xc9a65cdaafc60bc5
        .quad 0xa7838412ee2afa28, 0x401b3276d87a489c
        .quad 0x1771b7efd78cbafe, 0x72ea028f421bbf2c
        .quad 0xd0f40061716b98b6, 0x826c28f8c86da856
        .quad 0x2b11f388e2edb96a, 0xdba5f47ab78e6027
        .quad 0x7f580861d952f527, 0x9cfcf021d028761a
        .quad 0x224973b8d3f9553f, 0xf6fc5bb588351fd1
        .quad 0x49003fc0f909015c, 0x1bb69658227aa748
        .quad 0x437d9f178de348d2, 0x5d4dac1f2c7a111b
        .quad 0x37c7c1b79eb42e40, 0xdc6054bb616c6c51
        .quad 0x1f0e20b3a4db8fda, 0x5cdd70347d03e514
        .quad 0x163a33bcbbdcdc85, 0x52569ffb49dec48f
        .quad 0x6b3c13f2d05a8523, 0xc428d634a610a4a3
        .quad 0x03d4bae5e11e6ddc, 0x2d30f9f19236d840
        .quad 0x59cb3e5b56853e87, 0xde67a19c0bc73a5c
        .quad 0x5e4670239aec8dbb, 0xb4e9768a463274f4
        .quad 0x3a31685e23468d20, 0x3d196fcf9740a8a6
        .quad 0xf9bb00f1ab961a1e, 0x331ca4dfa28d0be5
        .quad 0x83c81060db71abb2, 0x558beb58e24c083e
        .quad 0xef244b5cc665649f, 0x33f3356470582f19
        .quad 0x4fae86ca5214db1b, 0x0834255caa388be2
        .quad 0xc47dee2a87df46f9, 0x70ba7e5e6da1e889
        .quad 0x328f07ed1b8a26b1, 0x68c48dd73602d547
        .quad 0xf90836047a8f9e62, 0xdf6505f5b0dcf7fe
        .quad 0xc53660f55f789b4d, 0x33e84f479643e911
        .quad 0x3e8a81b6a94f4a6a, 0x8d3d4314603a86a3
        .quad 0xf9e0441d0192a750, 0xdb8bd39db4d285d5
        .quad 0x865e49a862c680e5, 0x7066a429ef44cce2
        .quad 0x2dcc84e1d41fe06d, 0xb7544b9f6f9be4ef
        .quad 0x284773f61d9f694a, 0x3ab89c5e60bf1945
        .quad 0x6417da7e19f53a1c, 0x724cf0bbef2f1be8
        .quad 0xabb4154069dde93d, 0xf2dea244677b285e
        .quad 0xeffb518055129e7f, 0xa818ee5ae190f840
        .quad 0x3257f4188038c143, 0x768b0422d67901cc
        .quad 0x7b7f24af6f47fbce, 0xccca8b79fa12571c
        .quad 0x7149f24c1b14eb58, 0xd64362b25173fc96
        .quad 0xec5f72092b96e0e9, 0xb806d985e2534691
        .quad 0xafd052d9897cebea, 0x5f8e420445a86da7
        .quad 0x464c4992b9418aba, 0x53bd6e38a65a86f1
        .quad 0x3092c024d69132dd, 0x6ed8111ddbb2684d
        .quad 0xe17342189976ae62, 0xd494b2bfd09fb5a5
        .quad 0xe2d7d98db0531b6c, 0xfb0d68bdc83e36fc
        .quad 0x36b77f53002a51fa, 0x277c4165eccd457a
        .quad 0xba964ef7d2937814, 0x5b9bd5594d918a71
        .quad 0x7d15e12372610b62, 0xbc9417448da27334
        .quad 0x2d7e5799a6e78f68, 0x59e4c62ba99a4f50
        .quad 0x9c72cd42ce65c9c4, 0x5bffe242464ca7c9
        .quad 0x15f159f4b724de12, 0x1c8df4322ef9a1b2
        .quad 0xc4c24b3c5992fd16, 0x52f607b45facf728
        .quad 0xe3764c32272396c3, 0xb8970c3070a6855d
        .quad 0xaf9ff16ffd2dff49, 0x5c6d37d0262943bf
        .quad 0x9637fc65582a27c1, 0xeef8c453a4866714
        .quad 0x48b6e8b18d1a0ad4, 0x488b469ce22af18b
        .quad 0xc5a07368c73a1804, 0x5d5d943c03f95030
        .quad 0x6938fe95b06d8487, 0x7327330ad15074e3
        .quad 0x350b62190af5bb6a, 0x6323bb691098af4a
        .quad 0x0a34d8d0e65c5d68, 0xdfaf658dfd069fe2
        .quad 0x01d7bd726b632c64, 0x20eb62108cded409
        .quad 0x47f88b10d6da286b, 0x2f392affe72202b9
        .quad 0xad02efb497f18b1f, 0xd63a3b5b30812e8b
        .quad 0xa36212cb2f07d24c, 0xe534f0cf3dbb5f86
        .quad 0x906b2e02b7c4a513, 0x2657aa618198f0a7
        .quad 0x93440e9d3294c159, 0x2a42370851ed4917
        .quad 0x8286eafd1cc7ff7a, 0x8d0e04cd15244dca
        .quad 0x91a9beb67a9b3840, 0x9836016a8ef311fd
        .quad 0x7ffc06bba06d052a, 0x18c70961c81434d4
        .quad 0xe0aec0456f83b91a, 0x89f2ba3283124630
        .quad 0xc9bfa73d8940457f, 0x201c6f3b53d8edc2
        .quad 0xb3bad75080df56fa, 0x7861fe69aac954bc
        .quad 0x699e3253260f7232, 0xadda4cd4e5616dce
        .quad 0x759fd91f51f72f00, 0x6c1c2533e2adb0b5
        .quad 0xa14252e4f75e3a81, 0xe98878e88d9f271e
        .quad 0xfd404cba0dba4a64, 0x7dd92ae8ce0781fa
        .quad 0xfb07b9e08b49b953, 0x4a559520e4017d51
        .quad 0x9399c9f0a3911ec3, 0x0004e7359bb91bdb
        .quad 0xeef2fde1977d453e, 0x9bcf8987a13fbb5c
        .quad 0xaff4c185e6910763, 0x24cf8b207822c3ba
        .quad 0x159ab9c7fb7e8b8a, 0xe92826146a1fb96b
        .quad 0x73b02ed9f347a444, 0x8466ed077f024b71
        .quad 0xdf6c3fc1a42ebc51, 0x0005c34f978c32e6
        .quad 0x9e637cfa11318170, 0x1ceb1d5f979216b6
        .quad 0xed703b83d031166f, 0xf6c46060cea88efb
        .quad 0x53eb1c2f33b1b658, 0x4ee785b7d2b48c7b
        .quad 0x062daeb1422034fb, 0xa13861f4d0784b26
        .quad 0xbb510b539f19ad2e, 0xe3161aa98cb1f2ea
        .quad 0xd93606a1b6f1fc3c, 0x1b2022ae7ab4cab7
        .quad 0x407df535e35d719f, 0x5c71656aece60207
        .quad 0xe5d8285d5de8adfc, 0x6c0adc20ebcea41e
        .quad 0x2b5d913a32d07430, 0x8be12f9b7828a957
        .quad 0xde1be3281b218bd2, 0x4fd8f26d1fd2182e
        .quad 0x757d2b8d0c8a3320, 0x777edfb05484a891
        .quad 0xd89b1577f0010eac, 0x94a2d9bb9cc3b016
        .quad 0xe10623be645390c7, 0xbd06fa931a27a9d7
        .quad 0xbb64cdc8d233c9ab, 0xb922f8942a896412
        .quad 0x8d4db3bb9bd6f59f, 0x01b4780856b81c4e
        .quad 0xb0e3afc4d35f7ea0, 0x94d7a86365a111d9
        .quad 0x905ed77bf4284c7b, 0x12c21d4d1caeb6d3
        .quad 0x01c51774d799b3bb, 0xa278d66397a70077
        .quad 0x8870183397e2f8d0, 0x48c7843f176d16e0
        .quad 0xa403b53d66ecf2c6, 0x2fd3fe8910a20d2c
        .quad 0xcd48e173c68f8b52, 0x54ede688d28fdd1a
        .quad 0x4e95ba7b4aed5af2, 0x40d8d37485ddf7ce
        .quad 0xfd670a128ad4db41, 0x4ca61fe3d7365375
        .quad 0x2e58c6751203bf8b, 0x31cfbda1ca19ad16
        .quad 0x04963281eb590444, 0x9c6ba0b606ed573f
        .quad 0x01bc4f07ca3b22c6, 0x4b3338e1da3ef0df
        .quad 0x858cbbf4b4c8c0c8, 0x5b04520568035967
        .quad 0xebfa76122d566a40, 0x0395e75ae94dfaae
        .quad 0x44221cf0fb5ae3f4, 0x4a952a16dd855471
        .quad 0x6ce33c2f01798642, 0x50cf3e471bb2a5ff
        .quad 0xf026bf2bf744dde0, 0x551f51fab88489d8
        .quad 0x4eec190b888826c5, 0xff8a15b7ffb61a90
        .quad 0x98de696f25c5a1eb, 0xeebf28b4817322e5
        .quad 0xcf720ce20ebe4328, 0x8c480c82826f304e
        .quad 0xd549d01f78e12e64, 0xc799238fb8e29d47
        .quad 0xf571ad3ac9aff865, 0x0c2de378640a48a8
        .quad 0x70a28e9de3b6e28e, 0x42e4a574933cc44e
        .quad 0x35a64da6108d15f7, 0x1c83f3c7b6f837d3
        .quad 0xda4b8e63d7a24d71, 0xc1838d2df9218c62
        .quad 0x422851b5a8559427, 0x6ca432739fa1157d
        .quad 0x7248700efc2f49ba, 0x53e4ebe9b3cc3076
        .quad 0xa09cb508c9aa70ee, 0xd2c3a936ab23d398
        .quad 0x5185787bc524667e, 0x5e2ee8d2577aba5c
        .quad 0xadcddbfc01636e2d, 0x4d1441e92ac5c076
        .quad 0x922565b3c14a8ec3, 0xa0a005b0b91874e4
        .quad 0x5b3795d1dd851bb8, 0xa19a696ded4ce7ad
        .quad 0xcac423b97a81088a, 0xd3c142d9eedede9d
        .quad 0x61012d7061eceac0, 0x8b57a83187c1824b
        .quad 0xe64d191734c98166, 0x79d404daf7a088ec
        .quad 0x5ca7683d92513c48, 0xfa41c5cd23b92f62
        .quad 0x57f535fd31e9a560, 0x8a2b91ee6b717c79
        .quad 0x2929f1046c697b08, 0x00d049b9b9d18d48
        .quad 0x15a0794283a42997, 0x35600c31d2e0cdff
        .quad 0x8b75bd00a6e456d8, 0xe751c018de935205
        .quad 0x0df3d1ab13f31ed4, 0xdc5975a27d89ea43
        .quad 0x8993797ea039a007, 0x756d80b3dfe52df1
        .quad 0x9d5805544dc6bffd, 0x50b81aeb57d5f1f8
        .quad 0xd862c2845a21ccad, 0xf5b2dba4f4a406ff
        .quad 0xcd990c0dc5b1dc8a, 0x58976d8b35dfc016
        .quad 0x991fe98e8d418bc9, 0x3c0b861a742c314f
        .quad 0x126253370a0eb4dd, 0xb492eabe888d130d
        .quad 0x1f2cdc46c4a90d4b, 0x372c2f41b2ef3184
        .quad 0x8a3e759336e3c57f, 0x47a02f5a7967fa10
        .quad 0xaa6aaa8a1e7e995e, 0xc6f19112188c91a7
        .quad 0x6eb62349c2b5c4db, 0x67672c89a25cc889
        .quad 0x6e78752945e01da8, 0xf1d8114b5bdc21a0
        .quad 0x574fcaee38d4aecb, 0x510374228b489068
        .quad 0xf45aab828e651171, 0x84fab462473a93db
        .quad 0x5a326d033b102330, 0xb576be28ed8bfb08
        .quad 0x7df960175877084b, 0x8b5edd5662b0d190
        .quad 0x6abbe838336495ad, 0xaaa93181a88ad524
        .quad 0x74f024a05e95ad70, 0x78ee42b34d08e54d

// -G = (G_x, p_sm2 - G_y) in Montgomery form, offset 40960
        .quad 0x61328990f418029e, 0x3e7981eddca6c050
        .quad 0xd6a1ed99ac24c3c3, 0x91167a5ee1c13b05
        .quad 0x3ecab1a6c3d2f222, 0x3e0a1a8672cd6a06
        .quad 0x72b304f991d5b707, 0x9c329a2a7e28ca42
