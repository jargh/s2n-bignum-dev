// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Jacobian form scalar multiplication for P-521
// Input scalar[9], point[27]; output res[27]
//
// extern void p521_jscalarmul
//   (uint64_t res[static 27],
//    const uint64_t scalar[static 9],
//    const uint64_t point[static 27]);
//
// This function is a variant of its affine point version p521_scalarmul.
// Here, input and output points are assumed to be in Jacobian form with
// a triple (x,y,z) representing the affine point (x/z^2,y/z^3) when
// z is nonzero or the point at infinity (group identity) if z = 0.
//
// Given scalar = n and point = P, assumed to be on the NIST elliptic
// curve P-521, returns a representation of n * P. If the result is the
// point at infinity (either because the input point was or because the
// scalar was a multiple of p_521) then the output is guaranteed to
// represent the point at infinity, i.e. to have its z coordinate zero.
//
// The field arithmetic is internal radix 2^58 (nine limbs per field
// element, not necessarily reduced or carried), with the method:
//
//  - The scalar is reduced to k = n MOD n_521, K is the odd one of k and
//    n_521 - k, and the result is negated at the end when K = n_521 - k.
//    Then K = sum_i d_i * 64^i (i = 0..86) with odd digits d_i = 2 v_i - 63
//    in [-63,63], v_i the 6-bit digits of u = (K - 1) / 2 + 2^521; the top
//    digit d_86 is positive.
//
//  - The table holds the 32 points P, 3P, ..., 63P as (X,Y) at one common
//    scale F: X = x * F^2 and Y = y * F^3 for the affine (x,y) of the
//    point, affine points of the curve y^2 = x^3 - 3 F^4 x + b F^6. It is
//    computed by doublings and additions over common denominators (221
//    multiplications and squarings), with F the product of the
//    denominators and z, so no field inversion is needed (and z = 0
//    gives F = 0 and the result z = 0).
//
//  - The accumulator is in slope coordinates (nu,m,Un,k,Y,Z) of a Jacobian
//    point (X,Y,Z) of that curve: nu = -(3 X^2 - 3 F^4 Z^4) / 2, m = nu^2,
//    k = Y^2 and Un = 6 X k - 2 m. A doubling (the state of Q to the state
//    of -2Q) costs 3M + 4S, and the merged doubling and addition of a
//    table entry, R = -2Q then R + T, 12M + 7S. Each window is five
//    doublings and the merged doubling and addition, so after window i
//    the accumulator holds sum_{j>=i} d_j * 64^(j-i) * P.
//
//  - The table, the start and the end use integer field kernels: the
//    linear combinations of the formulas are folded into the column sums
//    of the products (9 x 9 limb products with 128-bit columns by MULX, a
//    3-way Toeplitz split for multiplications, 54 products, and 45
//    products for squarings), with exact bounds for every limb, and the
//    carry out of the top limb is added to the two lowest limbs without a
//    further carry.
//
//  - The windows keep the accumulator, the entry and the intermediate
//    values in a vector form: limb i + 3 l of an element in lane l of the
//    256-bit vector i (i, l = 0, 1, 2; lane 3 is unused), so that with
//    t = 2^58 the element is A_0 + A_1 t + A_2 t^2 for vectors A_i of
//    polynomials in u = 2^174, and since u^3 = 2^522 = 2 (mod p_521) a
//    multiplication by u is a lane rotation with the top lane doubled. A
//    product is 6 Karatsuba products of sums of the vectors in
//    Z[u]/(u^3 - 2) (9 MULX products with 128-bit column sums in
//    registers each, 6 for a square: 54 MULX per multiplication, 36 per
//    squaring) and their recombination. The recombination, the linear
//    terms of the formulas, a multiple of 2 p_521 that keeps every lane
//    nonnegative and one carry pass are AVX2 additions, subtractions,
//    shifts and permutations, scheduled into the MULX instruction streams
//    of the neighbouring products. This grouping of the limbs mod 3 and
//    the Karatsuba products follow M. Hamburg's P-521 design in libdecaf.
//
//  - The 87 table lookups are done in batches of 8: the table is stored as
//    dword planes (dword q of 8 entries in 32 consecutive bytes), so one
//    AVX2 pass of permutations (vpermd) and masks selects, for each of
//    the 36 dword positions, the dwords of the 8 entries needed, and an
//    8 x 8 dword transposition gives the entries. All lookups read the
//    whole table, and the code has no data-dependent branches or memory
//    addresses.
//
// No addition is exceptional: before the last one the two multiples of P
// added are an even multiple and an odd digit, too small to be congruent
// mod n_521, and the last one never adds equal points; it adds opposite
// points exactly when K = n_521 (k = 0), giving z = 0 as it should.
//
// This version uses the BMI2 instruction set extensions (MULX, BZHI) and
// AVX2 (the table lookups and the vector parts of the field arithmetic).
// It uses no vector multiplications: the vector instructions are moves,
// additions, subtractions, logical operations, shifts (by immediates and
// by fixed per-lane counts), permutations, blends and unpacks, and the
// only multiplications are the integer ones (MULX, MUL, IMUL) of the
// integer versions, so the usual assumption that the timing of those does
// not depend on the data covers the whole function. The code has no
// data-dependent branches or memory addresses.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar, RDX = point
// Microsoft x64 ABI:   RCX = res, RDX = scalar, R8 = point
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p521_jscalarmul)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p521_jscalarmul)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p521_jscalarmul)
        .text
        .balign 64

// The stack frame (offsets from rbp = rsp after the allocation)

// ST        0
// EN      432
// POOL    576
// KSCR   1584
// FF     2416
// CC     2488
// SEL    2560
// TAB    3712
// IDX    8320
// SGN    8416
// FLIP   8512
// CNT    8520
// RESP   8528
// PTP    8536
// CT     1904
// hb    = (rbp + 8576 + 63) AND -64, the 64-byte aligned H-area (6784 bytes)
// frame 15424 bytes

S2N_BN_SYMBOL(p521_jscalarmul):
        CFI_START
        _CET_ENDBR

// The Windows version literally calls the standard ABI version, saving the
// callee-saved registers xmm6-xmm15. This simplifies the proofs since
// subroutine offsets are fixed.

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        CFI_DEC_RSP(168)
        CFI_STACKSAVEU(xmm6,0)
        CFI_STACKSAVEU(xmm7,16)
        CFI_STACKSAVEU(xmm8,32)
        CFI_STACKSAVEU(xmm9,48)
        CFI_STACKSAVEU(xmm10,64)
        CFI_STACKSAVEU(xmm11,80)
        CFI_STACKSAVEU(xmm12,96)
        CFI_STACKSAVEU(xmm13,112)
        CFI_STACKSAVEU(xmm14,128)
        CFI_STACKSAVEU(xmm15,144)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
        CFI_CALL(Lp521_jscalarmul_standard)
        CFI_STACKLOADU(xmm6,0)
        CFI_STACKLOADU(xmm7,16)
        CFI_STACKLOADU(xmm8,32)
        CFI_STACKLOADU(xmm9,48)
        CFI_STACKLOADU(xmm10,64)
        CFI_STACKLOADU(xmm11,80)
        CFI_STACKLOADU(xmm12,96)
        CFI_STACKLOADU(xmm13,112)
        CFI_STACKLOADU(xmm14,128)
        CFI_STACKLOADU(xmm15,144)
        CFI_INC_RSP(168)
        CFI_POP(rsi)
        CFI_POP(rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p521_jscalarmul)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_standard)

// The standard ABI code at 4 mod 64 as in the standard version (after its
// endbr64), so that the 64-byte alignment of its local routines, and hence
// all its code, are the same.

        .balign 64
        .byte   0x0f, 0x1f, 0x40, 0x00
Lp521_jscalarmul_standard:
        CFI_START
#endif

// Real start of the standard ABI code.

        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(15424)
        mov     rbp, rsp
        mov     r14, 58
        lea     r15, [rbp+2032]

// The constants of the field routines (addressed as [r15 - 128 + 8 i])

        mov     rax, 0x13fffffffffffffb
        mov     [rbp+1904], rax
        mov     rax, 0x11fffffffffffffb
        mov     [rbp+1912], rax
        mov     rax, 0x2400000000000004
        mov     [rbp+1920], rax
        mov     rax, 0x27fffffffffffff7
        mov     [rbp+1928], rax
        mov     rax, 0x25fffffffffffff6
        mov     [rbp+1936], rax
        mov     rax, 0x3fffffffffffffb
        mov     [rbp+1944], rax
        mov     rax, 0x3ffffffffffffff
        mov     [rbp+1952], rax
        mov     rax, 0x1ffffffffffffff
        mov     [rbp+1960], rax
        mov     rax, 0x1000000000000009
        mov     [rbp+1968], rax
        mov     rax, 0x13fffffffffffffc
        mov     [rbp+1976], rax
        mov     rax, 0x17fffffffffffff6
        mov     [rbp+1984], rax
        mov     rax, 0x17fffffffffffffa
        mov     [rbp+1992], rax
        mov     rax, 0x13fffffffffffffa
        mov     [rbp+2000], rax
        mov     rax, 0x27ffffffffffffff
        mov     [rbp+2008], rax
        mov     rax, 0x2bfffffffffffff6
        mov     [rbp+2016], rax
        mov     rax, 0x27fffffffffffff5
        mov     [rbp+2024], rax
        mov     rax, 0x23fffffffffffff7
        mov     [rbp+2032], rax
        mov     rax, 0x11fffffffffffff7
        mov     [rbp+2040], rax
        mov     rax, 0x7fffffffffffffe
        mov     [rbp+2048], rax
        mov     rax, 0x5fffffffffffffe
        mov     [rbp+2056], rax
        mov     rax, 0x1000000000000001
        mov     [rbp+2064], rax
        mov     rax, 0xffffffffffffffc
        mov     [rbp+2072], rax
        mov     rax, 0xdfffffffffffffc
        mov     [rbp+2080], rax
        mov     rax, 0x3fffffffffffffe
        mov     [rbp+2088], rax
        mov     rax, 0x800000000000003
        mov     [rbp+2096], rax
        mov     rax, 0xbfffffffffffffc
        mov     [rbp+2104], rax
        mov     rax, 0xbfffffffffffffd
        mov     [rbp+2112], rax
        mov     rax, 0x7fffffffffffffd
        mov     [rbp+2120], rax
        mov     rax, 0x13ffffffffffffff
        mov     [rbp+2128], rax
        mov     rax, 0xffffffffffffffb
        mov     [rbp+2136], rax
        mov     rax, 0x2ffffffffffffffe
        mov     [rbp+2144], rax
        mov     rax, 0x2ffffffffffffff4
        mov     [rbp+2152], rax
        mov     rax, 0x23fffffffffffff4
        mov     [rbp+2160], rax
        mov     rax, 0x1bfffffffffffff7
        mov     [rbp+2168], rax
        mov     rax, 0x1bfffffffffffff9
        mov     [rbp+2176], rax
        mov     rax, 0xffffffffffffff9
        mov     [rbp+2184], rax
        mov     rax, 0x7fffffffffffffc
        mov     [rbp+2192], rax
        mov     rax, 0x1ffffffffffffffe
        mov     [rbp+2200], rax
        mov     rax, 0x1ffffffffffffff8
        mov     [rbp+2208], rax
        mov     rax, 0x17fffffffffffff8
        mov     [rbp+2216], rax
        mov     rax, 0xbfffffffffffffb
        mov     [rbp+2224], rax
        mov     rax, 0xffffffffffffff8
        mov     [rbp+2232], rax
        mov     rax, 0x33fffffffffffff3
        mov     [rbp+2240], rax
        mov     rax, 0x19fffffffffffff3
        mov     [rbp+2248], rax
        mov     rax, 0x800000000000000
        mov     [rbp+2256], rax
        mov     rax, 0x400000000000001
        mov     [rbp+2264], rax
        mov     rax, 0xbffffffffffffff
        mov     [rbp+2272], rax
        mov     rax, 0xc7ffffffffffffce
        mov     [rbp+2280], rax
        mov     rax, 0x63ffffffffffffce
        mov     [rbp+2288], rax
        mov     rax, 0xdfffffffffffffc8
        mov     [rbp+2296], rax
        mov     rax, 0x6fffffffffffffc8
        mov     [rbp+2304], rax
        mov     rax, 0xbfffffffffffffa
        mov     [rbp+2312], rax
        mov     rax, 0x17fffffffffffff4
        mov     [rbp+2320], rax

// Save the result and point pointers; k = scalar mod n_521

        mov     [rbp+8528], rdi
        mov     [rbp+8536], rdx
        lea     rdi, [rbp+576]
        CFI_CALL(Lp521_jscalarmul_mod_n521_9)

// n_521 - k, the flag of k even (all ones) and u = (k or n_521 - k) + 2^522

        mov     rax, 0xbb6fb71e91386409
        sub     rax, [rbp+576]
        mov     [rbp+648], rax
        mov     rax, 0x3bb5c9b8899c47ae
        sbb     rax, [rbp+584]
        mov     [rbp+656], rax
        mov     rax, 0x7fcc0148f709a5d0
        sbb     rax, [rbp+592]
        mov     [rbp+664], rax
        mov     rax, 0x51868783bf2f966b
        sbb     rax, [rbp+600]
        mov     [rbp+672], rax
        mov     rax, 0xfffffffffffffffa
        sbb     rax, [rbp+608]
        mov     [rbp+680], rax
        mov     rax, 0xffffffffffffffff
        sbb     rax, [rbp+616]
        mov     [rbp+688], rax
        mov     rax, 0xffffffffffffffff
        sbb     rax, [rbp+624]
        mov     [rbp+696], rax
        mov     rax, 0xffffffffffffffff
        sbb     rax, [rbp+632]
        mov     [rbp+704], rax
        mov     rax, 0x1ff
        sbb     rax, [rbp+640]
        mov     [rbp+712], rax
        mov     rcx, [rbp+576]
        and     rcx, 1
        sub     rcx, 1
        mov     [rbp+8512], rcx
        mov     rax, [rbp+576]
        test    rcx, rcx
        cmovnz  rax, [rbp+648]
        mov     [rbp+720], rax
        mov     rax, [rbp+584]
        test    rcx, rcx
        cmovnz  rax, [rbp+656]
        mov     [rbp+728], rax
        mov     rax, [rbp+592]
        test    rcx, rcx
        cmovnz  rax, [rbp+664]
        mov     [rbp+736], rax
        mov     rax, [rbp+600]
        test    rcx, rcx
        cmovnz  rax, [rbp+672]
        mov     [rbp+744], rax
        mov     rax, [rbp+608]
        test    rcx, rcx
        cmovnz  rax, [rbp+680]
        mov     [rbp+752], rax
        mov     rax, [rbp+616]
        test    rcx, rcx
        cmovnz  rax, [rbp+688]
        mov     [rbp+760], rax
        mov     rax, [rbp+624]
        test    rcx, rcx
        cmovnz  rax, [rbp+696]
        mov     [rbp+768], rax
        mov     rax, [rbp+632]
        test    rcx, rcx
        cmovnz  rax, [rbp+704]
        mov     [rbp+776], rax
        mov     rax, [rbp+640]
        test    rcx, rcx
        cmovnz  rax, [rbp+712]
        or      rax, 0x400
        mov     [rbp+784], rax
        CFI_CALL(Lp521_jscalarmul_digits)

// The input point mod p_521, in radix 2^58

        lea     rdi, [rbp+864]
        mov     rsi, [rbp+8536]
        CFI_CALL(Lp521_jscalarmul_mod_p521_9)
        lea     rdi, [rbp+7888]
        lea     rsi, [rbp+864]
        CFI_CALL(Lp521_jscalarmul_fromsat)
        lea     rdi, [rbp+936]
        mov     rsi, [rbp+8536]
        add     rsi, 72
        CFI_CALL(Lp521_jscalarmul_mod_p521_9)
        lea     rdi, [rbp+7960]
        lea     rsi, [rbp+936]
        CFI_CALL(Lp521_jscalarmul_fromsat)
        lea     rdi, [rbp+1008]
        mov     rsi, [rbp+8536]
        add     rsi, 144
        CFI_CALL(Lp521_jscalarmul_mod_p521_9)
        lea     rdi, [rbp+7024]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmul_fromsat)

// The table, its planes; the start from the top digit 86

        CFI_CALL(Lp521_jscalarmul_table)
        CFI_CALL(Lp521_jscalarmul_planes)
        mov     qword ptr [rbp+8520], 86
        lea     rsi, [rbp+8400]
        CFI_CALL(Lp521_jscalarmul_sel)
        CFI_CALL(Lp521_jscalarmul_pick)
        CFI_CALL(Lp521_jscalarmul_start)
        CFI_CALL(Lp521_jscalarmul_hstart)
        mov     qword ptr [rbp+8520], 85
        CFI_CALL(Lp521_jscalarmul_windows)

// The other batches of 8 digits

        lea     rsi, [rbp+8392]
        CFI_CALL(Lp521_jscalarmul_sel)
        mov     qword ptr [rbp+8520], 79
        CFI_CALL(Lp521_jscalarmul_windows)
        lea     rsi, [rbp+8384]
        CFI_CALL(Lp521_jscalarmul_sel)
        mov     qword ptr [rbp+8520], 71
        CFI_CALL(Lp521_jscalarmul_windows)
        lea     rsi, [rbp+8376]
        CFI_CALL(Lp521_jscalarmul_sel)
        mov     qword ptr [rbp+8520], 63
        CFI_CALL(Lp521_jscalarmul_windows)
        lea     rsi, [rbp+8368]
        CFI_CALL(Lp521_jscalarmul_sel)
        mov     qword ptr [rbp+8520], 55
        CFI_CALL(Lp521_jscalarmul_windows)
        lea     rsi, [rbp+8360]
        CFI_CALL(Lp521_jscalarmul_sel)
        mov     qword ptr [rbp+8520], 47
        CFI_CALL(Lp521_jscalarmul_windows)
        lea     rsi, [rbp+8352]
        CFI_CALL(Lp521_jscalarmul_sel)
        mov     qword ptr [rbp+8520], 39
        CFI_CALL(Lp521_jscalarmul_windows)
        lea     rsi, [rbp+8344]
        CFI_CALL(Lp521_jscalarmul_sel)
        mov     qword ptr [rbp+8520], 31
        CFI_CALL(Lp521_jscalarmul_windows)
        lea     rsi, [rbp+8336]
        CFI_CALL(Lp521_jscalarmul_sel)
        mov     qword ptr [rbp+8520], 23
        CFI_CALL(Lp521_jscalarmul_windows)
        lea     rsi, [rbp+8328]
        CFI_CALL(Lp521_jscalarmul_sel)
        mov     qword ptr [rbp+8520], 15
        CFI_CALL(Lp521_jscalarmul_windows)
        lea     rsi, [rbp+8320]
        CFI_CALL(Lp521_jscalarmul_sel)
        mov     qword ptr [rbp+8520], 7
        CFI_CALL(Lp521_jscalarmul_windows)

// The result: (X3, Y, Z * F) to saturated form mod p_521, y negated if k even

        CFI_CALL(Lp521_jscalarmul_hstout)
        CFI_CALL(Lp521_jscalarmul_end)
        mov     rdi, [rbp+8528]
        lea     rsi, [rbp+1512]
        CFI_CALL(Lp521_jscalarmul_tosat)
        mov     rdi, [rbp+8528]
        mov     rsi, rdi
        CFI_CALL(Lp521_jscalarmul_mod_p521_9)
        mov     rdi, [rbp+8528]
        add     rdi, 72
        lea     rsi, [rbp+288]
        CFI_CALL(Lp521_jscalarmul_tosat)
        mov     rdi, [rbp+8528]
        add     rdi, 72
        mov     rsi, rdi
        CFI_CALL(Lp521_jscalarmul_mod_p521_9)
        mov     rdi, [rbp+8528]
        add     rdi, 144
        lea     rsi, [rbp+2632]
        CFI_CALL(Lp521_jscalarmul_tosat)
        mov     rdi, [rbp+8528]
        add     rdi, 144
        mov     rsi, rdi
        CFI_CALL(Lp521_jscalarmul_mod_p521_9)
        mov     rdi, [rbp+8528]
        add     rdi, 72
        mov     rsi, [rbp+8512]
        mov     rdx, rdi
        CFI_CALL(Lp521_jscalarmul_optneg)

// Restore stack and registers and return

        CFI_INC_RSP(15424)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

#if WINDOWS_ABI
S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p521_jscalarmul)
#endif

// ****************************************************************************
// Local routine: one window: five doublings, the entry (V5J pick
// and its conversion to H-form), the merged doubling and
// addition.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_window)

        .balign 64
Lp521_jscalarmul_window:
        CFI_START
        CFI_CALL(Lp521_jscalarmul_hdbl)
        CFI_CALL(Lp521_jscalarmul_hdbl)
        CFI_CALL(Lp521_jscalarmul_hdbl)
        CFI_CALL(Lp521_jscalarmul_hdbl)
        CFI_CALL(Lp521_jscalarmul_hdbl)
        CFI_CALL(Lp521_jscalarmul_pick)
        CFI_CALL(Lp521_jscalarmul_hentry)
        CFI_CALL(Lp521_jscalarmul_hadd)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_window)

// ****************************************************************************
// Local routine: the windows of digits [rbp + 8520] down to the next multiple
// of 8 (the digit counter ends one below it).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_windows)

        .balign 64
Lp521_jscalarmul_windows:
        CFI_START
Lp521_jscalarmul_windows_loop:
        CFI_CALL(Lp521_jscalarmul_window)
        sub     qword ptr [rbp+8520], 1
        mov     rax, [rbp+8520]
        not     rax
        test    rax, 7
        jnz     Lp521_jscalarmul_windows_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_windows)

// ****************************************************************************
// Local routine: the entry of the digit [rbp + 8520]: its looked-up entry
// copied to rbp + 432, y negated as 2p - y if the digit is negative.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_pick)

        .balign 64
Lp521_jscalarmul_pick:
        CFI_START
        mov     r8, [rbp+8520]
        mov     rax, r8
        and     rax, 7
        imul    rax, rax, 144
        lea     rsi, [rbp+rax+2560]
        lea     rdi, [rbp+432]
        vmovdqu ymm0, [rsi+0]
        vmovdqu ymm1, [rsi+32]
        vmovdqu ymm2, [rsi+64]
        vmovdqu ymm3, [rsi+96]
        vmovdqu xmm4, [rsi+128]
        vmovdqu [rdi+0], ymm0
        vmovdqu [rdi+32], ymm1
        vmovdqu [rdi+64], ymm2
        vmovdqu [rdi+96], ymm3
        vmovdqu [rdi+128], xmm4
        vzeroupper
        movsx   rcx, byte ptr [rbp+r8+8416]
        mov     rax, [rdi+72]
        mov     rdx, 0x7fffffffffffffe
        sub     rdx, rax
        test    rcx, rcx
        cmovnz  rax, rdx
        mov     [rdi+72], rax
        mov     rax, [rdi+80]
        mov     rdx, 0x7fffffffffffffe
        sub     rdx, rax
        test    rcx, rcx
        cmovnz  rax, rdx
        mov     [rdi+80], rax
        mov     rax, [rdi+88]
        mov     rdx, 0x7fffffffffffffe
        sub     rdx, rax
        test    rcx, rcx
        cmovnz  rax, rdx
        mov     [rdi+88], rax
        mov     rax, [rdi+96]
        mov     rdx, 0x7fffffffffffffe
        sub     rdx, rax
        test    rcx, rcx
        cmovnz  rax, rdx
        mov     [rdi+96], rax
        mov     rax, [rdi+104]
        mov     rdx, 0x7fffffffffffffe
        sub     rdx, rax
        test    rcx, rcx
        cmovnz  rax, rdx
        mov     [rdi+104], rax
        mov     rax, [rdi+112]
        mov     rdx, 0x7fffffffffffffe
        sub     rdx, rax
        test    rcx, rcx
        cmovnz  rax, rdx
        mov     [rdi+112], rax
        mov     rax, [rdi+120]
        mov     rdx, 0x7fffffffffffffe
        sub     rdx, rax
        test    rcx, rcx
        cmovnz  rax, rdx
        mov     [rdi+120], rax
        mov     rax, [rdi+128]
        mov     rdx, 0x7fffffffffffffe
        sub     rdx, rax
        test    rcx, rcx
        cmovnz  rax, rdx
        mov     [rdi+128], rax
        mov     rax, [rdi+136]
        mov     rdx, 0x3fffffffffffffe
        sub     rdx, rax
        test    rcx, rcx
        cmovnz  rax, rdx
        mov     [rdi+136], rax
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_pick)

// ****************************************************************************
// Local routine: 8 constant-time table lookups: the entries selected by the
// 8 index bytes at rsi, to rbp + 2560 + 144 l. For each dword position q and
// group g, vpermd selects dword q of the entries (i AND 7) of the plane, and
// the mask of the lanes with i >> 3 = g keeps those of group g.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_sel)

        .balign 64
Lp521_jscalarmul_sel:
        CFI_START
        vpmovzxbd ymm8, [rsi]
        vpsrld  ymm9, ymm8, 3
        mov     eax, 1
        vmovd   xmm14, eax
        vpbroadcastd ymm14, xmm14
        vpsubd  ymm10, ymm9, ymm14
        vpsrad  ymm10, ymm10, 31
        vpxor   ymm11, ymm9, ymm14
        vpsubd  ymm11, ymm11, ymm14
        vpsrad  ymm11, ymm11, 31
        vpaddd  ymm15, ymm14, ymm14
        vpxor   ymm12, ymm9, ymm15
        vpsubd  ymm12, ymm12, ymm14
        vpsrad  ymm12, ymm12, 31
        vpaddd  ymm15, ymm15, ymm14
        vpxor   ymm13, ymm9, ymm15
        vpsubd  ymm13, ymm13, ymm14
        vpsrad  ymm13, ymm13, 31
        vpermd  ymm0, ymm8, [rbp+3712]
        vpand   ymm0, ymm0, ymm10
        vpermd  ymm15, ymm8, [rbp+4864]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm0, ymm0, ymm15
        vpermd  ymm15, ymm8, [rbp+6016]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm0, ymm0, ymm15
        vpermd  ymm15, ymm8, [rbp+7168]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm0, ymm0, ymm15
        vpermd  ymm1, ymm8, [rbp+3744]
        vpand   ymm1, ymm1, ymm10
        vpermd  ymm15, ymm8, [rbp+4896]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm1, ymm1, ymm15
        vpermd  ymm15, ymm8, [rbp+6048]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm1, ymm1, ymm15
        vpermd  ymm15, ymm8, [rbp+7200]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm1, ymm1, ymm15
        vpermd  ymm2, ymm8, [rbp+3776]
        vpand   ymm2, ymm2, ymm10
        vpermd  ymm15, ymm8, [rbp+4928]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm2, ymm2, ymm15
        vpermd  ymm15, ymm8, [rbp+6080]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm2, ymm2, ymm15
        vpermd  ymm15, ymm8, [rbp+7232]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm2, ymm2, ymm15
        vpermd  ymm3, ymm8, [rbp+3808]
        vpand   ymm3, ymm3, ymm10
        vpermd  ymm15, ymm8, [rbp+4960]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm3, ymm3, ymm15
        vpermd  ymm15, ymm8, [rbp+6112]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm3, ymm3, ymm15
        vpermd  ymm15, ymm8, [rbp+7264]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm3, ymm3, ymm15
        vpermd  ymm4, ymm8, [rbp+3840]
        vpand   ymm4, ymm4, ymm10
        vpermd  ymm15, ymm8, [rbp+4992]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm4, ymm4, ymm15
        vpermd  ymm15, ymm8, [rbp+6144]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm4, ymm4, ymm15
        vpermd  ymm15, ymm8, [rbp+7296]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm4, ymm4, ymm15
        vpermd  ymm5, ymm8, [rbp+3872]
        vpand   ymm5, ymm5, ymm10
        vpermd  ymm15, ymm8, [rbp+5024]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm5, ymm5, ymm15
        vpermd  ymm15, ymm8, [rbp+6176]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm5, ymm5, ymm15
        vpermd  ymm15, ymm8, [rbp+7328]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm5, ymm5, ymm15
        vpermd  ymm6, ymm8, [rbp+3904]
        vpand   ymm6, ymm6, ymm10
        vpermd  ymm15, ymm8, [rbp+5056]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm6, ymm6, ymm15
        vpermd  ymm15, ymm8, [rbp+6208]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm6, ymm6, ymm15
        vpermd  ymm15, ymm8, [rbp+7360]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm6, ymm6, ymm15
        vpermd  ymm7, ymm8, [rbp+3936]
        vpand   ymm7, ymm7, ymm10
        vpermd  ymm15, ymm8, [rbp+5088]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm7, ymm7, ymm15
        vpermd  ymm15, ymm8, [rbp+6240]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm7, ymm7, ymm15
        vpermd  ymm15, ymm8, [rbp+7392]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm7, ymm7, ymm15
        vpshufd ymm9, ymm1, 0xb1
        vpshufd ymm14, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm9, 0xaa
        vpblendd ymm1, ymm14, ymm1, 0xaa
        vpshufd ymm9, ymm3, 0xb1
        vpshufd ymm14, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm9, 0xaa
        vpblendd ymm3, ymm14, ymm3, 0xaa
        vpunpcklqdq ymm9, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm14, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm9
        vmovdqa ymm1, ymm14
        vpshufd ymm9, ymm5, 0xb1
        vpshufd ymm14, ymm4, 0xb1
        vpblendd ymm4, ymm4, ymm9, 0xaa
        vpblendd ymm5, ymm14, ymm5, 0xaa
        vpshufd ymm9, ymm7, 0xb1
        vpshufd ymm14, ymm6, 0xb1
        vpblendd ymm6, ymm6, ymm9, 0xaa
        vpblendd ymm7, ymm14, ymm7, 0xaa
        vpunpcklqdq ymm9, ymm4, ymm6
        vpunpckhqdq ymm6, ymm4, ymm6
        vpunpcklqdq ymm14, ymm5, ymm7
        vpunpckhqdq ymm7, ymm5, ymm7
        vmovdqa ymm4, ymm9
        vmovdqa ymm5, ymm14
        vperm2i128 ymm9, ymm0, ymm4, 0x20
        vperm2i128 ymm4, ymm0, ymm4, 0x31
        vmovdqa ymm0, ymm9
        vperm2i128 ymm9, ymm1, ymm5, 0x20
        vperm2i128 ymm5, ymm1, ymm5, 0x31
        vmovdqa ymm1, ymm9
        vperm2i128 ymm9, ymm2, ymm6, 0x20
        vperm2i128 ymm6, ymm2, ymm6, 0x31
        vmovdqa ymm2, ymm9
        vperm2i128 ymm9, ymm3, ymm7, 0x20
        vperm2i128 ymm7, ymm3, ymm7, 0x31
        vmovdqa ymm3, ymm9
        vmovdqu [rbp+2560], ymm0
        vmovdqu [rbp+2704], ymm1
        vmovdqu [rbp+2848], ymm2
        vmovdqu [rbp+2992], ymm3
        vmovdqu [rbp+3136], ymm4
        vmovdqu [rbp+3280], ymm5
        vmovdqu [rbp+3424], ymm6
        vmovdqu [rbp+3568], ymm7
        vpermd  ymm0, ymm8, [rbp+3968]
        vpand   ymm0, ymm0, ymm10
        vpermd  ymm15, ymm8, [rbp+5120]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm0, ymm0, ymm15
        vpermd  ymm15, ymm8, [rbp+6272]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm0, ymm0, ymm15
        vpermd  ymm15, ymm8, [rbp+7424]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm0, ymm0, ymm15
        vpermd  ymm1, ymm8, [rbp+4000]
        vpand   ymm1, ymm1, ymm10
        vpermd  ymm15, ymm8, [rbp+5152]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm1, ymm1, ymm15
        vpermd  ymm15, ymm8, [rbp+6304]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm1, ymm1, ymm15
        vpermd  ymm15, ymm8, [rbp+7456]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm1, ymm1, ymm15
        vpermd  ymm2, ymm8, [rbp+4032]
        vpand   ymm2, ymm2, ymm10
        vpermd  ymm15, ymm8, [rbp+5184]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm2, ymm2, ymm15
        vpermd  ymm15, ymm8, [rbp+6336]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm2, ymm2, ymm15
        vpermd  ymm15, ymm8, [rbp+7488]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm2, ymm2, ymm15
        vpermd  ymm3, ymm8, [rbp+4064]
        vpand   ymm3, ymm3, ymm10
        vpermd  ymm15, ymm8, [rbp+5216]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm3, ymm3, ymm15
        vpermd  ymm15, ymm8, [rbp+6368]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm3, ymm3, ymm15
        vpermd  ymm15, ymm8, [rbp+7520]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm3, ymm3, ymm15
        vpermd  ymm4, ymm8, [rbp+4096]
        vpand   ymm4, ymm4, ymm10
        vpermd  ymm15, ymm8, [rbp+5248]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm4, ymm4, ymm15
        vpermd  ymm15, ymm8, [rbp+6400]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm4, ymm4, ymm15
        vpermd  ymm15, ymm8, [rbp+7552]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm4, ymm4, ymm15
        vpermd  ymm5, ymm8, [rbp+4128]
        vpand   ymm5, ymm5, ymm10
        vpermd  ymm15, ymm8, [rbp+5280]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm5, ymm5, ymm15
        vpermd  ymm15, ymm8, [rbp+6432]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm5, ymm5, ymm15
        vpermd  ymm15, ymm8, [rbp+7584]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm5, ymm5, ymm15
        vpermd  ymm6, ymm8, [rbp+4160]
        vpand   ymm6, ymm6, ymm10
        vpermd  ymm15, ymm8, [rbp+5312]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm6, ymm6, ymm15
        vpermd  ymm15, ymm8, [rbp+6464]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm6, ymm6, ymm15
        vpermd  ymm15, ymm8, [rbp+7616]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm6, ymm6, ymm15
        vpermd  ymm7, ymm8, [rbp+4192]
        vpand   ymm7, ymm7, ymm10
        vpermd  ymm15, ymm8, [rbp+5344]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm7, ymm7, ymm15
        vpermd  ymm15, ymm8, [rbp+6496]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm7, ymm7, ymm15
        vpermd  ymm15, ymm8, [rbp+7648]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm7, ymm7, ymm15
        vpshufd ymm9, ymm1, 0xb1
        vpshufd ymm14, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm9, 0xaa
        vpblendd ymm1, ymm14, ymm1, 0xaa
        vpshufd ymm9, ymm3, 0xb1
        vpshufd ymm14, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm9, 0xaa
        vpblendd ymm3, ymm14, ymm3, 0xaa
        vpunpcklqdq ymm9, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm14, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm9
        vmovdqa ymm1, ymm14
        vpshufd ymm9, ymm5, 0xb1
        vpshufd ymm14, ymm4, 0xb1
        vpblendd ymm4, ymm4, ymm9, 0xaa
        vpblendd ymm5, ymm14, ymm5, 0xaa
        vpshufd ymm9, ymm7, 0xb1
        vpshufd ymm14, ymm6, 0xb1
        vpblendd ymm6, ymm6, ymm9, 0xaa
        vpblendd ymm7, ymm14, ymm7, 0xaa
        vpunpcklqdq ymm9, ymm4, ymm6
        vpunpckhqdq ymm6, ymm4, ymm6
        vpunpcklqdq ymm14, ymm5, ymm7
        vpunpckhqdq ymm7, ymm5, ymm7
        vmovdqa ymm4, ymm9
        vmovdqa ymm5, ymm14
        vperm2i128 ymm9, ymm0, ymm4, 0x20
        vperm2i128 ymm4, ymm0, ymm4, 0x31
        vmovdqa ymm0, ymm9
        vperm2i128 ymm9, ymm1, ymm5, 0x20
        vperm2i128 ymm5, ymm1, ymm5, 0x31
        vmovdqa ymm1, ymm9
        vperm2i128 ymm9, ymm2, ymm6, 0x20
        vperm2i128 ymm6, ymm2, ymm6, 0x31
        vmovdqa ymm2, ymm9
        vperm2i128 ymm9, ymm3, ymm7, 0x20
        vperm2i128 ymm7, ymm3, ymm7, 0x31
        vmovdqa ymm3, ymm9
        vmovdqu [rbp+2592], ymm0
        vmovdqu [rbp+2736], ymm1
        vmovdqu [rbp+2880], ymm2
        vmovdqu [rbp+3024], ymm3
        vmovdqu [rbp+3168], ymm4
        vmovdqu [rbp+3312], ymm5
        vmovdqu [rbp+3456], ymm6
        vmovdqu [rbp+3600], ymm7
        vpermd  ymm0, ymm8, [rbp+4224]
        vpand   ymm0, ymm0, ymm10
        vpermd  ymm15, ymm8, [rbp+5376]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm0, ymm0, ymm15
        vpermd  ymm15, ymm8, [rbp+6528]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm0, ymm0, ymm15
        vpermd  ymm15, ymm8, [rbp+7680]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm0, ymm0, ymm15
        vpermd  ymm1, ymm8, [rbp+4256]
        vpand   ymm1, ymm1, ymm10
        vpermd  ymm15, ymm8, [rbp+5408]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm1, ymm1, ymm15
        vpermd  ymm15, ymm8, [rbp+6560]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm1, ymm1, ymm15
        vpermd  ymm15, ymm8, [rbp+7712]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm1, ymm1, ymm15
        vpermd  ymm2, ymm8, [rbp+4288]
        vpand   ymm2, ymm2, ymm10
        vpermd  ymm15, ymm8, [rbp+5440]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm2, ymm2, ymm15
        vpermd  ymm15, ymm8, [rbp+6592]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm2, ymm2, ymm15
        vpermd  ymm15, ymm8, [rbp+7744]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm2, ymm2, ymm15
        vpermd  ymm3, ymm8, [rbp+4320]
        vpand   ymm3, ymm3, ymm10
        vpermd  ymm15, ymm8, [rbp+5472]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm3, ymm3, ymm15
        vpermd  ymm15, ymm8, [rbp+6624]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm3, ymm3, ymm15
        vpermd  ymm15, ymm8, [rbp+7776]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm3, ymm3, ymm15
        vpermd  ymm4, ymm8, [rbp+4352]
        vpand   ymm4, ymm4, ymm10
        vpermd  ymm15, ymm8, [rbp+5504]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm4, ymm4, ymm15
        vpermd  ymm15, ymm8, [rbp+6656]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm4, ymm4, ymm15
        vpermd  ymm15, ymm8, [rbp+7808]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm4, ymm4, ymm15
        vpermd  ymm5, ymm8, [rbp+4384]
        vpand   ymm5, ymm5, ymm10
        vpermd  ymm15, ymm8, [rbp+5536]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm5, ymm5, ymm15
        vpermd  ymm15, ymm8, [rbp+6688]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm5, ymm5, ymm15
        vpermd  ymm15, ymm8, [rbp+7840]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm5, ymm5, ymm15
        vpermd  ymm6, ymm8, [rbp+4416]
        vpand   ymm6, ymm6, ymm10
        vpermd  ymm15, ymm8, [rbp+5568]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm6, ymm6, ymm15
        vpermd  ymm15, ymm8, [rbp+6720]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm6, ymm6, ymm15
        vpermd  ymm15, ymm8, [rbp+7872]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm6, ymm6, ymm15
        vpermd  ymm7, ymm8, [rbp+4448]
        vpand   ymm7, ymm7, ymm10
        vpermd  ymm15, ymm8, [rbp+5600]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm7, ymm7, ymm15
        vpermd  ymm15, ymm8, [rbp+6752]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm7, ymm7, ymm15
        vpermd  ymm15, ymm8, [rbp+7904]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm7, ymm7, ymm15
        vpshufd ymm9, ymm1, 0xb1
        vpshufd ymm14, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm9, 0xaa
        vpblendd ymm1, ymm14, ymm1, 0xaa
        vpshufd ymm9, ymm3, 0xb1
        vpshufd ymm14, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm9, 0xaa
        vpblendd ymm3, ymm14, ymm3, 0xaa
        vpunpcklqdq ymm9, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm14, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm9
        vmovdqa ymm1, ymm14
        vpshufd ymm9, ymm5, 0xb1
        vpshufd ymm14, ymm4, 0xb1
        vpblendd ymm4, ymm4, ymm9, 0xaa
        vpblendd ymm5, ymm14, ymm5, 0xaa
        vpshufd ymm9, ymm7, 0xb1
        vpshufd ymm14, ymm6, 0xb1
        vpblendd ymm6, ymm6, ymm9, 0xaa
        vpblendd ymm7, ymm14, ymm7, 0xaa
        vpunpcklqdq ymm9, ymm4, ymm6
        vpunpckhqdq ymm6, ymm4, ymm6
        vpunpcklqdq ymm14, ymm5, ymm7
        vpunpckhqdq ymm7, ymm5, ymm7
        vmovdqa ymm4, ymm9
        vmovdqa ymm5, ymm14
        vperm2i128 ymm9, ymm0, ymm4, 0x20
        vperm2i128 ymm4, ymm0, ymm4, 0x31
        vmovdqa ymm0, ymm9
        vperm2i128 ymm9, ymm1, ymm5, 0x20
        vperm2i128 ymm5, ymm1, ymm5, 0x31
        vmovdqa ymm1, ymm9
        vperm2i128 ymm9, ymm2, ymm6, 0x20
        vperm2i128 ymm6, ymm2, ymm6, 0x31
        vmovdqa ymm2, ymm9
        vperm2i128 ymm9, ymm3, ymm7, 0x20
        vperm2i128 ymm7, ymm3, ymm7, 0x31
        vmovdqa ymm3, ymm9
        vmovdqu [rbp+2624], ymm0
        vmovdqu [rbp+2768], ymm1
        vmovdqu [rbp+2912], ymm2
        vmovdqu [rbp+3056], ymm3
        vmovdqu [rbp+3200], ymm4
        vmovdqu [rbp+3344], ymm5
        vmovdqu [rbp+3488], ymm6
        vmovdqu [rbp+3632], ymm7
        vpermd  ymm0, ymm8, [rbp+4480]
        vpand   ymm0, ymm0, ymm10
        vpermd  ymm15, ymm8, [rbp+5632]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm0, ymm0, ymm15
        vpermd  ymm15, ymm8, [rbp+6784]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm0, ymm0, ymm15
        vpermd  ymm15, ymm8, [rbp+7936]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm0, ymm0, ymm15
        vpermd  ymm1, ymm8, [rbp+4512]
        vpand   ymm1, ymm1, ymm10
        vpermd  ymm15, ymm8, [rbp+5664]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm1, ymm1, ymm15
        vpermd  ymm15, ymm8, [rbp+6816]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm1, ymm1, ymm15
        vpermd  ymm15, ymm8, [rbp+7968]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm1, ymm1, ymm15
        vpermd  ymm2, ymm8, [rbp+4544]
        vpand   ymm2, ymm2, ymm10
        vpermd  ymm15, ymm8, [rbp+5696]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm2, ymm2, ymm15
        vpermd  ymm15, ymm8, [rbp+6848]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm2, ymm2, ymm15
        vpermd  ymm15, ymm8, [rbp+8000]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm2, ymm2, ymm15
        vpermd  ymm3, ymm8, [rbp+4576]
        vpand   ymm3, ymm3, ymm10
        vpermd  ymm15, ymm8, [rbp+5728]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm3, ymm3, ymm15
        vpermd  ymm15, ymm8, [rbp+6880]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm3, ymm3, ymm15
        vpermd  ymm15, ymm8, [rbp+8032]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm3, ymm3, ymm15
        vpermd  ymm4, ymm8, [rbp+4608]
        vpand   ymm4, ymm4, ymm10
        vpermd  ymm15, ymm8, [rbp+5760]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm4, ymm4, ymm15
        vpermd  ymm15, ymm8, [rbp+6912]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm4, ymm4, ymm15
        vpermd  ymm15, ymm8, [rbp+8064]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm4, ymm4, ymm15
        vpermd  ymm5, ymm8, [rbp+4640]
        vpand   ymm5, ymm5, ymm10
        vpermd  ymm15, ymm8, [rbp+5792]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm5, ymm5, ymm15
        vpermd  ymm15, ymm8, [rbp+6944]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm5, ymm5, ymm15
        vpermd  ymm15, ymm8, [rbp+8096]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm5, ymm5, ymm15
        vpermd  ymm6, ymm8, [rbp+4672]
        vpand   ymm6, ymm6, ymm10
        vpermd  ymm15, ymm8, [rbp+5824]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm6, ymm6, ymm15
        vpermd  ymm15, ymm8, [rbp+6976]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm6, ymm6, ymm15
        vpermd  ymm15, ymm8, [rbp+8128]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm6, ymm6, ymm15
        vpermd  ymm7, ymm8, [rbp+4704]
        vpand   ymm7, ymm7, ymm10
        vpermd  ymm15, ymm8, [rbp+5856]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm7, ymm7, ymm15
        vpermd  ymm15, ymm8, [rbp+7008]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm7, ymm7, ymm15
        vpermd  ymm15, ymm8, [rbp+8160]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm7, ymm7, ymm15
        vpshufd ymm9, ymm1, 0xb1
        vpshufd ymm14, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm9, 0xaa
        vpblendd ymm1, ymm14, ymm1, 0xaa
        vpshufd ymm9, ymm3, 0xb1
        vpshufd ymm14, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm9, 0xaa
        vpblendd ymm3, ymm14, ymm3, 0xaa
        vpunpcklqdq ymm9, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm14, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm9
        vmovdqa ymm1, ymm14
        vpshufd ymm9, ymm5, 0xb1
        vpshufd ymm14, ymm4, 0xb1
        vpblendd ymm4, ymm4, ymm9, 0xaa
        vpblendd ymm5, ymm14, ymm5, 0xaa
        vpshufd ymm9, ymm7, 0xb1
        vpshufd ymm14, ymm6, 0xb1
        vpblendd ymm6, ymm6, ymm9, 0xaa
        vpblendd ymm7, ymm14, ymm7, 0xaa
        vpunpcklqdq ymm9, ymm4, ymm6
        vpunpckhqdq ymm6, ymm4, ymm6
        vpunpcklqdq ymm14, ymm5, ymm7
        vpunpckhqdq ymm7, ymm5, ymm7
        vmovdqa ymm4, ymm9
        vmovdqa ymm5, ymm14
        vperm2i128 ymm9, ymm0, ymm4, 0x20
        vperm2i128 ymm4, ymm0, ymm4, 0x31
        vmovdqa ymm0, ymm9
        vperm2i128 ymm9, ymm1, ymm5, 0x20
        vperm2i128 ymm5, ymm1, ymm5, 0x31
        vmovdqa ymm1, ymm9
        vperm2i128 ymm9, ymm2, ymm6, 0x20
        vperm2i128 ymm6, ymm2, ymm6, 0x31
        vmovdqa ymm2, ymm9
        vperm2i128 ymm9, ymm3, ymm7, 0x20
        vperm2i128 ymm7, ymm3, ymm7, 0x31
        vmovdqa ymm3, ymm9
        vmovdqu [rbp+2656], ymm0
        vmovdqu [rbp+2800], ymm1
        vmovdqu [rbp+2944], ymm2
        vmovdqu [rbp+3088], ymm3
        vmovdqu [rbp+3232], ymm4
        vmovdqu [rbp+3376], ymm5
        vmovdqu [rbp+3520], ymm6
        vmovdqu [rbp+3664], ymm7
        vpermd  ymm0, ymm8, [rbp+4736]
        vpand   ymm0, ymm0, ymm10
        vpermd  ymm15, ymm8, [rbp+5888]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm0, ymm0, ymm15
        vpermd  ymm15, ymm8, [rbp+7040]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm0, ymm0, ymm15
        vpermd  ymm15, ymm8, [rbp+8192]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm0, ymm0, ymm15
        vpermd  ymm1, ymm8, [rbp+4768]
        vpand   ymm1, ymm1, ymm10
        vpermd  ymm15, ymm8, [rbp+5920]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm1, ymm1, ymm15
        vpermd  ymm15, ymm8, [rbp+7072]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm1, ymm1, ymm15
        vpermd  ymm15, ymm8, [rbp+8224]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm1, ymm1, ymm15
        vpermd  ymm2, ymm8, [rbp+4800]
        vpand   ymm2, ymm2, ymm10
        vpermd  ymm15, ymm8, [rbp+5952]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm2, ymm2, ymm15
        vpermd  ymm15, ymm8, [rbp+7104]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm2, ymm2, ymm15
        vpermd  ymm15, ymm8, [rbp+8256]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm2, ymm2, ymm15
        vpermd  ymm3, ymm8, [rbp+4832]
        vpand   ymm3, ymm3, ymm10
        vpermd  ymm15, ymm8, [rbp+5984]
        vpand   ymm15, ymm15, ymm11
        vpor    ymm3, ymm3, ymm15
        vpermd  ymm15, ymm8, [rbp+7136]
        vpand   ymm15, ymm15, ymm12
        vpor    ymm3, ymm3, ymm15
        vpermd  ymm15, ymm8, [rbp+8288]
        vpand   ymm15, ymm15, ymm13
        vpor    ymm3, ymm3, ymm15
        vpxor   ymm4, ymm4, ymm4
        vpxor   ymm5, ymm5, ymm5
        vpxor   ymm6, ymm6, ymm6
        vpxor   ymm7, ymm7, ymm7
        vpshufd ymm9, ymm1, 0xb1
        vpshufd ymm14, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm9, 0xaa
        vpblendd ymm1, ymm14, ymm1, 0xaa
        vpshufd ymm9, ymm3, 0xb1
        vpshufd ymm14, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm9, 0xaa
        vpblendd ymm3, ymm14, ymm3, 0xaa
        vpunpcklqdq ymm9, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm14, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm9
        vmovdqa ymm1, ymm14
        vpshufd ymm9, ymm5, 0xb1
        vpshufd ymm14, ymm4, 0xb1
        vpblendd ymm4, ymm4, ymm9, 0xaa
        vpblendd ymm5, ymm14, ymm5, 0xaa
        vpshufd ymm9, ymm7, 0xb1
        vpshufd ymm14, ymm6, 0xb1
        vpblendd ymm6, ymm6, ymm9, 0xaa
        vpblendd ymm7, ymm14, ymm7, 0xaa
        vpunpcklqdq ymm9, ymm4, ymm6
        vpunpckhqdq ymm6, ymm4, ymm6
        vpunpcklqdq ymm14, ymm5, ymm7
        vpunpckhqdq ymm7, ymm5, ymm7
        vmovdqa ymm4, ymm9
        vmovdqa ymm5, ymm14
        vperm2i128 ymm9, ymm0, ymm4, 0x20
        vperm2i128 ymm4, ymm0, ymm4, 0x31
        vmovdqa ymm0, ymm9
        vperm2i128 ymm9, ymm1, ymm5, 0x20
        vperm2i128 ymm5, ymm1, ymm5, 0x31
        vmovdqa ymm1, ymm9
        vperm2i128 ymm9, ymm2, ymm6, 0x20
        vperm2i128 ymm6, ymm2, ymm6, 0x31
        vmovdqa ymm2, ymm9
        vperm2i128 ymm9, ymm3, ymm7, 0x20
        vperm2i128 ymm7, ymm3, ymm7, 0x31
        vmovdqa ymm3, ymm9
        vmovdqu [rbp+2688], xmm0
        vmovdqu [rbp+2832], xmm1
        vmovdqu [rbp+2976], xmm2
        vmovdqu [rbp+3120], xmm3
        vmovdqu [rbp+3264], xmm4
        vmovdqu [rbp+3408], xmm5
        vmovdqu [rbp+3552], xmm6
        vmovdqu [rbp+3696], xmm7
        vzeroupper
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_sel)

// ****************************************************************************
// Local routine: the doubling of the chain state (nu, m, Un, k, Y, Z) in H-form
// (at hb + 0, 6 x 96 bytes): the state of Q to the state of -2Q, 3M + 4S, hybrid
// kernels (word products by MULX, sums and carries by AVX2), woven.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_hdbl)

        .balign 64
Lp521_jscalarmul_hdbl:
        CFI_START
        lea     rdi, [rbp+8639]
        and     rdi, -64
        vmovdqu ymm3, [rdi+192]
        vpsllq  ymm3, ymm3, 3
        vmovdqu ymm4, [rdi+224]
        vpsllq  ymm4, ymm4, 3
        vmovdqu ymm5, [rdi+256]
        vpsllq  ymm5, ymm5, 3
        vmovdqu [rdi+2816], ymm3
        vmovdqu [rdi+2848], ymm4
        vmovdqu [rdi+2880], ymm5
        vpaddq  ymm6, ymm3, ymm4
        vmovdqu [rdi+2912], ymm6
        vpaddq  ymm6, ymm3, ymm5
        vmovdqu [rdi+2944], ymm6
        vpaddq  ymm6, ymm4, ymm5
        vmovdqu [rdi+2976], ymm6
        lea     r14, [rdi+2912]
        lea     rsi, [rdi+4480]
        vmovdqu ymm0, [rdi+288]
        mov     rdx, qword ptr [r14-96]
        vmovdqu ymm1, [rdi+320]
        mov     rcx, qword ptr [r14-88]
        vmovdqu ymm2, [rdi+352]
        add     rcx, rcx
        vpsllq  ymm0, ymm0, 1
        mov     r15, qword ptr [r14-80]
        vpsllq  ymm1, ymm1, 1
        add     r15, r15
        vpsllq  ymm2, ymm2, 1
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpaddq  ymm0, ymm0, [rdi]
        mulx    r13, r10, r15
        vpaddq  ymm1, ymm1, [rdi+32]
        mov     rdx, r15
        vpaddq  ymm2, ymm2, [rdi+64]
        mulx    rbx, rax, rcx
        vpsubq  ymm0, ymm0, [rdi+192]
        add     r8, rax
        vpsubq  ymm1, ymm1, [rdi+224]
        adc     r11, rbx
        vpsubq  ymm2, ymm2, [rdi+256]
        mulx    rbx, rax, qword ptr [r14-80]
        add     r9, rax
        vpaddq  ymm0, ymm0, [rdi+5952]
        adc     r12, rbx
        vpaddq  ymm1, ymm1, [rdi+5984]
        mov     rdx, qword ptr [r14-88]
        vpaddq  ymm2, ymm2, [rdi+6016]
        mulx    rbx, rax, rdx
        vpsrlq  ymm3, ymm0, 58
        add     r10, rax
        vpand   ymm0, ymm0, [rdi+5888]
        adc     r13, rbx
        vpsrlq  ymm4, ymm1, 58
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vpand   ymm1, ymm1, [rdi+5888]
        mov     qword ptr [rsi-120], r9
        vpsrlq  ymm5, ymm2, 58
        mov     qword ptr [rsi-88], r12
        vpand   ymm2, ymm2, [rdi+5888]
        mov     qword ptr [rsi-112], r10
        vpaddq  ymm1, ymm1, ymm3
        mov     qword ptr [rsi-80], r13
        vpaddq  ymm2, ymm2, ymm4
        mov     rdx, qword ptr [r14-64]
        vpermq  ymm5, ymm5, 0xd2
        mov     rcx, qword ptr [r14-56]
        vpsllvq ymm5, ymm5, [rdi+5920]
        add     rcx, rcx
        mov     r15, qword ptr [r14-48]
        vpaddq  ymm0, ymm0, ymm5
        add     r15, r15
        vmovdqu [rdi+864], ymm0
        mulx    r11, r8, rdx
        vmovdqu [rdi+896], ymm1
        mulx    r12, r9, rcx
        vmovdqu [rdi+928], ymm2
        mulx    r13, r10, r15
        vpsllq  ymm3, ymm0, 3
        mov     rdx, r15
        vpsllq  ymm4, ymm1, 3
        mulx    rbx, rax, rcx
        add     r8, rax
        vpsllq  ymm5, ymm2, 3
        adc     r11, rbx
        vmovdqu [rdi+3008], ymm3
        mulx    rbx, rax, qword ptr [r14-48]
        vmovdqu [rdi+3040], ymm4
        add     r9, rax
        vmovdqu [rdi+3072], ymm5
        adc     r12, rbx
        vpaddq  ymm6, ymm3, ymm4
        mov     rdx, qword ptr [r14-56]
        vmovdqu [rdi+3104], ymm6
        mulx    rbx, rax, rdx
        add     r10, rax
        vpaddq  ymm6, ymm3, ymm5
        adc     r13, rbx
        vmovdqu [rdi+3136], ymm6
        mov     qword ptr [rsi-64], r8
        vpaddq  ymm6, ymm4, ymm5
        mov     qword ptr [rsi-32], r11
        vmovdqu [rdi+3168], ymm6
        mov     qword ptr [rsi-56], r9
        vmovdqu ymm0, [rdi+288]
        mov     qword ptr [rsi-24], r12
        vmovdqu ymm1, [rdi+320]
        mov     qword ptr [rsi-48], r10
        vmovdqu ymm2, [rdi+352]
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        vpsllq  ymm0, ymm0, 1
        mov     rcx, qword ptr [r14-24]
        vpsllq  ymm1, ymm1, 1
        add     rcx, rcx
        vpsllq  ymm2, ymm2, 1
        mov     r15, qword ptr [r14-16]
        vpaddq  ymm0, ymm0, [rdi+192]
        add     r15, r15
        vpaddq  ymm1, ymm1, [rdi+224]
        mulx    r11, r8, rdx
        vpaddq  ymm2, ymm2, [rdi+256]
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vpsubq  ymm0, ymm0, [rdi]
        mov     rdx, r15
        vpsubq  ymm1, ymm1, [rdi+32]
        mulx    rbx, rax, rcx
        vpsubq  ymm2, ymm2, [rdi+64]
        add     r8, rax
        vpaddq  ymm0, ymm0, [rdi+5952]
        adc     r11, rbx
        vpaddq  ymm1, ymm1, [rdi+5984]
        mulx    rbx, rax, qword ptr [r14-16]
        vpaddq  ymm2, ymm2, [rdi+6016]
        add     r9, rax
        adc     r12, rbx
        vpsrlq  ymm3, ymm0, 58
        mov     rdx, qword ptr [r14-24]
        vpand   ymm0, ymm0, [rdi+5888]
        mulx    rbx, rax, rdx
        vpsrlq  ymm4, ymm1, 58
        add     r10, rax
        vpand   ymm1, ymm1, [rdi+5888]
        adc     r13, rbx
        vpsrlq  ymm5, ymm2, 58
        mov     qword ptr [rsi+0], r8
        vpand   ymm2, ymm2, [rdi+5888]
        mov     qword ptr [rsi+32], r11
        mov     qword ptr [rsi+8], r9
        vpaddq  ymm1, ymm1, ymm3
        mov     qword ptr [rsi+40], r12
        vpaddq  ymm2, ymm2, ymm4
        mov     qword ptr [rsi+16], r10
        vpermq  ymm5, ymm5, 0xd2
        mov     qword ptr [rsi+48], r13
        vpsllvq ymm5, ymm5, [rdi+5920]
        mov     rdx, qword ptr [r14+0]
        vpaddq  ymm0, ymm0, ymm5
        mov     rcx, qword ptr [r14+8]
        vmovdqu [rdi+960], ymm0
        add     rcx, rcx
        vmovdqu [rdi+992], ymm1
        mov     r15, qword ptr [r14+16]
        add     r15, r15
        vmovdqu [rdi+1024], ymm2
        mulx    r11, r8, rdx
        vpsllq  ymm3, ymm0, 4
        mulx    r12, r9, rcx
        vpsllq  ymm4, ymm1, 4
        mulx    r13, r10, r15
        vpsllq  ymm5, ymm2, 4
        mov     rdx, r15
        vmovdqu [rdi+3200], ymm3
        mulx    rbx, rax, rcx
        vmovdqu [rdi+3232], ymm4
        add     r8, rax
        adc     r11, rbx
        vmovdqu [rdi+3264], ymm5
        mulx    rbx, rax, qword ptr [r14+16]
        vpaddq  ymm6, ymm3, ymm4
        add     r9, rax
        vmovdqu [rdi+3296], ymm6
        adc     r12, rbx
        vpaddq  ymm6, ymm3, ymm5
        mov     rdx, qword ptr [r14+8]
        vmovdqu [rdi+3328], ymm6
        mulx    rbx, rax, rdx
        vpaddq  ymm6, ymm4, ymm5
        add     r10, rax
        adc     r13, rbx
        vmovdqu [rdi+3360], ymm6
        mov     qword ptr [rsi+64], r8
        vmovdqu ymm3, [rdi+384]
        mov     qword ptr [rsi+96], r11
        vpsllq  ymm3, ymm3, 4
        mov     qword ptr [rsi+72], r9
        vmovdqu ymm4, [rdi+416]
        mov     qword ptr [rsi+104], r12
        vpsllq  ymm4, ymm4, 4
        mov     qword ptr [rsi+80], r10
        vmovdqu ymm5, [rdi+448]
        mov     qword ptr [rsi+112], r13
        vpsllq  ymm5, ymm5, 4
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        vmovdqu [rdi+3392], ymm3
        mov     rcx, qword ptr [r14+40]
        vmovdqu [rdi+3424], ymm4
        add     rcx, rcx
        vmovdqu [rdi+3456], ymm5
        mov     r15, qword ptr [r14+48]
        vpaddq  ymm6, ymm3, ymm4
        add     r15, r15
        vmovdqu [rdi+3488], ymm6
        mulx    r11, r8, rdx
        vpaddq  ymm6, ymm3, ymm5
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vmovdqu [rdi+3520], ymm6
        mov     rdx, r15
        vpaddq  ymm6, ymm4, ymm5
        mulx    rbx, rax, rcx
        vmovdqu [rdi+3552], ymm6
        add     r8, rax
        vmovdqu ymm0, [rdi+96]
        adc     r11, rbx
        vmovdqu ymm1, [rdi+128]
        mulx    rbx, rax, qword ptr [r14+48]
        vmovdqu ymm2, [rdi+160]
        add     r9, rax
        adc     r12, rbx
        vpsubq  ymm0, ymm0, [rdi+192]
        mov     rdx, qword ptr [r14+40]
        vpsubq  ymm1, ymm1, [rdi+224]
        mulx    rbx, rax, rdx
        vpsubq  ymm2, ymm2, [rdi+256]
        add     r10, rax
        vpaddq  ymm0, ymm0, [rdi+5952]
        adc     r13, rbx
        vpaddq  ymm1, ymm1, [rdi+5984]
        mov     qword ptr [rsi-128], r8
        vpaddq  ymm2, ymm2, [rdi+6016]
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        vpsrlq  ymm3, ymm0, 58
        mov     qword ptr [rsi-88], r12
        vpand   ymm0, ymm0, [rdi+5888]
        mov     qword ptr [rsi-112], r10
        vpsrlq  ymm4, ymm1, 58
        mov     qword ptr [rsi-80], r13
        vpand   ymm1, ymm1, [rdi+5888]
        mov     rdx, qword ptr [r14+64]
        vpsrlq  ymm5, ymm2, 58
        mov     rcx, qword ptr [r14+72]
        vpand   ymm2, ymm2, [rdi+5888]
        add     rcx, rcx
        vpaddq  ymm1, ymm1, ymm3
        mov     r15, qword ptr [r14+80]
        add     r15, r15
        vpaddq  ymm2, ymm2, ymm4
        mulx    r11, r8, rdx
        vpermq  ymm5, ymm5, 0xd2
        mulx    r12, r9, rcx
        vpsllvq ymm5, ymm5, [rdi+5920]
        mulx    r13, r10, r15
        vpaddq  ymm0, ymm0, ymm5
        mov     rdx, r15
        vmovdqu [rdi+1056], ymm0
        mulx    rbx, rax, rcx
        vmovdqu [rdi+1088], ymm1
        add     r8, rax
        adc     r11, rbx
        vmovdqu [rdi+1120], ymm2
        mulx    rbx, rax, qword ptr [r14+80]
        vpsllq  ymm3, ymm0, 3
        add     r9, rax
        vpsllq  ymm4, ymm1, 3
        adc     r12, rbx
        vpsllq  ymm5, ymm2, 3
        mov     rdx, qword ptr [r14+72]
        vmovdqu [rdi+3584], ymm3
        mulx    rbx, rax, rdx
        vmovdqu [rdi+3616], ymm4
        add     r10, rax
        adc     r13, rbx
        vmovdqu [rdi+3648], ymm5
        mov     qword ptr [rsi-64], r8
        vpaddq  ymm6, ymm3, ymm4
        mov     qword ptr [rsi-32], r11
        vmovdqu [rdi+3680], ymm6
        mov     qword ptr [rsi-56], r9
        vpaddq  ymm6, ymm3, ymm5
        mov     qword ptr [rsi-24], r12
        vmovdqu [rdi+3712], ymm6
        mov     qword ptr [rsi-48], r10
        vpaddq  ymm6, ymm4, ymm5
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+3744], ymm6
        lea     r14, [rdi+3104]
        lea     r15, [rdi+3296]
        lea     rsi, [rdi+4864]
        vmovdqu ymm6, [rdi+4352]
        mov     rdx, qword ptr [r14-96]
        mulx    r11, r8, qword ptr [r15-96]
        mulx    r12, r9, qword ptr [r15-88]
        vpsrlq  ymm6, ymm6, 6
        mulx    r13, r10, qword ptr [r15-80]
        mov     rdx, qword ptr [r14-88]
        mulx    rbx, rax, qword ptr [r15-96]
        vmovdqu ymm7, [rdi+4416]
        add     r9, rax
        adc     r12, rbx
        vpsrlq  ymm7, ymm7, 6
        mulx    rbx, rax, qword ptr [r15-88]
        add     r10, rax
        adc     r13, rbx
        vmovdqu ymm8, [rdi+4480]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-80]
        add     r8, rax
        vpsrlq  ymm8, ymm8, 6
        adc     r11, rbx
        mov     rdx, qword ptr [r14-80]
        mulx    rbx, rax, qword ptr [r15-96]
        vmovdqu ymm9, [rdi+4544]
        add     r10, rax
        adc     r13, rbx
        vpsrlq  ymm9, ymm9, 6
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-88]
        add     r8, rax
        vmovdqu ymm10, [rdi+4608]
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-80]
        add     r9, rax
        vpsrlq  ymm10, ymm10, 6
        adc     r12, rbx
        mov     qword ptr [rsi-128], r8
        vmovdqu ymm11, [rdi+4672]
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        vpsrlq  ymm11, ymm11, 6
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14-64]
        vpsubq  ymm2, ymm10, ymm6
        mulx    r11, r8, qword ptr [r15-64]
        mulx    r12, r9, qword ptr [r15-56]
        mulx    r13, r10, qword ptr [r15-48]
        vpsubq  ymm2, ymm2, ymm8
        mov     rdx, qword ptr [r14-56]
        mulx    rbx, rax, qword ptr [r15-64]
        vpaddq  ymm2, ymm2, ymm7
        add     r9, rax
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-56]
        vpaddq  ymm2, ymm2, [rdi+4576]
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpsubq  ymm2, ymm2, [rdi+4384]
        mulx    rbx, rax, qword ptr [r15-48]
        add     r8, rax
        vpsubq  ymm2, ymm2, [rdi+4448]
        adc     r11, rbx
        mov     rdx, qword ptr [r14-48]
        mulx    rbx, rax, qword ptr [r15-64]
        vmovdqu ymm3, [rdi+4512]
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpermq  ymm3, ymm3, 0xd2
        mulx    rbx, rax, qword ptr [r15-56]
        add     r8, rax
        adc     r11, rbx
        vpsllvq ymm3, ymm3, [rdi+5920]
        mulx    rbx, rax, qword ptr [r15-48]
        add     r9, rax
        vpaddq  ymm2, ymm2, ymm3
        adc     r12, rbx
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vpsubq  ymm1, ymm9, ymm6
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vpsubq  ymm1, ymm1, ymm7
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        mulx    r11, r8, qword ptr [r15-32]
        vpaddq  ymm1, ymm1, [rdi+4384]
        mulx    r12, r9, qword ptr [r15-24]
        mulx    r13, r10, qword ptr [r15-16]
        vpaddq  ymm3, ymm8, [rdi+4704]
        mov     rdx, qword ptr [r14-24]
        mulx    rbx, rax, qword ptr [r15-32]
        add     r9, rax
        vpsubq  ymm3, ymm3, [rdi+4448]
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-24]
        add     r10, rax
        vpsubq  ymm3, ymm3, [rdi+4512]
        adc     r13, rbx
        add     rdx, rdx
        vpermq  ymm3, ymm3, 0xd2
        mulx    rbx, rax, qword ptr [r15-16]
        add     r8, rax
        adc     r11, rbx
        vpsllvq ymm3, ymm3, [rdi+5920]
        mov     rdx, qword ptr [r14-16]
        mulx    rbx, rax, qword ptr [r15-32]
        add     r10, rax
        vpaddq  ymm1, ymm1, ymm3
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-24]
        vpsubq  ymm3, ymm11, ymm7
        add     r8, rax
        adc     r11, rbx
        vpsubq  ymm3, ymm3, ymm8
        mulx    rbx, rax, qword ptr [r15-16]
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm3, ymm3, [rdi+4640]
        mov     qword ptr [rsi+0], r8
        mov     qword ptr [rsi+32], r11
        mov     qword ptr [rsi+8], r9
        vpsubq  ymm3, ymm3, [rdi+4384]
        mov     qword ptr [rsi+40], r12
        mov     qword ptr [rsi+16], r10
        vpsubq  ymm3, ymm3, [rdi+4512]
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        mulx    r11, r8, qword ptr [r15+0]
        vpaddq  ymm3, ymm3, [rdi+4448]
        mulx    r12, r9, qword ptr [r15+8]
        mulx    r13, r10, qword ptr [r15+16]
        mov     rdx, qword ptr [r14+8]
        vpermq  ymm3, ymm3, 0xd2
        mulx    rbx, rax, qword ptr [r15+0]
        add     r9, rax
        adc     r12, rbx
        vpsllvq ymm3, ymm3, [rdi+5920]
        mulx    rbx, rax, qword ptr [r15+8]
        add     r10, rax
        vpaddq  ymm0, ymm6, ymm3
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+16]
        vpaddq  ymm0, ymm0, [rdi+6048]
        add     r8, rax
        adc     r11, rbx
        mov     rdx, qword ptr [r14+16]
        vpaddq  ymm1, ymm1, [rdi+6080]
        mulx    rbx, rax, qword ptr [r15+0]
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm2, ymm2, [rdi+6112]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+8]
        vpsrlq  ymm3, ymm0, 58
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+16]
        vpand   ymm0, ymm0, [rdi+5888]
        add     r9, rax
        adc     r12, rbx
        mov     qword ptr [rsi+64], r8
        vpsrlq  ymm4, ymm1, 58
        mov     qword ptr [rsi+96], r11
        mov     qword ptr [rsi+72], r9
        vpand   ymm1, ymm1, [rdi+5888]
        mov     qword ptr [rsi+104], r12
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vpsrlq  ymm5, ymm2, 58
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        mulx    r11, r8, qword ptr [r15+32]
        vpand   ymm2, ymm2, [rdi+5888]
        mulx    r12, r9, qword ptr [r15+40]
        mulx    r13, r10, qword ptr [r15+48]
        mov     rdx, qword ptr [r14+40]
        vpaddq  ymm1, ymm1, ymm3
        mulx    rbx, rax, qword ptr [r15+32]
        add     r9, rax
        vpaddq  ymm2, ymm2, ymm4
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+40]
        add     r10, rax
        vpermq  ymm5, ymm5, 0xd2
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+48]
        vpsllvq ymm5, ymm5, [rdi+5920]
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm0, ymm0, ymm5
        mov     rdx, qword ptr [r14+48]
        mulx    rbx, rax, qword ptr [r15+32]
        add     r10, rax
        vmovdqu [rdi+1152], ymm0
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+40]
        vmovdqu [rdi+1184], ymm1
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+48]
        vmovdqu [rdi+1216], ymm2
        add     r9, rax
        adc     r12, rbx
        vmovdqu ymm3, [rdi+480]
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        vpsllq  ymm3, ymm3, 3
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vmovdqu ymm4, [rdi+512]
        mov     rdx, qword ptr [r14+64]
        mulx    r11, r8, qword ptr [r15+64]
        mulx    r12, r9, qword ptr [r15+72]
        vpsllq  ymm4, ymm4, 3
        mulx    r13, r10, qword ptr [r15+80]
        mov     rdx, qword ptr [r14+72]
        vmovdqu ymm5, [rdi+544]
        mulx    rbx, rax, qword ptr [r15+64]
        add     r9, rax
        adc     r12, rbx
        vpsllq  ymm5, ymm5, 3
        mulx    rbx, rax, qword ptr [r15+72]
        add     r10, rax
        adc     r13, rbx
        vmovdqu [rdi+3776], ymm3
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+80]
        vmovdqu [rdi+3808], ymm4
        add     r8, rax
        adc     r11, rbx
        mov     rdx, qword ptr [r14+80]
        vmovdqu [rdi+3840], ymm5
        mulx    rbx, rax, qword ptr [r15+64]
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm6, ymm3, ymm4
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+72]
        add     r8, rax
        vmovdqu [rdi+3872], ymm6
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+80]
        vpaddq  ymm6, ymm3, ymm5
        add     r9, rax
        adc     r12, rbx
        mov     qword ptr [rsi-64], r8
        vmovdqu [rdi+3904], ymm6
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vpaddq  ymm6, ymm4, ymm5
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+3936], ymm6
        lea     r14, [rdi+3872]
        lea     r15, [rdi+3488]
        lea     rsi, [rdi+5248]
        vmovdqu ymm6, [rdi+4736]
        mov     rdx, qword ptr [r14-96]
        mulx    r11, r8, qword ptr [r15-96]
        vpsrlq  ymm6, ymm6, 6
        mulx    r12, r9, qword ptr [r15-88]
        mulx    r13, r10, qword ptr [r15-80]
        vmovdqu ymm7, [rdi+4800]
        mov     rdx, qword ptr [r14-88]
        mulx    rbx, rax, qword ptr [r15-96]
        add     r9, rax
        vpsrlq  ymm7, ymm7, 6
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-88]
        vmovdqu ymm8, [rdi+4864]
        add     r10, rax
        adc     r13, rbx
        vpsrlq  ymm8, ymm8, 6
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-80]
        vmovdqu ymm9, [rdi+4928]
        add     r8, rax
        adc     r11, rbx
        mov     rdx, qword ptr [r14-80]
        vpsrlq  ymm9, ymm9, 6
        mulx    rbx, rax, qword ptr [r15-96]
        add     r10, rax
        vmovdqu ymm10, [rdi+4992]
        adc     r13, rbx
        add     rdx, rdx
        vpsrlq  ymm10, ymm10, 6
        mulx    rbx, rax, qword ptr [r15-88]
        add     r8, rax
        vmovdqu ymm11, [rdi+5056]
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-80]
        add     r9, rax
        vpsrlq  ymm11, ymm11, 6
        adc     r12, rbx
        mov     qword ptr [rsi-128], r8
        vpsubq  ymm2, ymm10, ymm6
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        vpsubq  ymm2, ymm2, ymm8
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        vpaddq  ymm2, ymm2, ymm7
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14-64]
        mulx    r11, r8, qword ptr [r15-64]
        vpaddq  ymm2, ymm2, [rdi+4960]
        mulx    r12, r9, qword ptr [r15-56]
        mulx    r13, r10, qword ptr [r15-48]
        vpsubq  ymm2, ymm2, [rdi+4768]
        mov     rdx, qword ptr [r14-56]
        mulx    rbx, rax, qword ptr [r15-64]
        vpsubq  ymm2, ymm2, [rdi+4832]
        add     r9, rax
        adc     r12, rbx
        vmovdqu ymm3, [rdi+4896]
        mulx    rbx, rax, qword ptr [r15-56]
        add     r10, rax
        adc     r13, rbx
        vpermq  ymm3, ymm3, 0xd2
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-48]
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm2, ymm2, ymm3
        mov     rdx, qword ptr [r14-48]
        mulx    rbx, rax, qword ptr [r15-64]
        vpsubq  ymm1, ymm9, ymm6
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpsubq  ymm1, ymm1, ymm7
        mulx    rbx, rax, qword ptr [r15-56]
        add     r8, rax
        vpaddq  ymm1, ymm1, [rdi+4768]
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-48]
        vpaddq  ymm3, ymm8, [rdi+5088]
        add     r9, rax
        adc     r12, rbx
        vpsubq  ymm3, ymm3, [rdi+4832]
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        vpsubq  ymm3, ymm3, [rdi+4896]
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vpermq  ymm3, ymm3, 0xd2
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        vpsllvq ymm3, ymm3, [rdi+5920]
        mulx    r11, r8, qword ptr [r15-32]
        mulx    r12, r9, qword ptr [r15-24]
        vpaddq  ymm1, ymm1, ymm3
        mulx    r13, r10, qword ptr [r15-16]
        mov     rdx, qword ptr [r14-24]
        mulx    rbx, rax, qword ptr [r15-32]
        vpsubq  ymm3, ymm11, ymm7
        add     r9, rax
        adc     r12, rbx
        vpsubq  ymm3, ymm3, ymm8
        mulx    rbx, rax, qword ptr [r15-24]
        add     r10, rax
        vpaddq  ymm3, ymm3, [rdi+5024]
        adc     r13, rbx
        add     rdx, rdx
        vpsubq  ymm3, ymm3, [rdi+4768]
        mulx    rbx, rax, qword ptr [r15-16]
        add     r8, rax
        adc     r11, rbx
        vpsubq  ymm3, ymm3, [rdi+4896]
        mov     rdx, qword ptr [r14-16]
        mulx    rbx, rax, qword ptr [r15-32]
        vpaddq  ymm3, ymm3, [rdi+4832]
        add     r10, rax
        adc     r13, rbx
        vpermq  ymm3, ymm3, 0xd2
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-24]
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-16]
        vpaddq  ymm0, ymm6, ymm3
        add     r9, rax
        adc     r12, rbx
        vmovdqu ymm3, [rdi+96]
        mov     qword ptr [rsi+0], r8
        mov     qword ptr [rsi+32], r11
        vpsllq  ymm3, ymm3, 1
        mov     qword ptr [rsi+8], r9
        mov     qword ptr [rsi+40], r12
        vpaddq  ymm0, ymm0, ymm3
        mov     qword ptr [rsi+16], r10
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        vmovdqu ymm3, [rdi+128]
        mulx    r11, r8, qword ptr [r15+0]
        mulx    r12, r9, qword ptr [r15+8]
        vpsllq  ymm3, ymm3, 1
        mulx    r13, r10, qword ptr [r15+16]
        mov     rdx, qword ptr [r14+8]
        vpaddq  ymm1, ymm1, ymm3
        mulx    rbx, rax, qword ptr [r15+0]
        add     r9, rax
        vmovdqu ymm3, [rdi+160]
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+8]
        add     r10, rax
        vpsllq  ymm3, ymm3, 1
        adc     r13, rbx
        add     rdx, rdx
        vpaddq  ymm2, ymm2, ymm3
        mulx    rbx, rax, qword ptr [r15+16]
        add     r8, rax
        vmovdqu ymm3, [rdi+1152]
        adc     r11, rbx
        mov     rdx, qword ptr [r14+16]
        vpsllq  ymm3, ymm3, 1
        mulx    rbx, rax, qword ptr [r15+0]
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm0, ymm0, ymm3
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+8]
        vmovdqu ymm3, [rdi+1184]
        add     r8, rax
        adc     r11, rbx
        vpsllq  ymm3, ymm3, 1
        mulx    rbx, rax, qword ptr [r15+16]
        add     r9, rax
        vpaddq  ymm1, ymm1, ymm3
        adc     r12, rbx
        mov     qword ptr [rsi+64], r8
        mov     qword ptr [rsi+96], r11
        vmovdqu ymm3, [rdi+1216]
        mov     qword ptr [rsi+72], r9
        mov     qword ptr [rsi+104], r12
        vpsllq  ymm3, ymm3, 1
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vpaddq  ymm2, ymm2, ymm3
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        vpaddq  ymm0, ymm0, [rdi+6048]
        mulx    r11, r8, qword ptr [r15+32]
        mulx    r12, r9, qword ptr [r15+40]
        mulx    r13, r10, qword ptr [r15+48]
        vpaddq  ymm1, ymm1, [rdi+6080]
        mov     rdx, qword ptr [r14+40]
        mulx    rbx, rax, qword ptr [r15+32]
        vpaddq  ymm2, ymm2, [rdi+6112]
        add     r9, rax
        adc     r12, rbx
        vpsrlq  ymm3, ymm0, 58
        mulx    rbx, rax, qword ptr [r15+40]
        add     r10, rax
        vpand   ymm0, ymm0, [rdi+5888]
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+48]
        vpsrlq  ymm4, ymm1, 58
        add     r8, rax
        adc     r11, rbx
        vpand   ymm1, ymm1, [rdi+5888]
        mov     rdx, qword ptr [r14+48]
        mulx    rbx, rax, qword ptr [r15+32]
        vpsrlq  ymm5, ymm2, 58
        add     r10, rax
        adc     r13, rbx
        vpand   ymm2, ymm2, [rdi+5888]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+40]
        add     r8, rax
        vpaddq  ymm1, ymm1, ymm3
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+48]
        vpaddq  ymm2, ymm2, ymm4
        add     r9, rax
        adc     r12, rbx
        vpermq  ymm5, ymm5, 0xd2
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vpsllvq ymm5, ymm5, [rdi+5920]
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        vpaddq  ymm0, ymm0, ymm5
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14+64]
        vmovdqu [rdi+384], ymm0
        mulx    r11, r8, qword ptr [r15+64]
        mulx    r12, r9, qword ptr [r15+72]
        vmovdqu [rdi+416], ymm1
        mulx    r13, r10, qword ptr [r15+80]
        mov     rdx, qword ptr [r14+72]
        vmovdqu [rdi+448], ymm2
        mulx    rbx, rax, qword ptr [r15+64]
        add     r9, rax
        adc     r12, rbx
        vpsllq  ymm3, ymm0, 3
        mulx    rbx, rax, qword ptr [r15+72]
        add     r10, rax
        vpsllq  ymm4, ymm1, 3
        adc     r13, rbx
        add     rdx, rdx
        vpsllq  ymm5, ymm2, 3
        mulx    rbx, rax, qword ptr [r15+80]
        add     r8, rax
        vmovdqu [rdi+3968], ymm3
        adc     r11, rbx
        mov     rdx, qword ptr [r14+80]
        mulx    rbx, rax, qword ptr [r15+64]
        vmovdqu [rdi+4000], ymm4
        add     r10, rax
        adc     r13, rbx
        vmovdqu [rdi+4032], ymm5
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+72]
        vpaddq  ymm6, ymm3, ymm4
        add     r8, rax
        adc     r11, rbx
        vmovdqu [rdi+4064], ymm6
        mulx    rbx, rax, qword ptr [r15+80]
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm6, ymm3, ymm5
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vmovdqu [rdi+4096], ymm6
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vpaddq  ymm6, ymm4, ymm5
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+4128], ymm6
        lea     r14, [rdi+4064]
        lea     rsi, [rdi+5632]
        vmovdqu ymm0, [rdi+384]
        mov     rdx, qword ptr [r14-96]
        mov     rcx, qword ptr [r14-88]
        vmovdqu ymm1, [rdi+416]
        add     rcx, rcx
        vmovdqu ymm2, [rdi+448]
        mov     r15, qword ptr [r14-80]
        add     r15, r15
        vpaddq  ymm0, ymm0, [rdi]
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpaddq  ymm1, ymm1, [rdi+32]
        mulx    r13, r10, r15
        vpaddq  ymm2, ymm2, [rdi+64]
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vpaddq  ymm0, ymm0, [rdi+6144]
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm1, ymm1, [rdi+6176]
        mulx    rbx, rax, qword ptr [r14-80]
        vpaddq  ymm2, ymm2, [rdi+6208]
        add     r9, rax
        adc     r12, rbx
        vpsrlq  ymm3, ymm0, 58
        mov     rdx, qword ptr [r14-88]
        mulx    rbx, rax, rdx
        vpand   ymm0, ymm0, [rdi+5888]
        add     r10, rax
        vpsrlq  ymm4, ymm1, 58
        adc     r13, rbx
        mov     qword ptr [rsi-128], r8
        vpand   ymm1, ymm1, [rdi+5888]
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        vpsrlq  ymm5, ymm2, 58
        mov     qword ptr [rsi-88], r12
        vpand   ymm2, ymm2, [rdi+5888]
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vpaddq  ymm1, ymm1, ymm3
        mov     rdx, qword ptr [r14-64]
        mov     rcx, qword ptr [r14-56]
        vpaddq  ymm2, ymm2, ymm4
        add     rcx, rcx
        vpermq  ymm5, ymm5, 0xd2
        mov     r15, qword ptr [r14-48]
        add     r15, r15
        vpsllvq ymm5, ymm5, [rdi+5920]
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpaddq  ymm0, ymm0, ymm5
        mulx    r13, r10, r15
        vmovdqu [rdi+1248], ymm0
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vmovdqu [rdi+1280], ymm1
        add     r8, rax
        adc     r11, rbx
        vmovdqu [rdi+1312], ymm2
        mulx    rbx, rax, qword ptr [r14-48]
        vpsllq  ymm3, ymm0, 3
        add     r9, rax
        adc     r12, rbx
        vpsllq  ymm4, ymm1, 3
        mov     rdx, qword ptr [r14-56]
        mulx    rbx, rax, rdx
        vpsllq  ymm5, ymm2, 3
        add     r10, rax
        vmovdqu [rdi+4160], ymm3
        adc     r13, rbx
        mov     qword ptr [rsi-64], r8
        vmovdqu [rdi+4192], ymm4
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        vmovdqu [rdi+4224], ymm5
        mov     qword ptr [rsi-24], r12
        vpaddq  ymm6, ymm3, ymm4
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+4256], ymm6
        mov     rdx, qword ptr [r14-32]
        mov     rcx, qword ptr [r14-24]
        vpaddq  ymm6, ymm3, ymm5
        add     rcx, rcx
        vmovdqu [rdi+4288], ymm6
        mov     r15, qword ptr [r14-16]
        add     r15, r15
        vpaddq  ymm6, ymm4, ymm5
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vmovdqu [rdi+4320], ymm6
        mulx    r13, r10, r15
        vmovdqu ymm6, [rdi+5120]
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vpsrlq  ymm6, ymm6, 6
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm7, [rdi+5184]
        mulx    rbx, rax, qword ptr [r14-16]
        vpsrlq  ymm7, ymm7, 6
        add     r9, rax
        adc     r12, rbx
        vmovdqu ymm8, [rdi+5248]
        mov     rdx, qword ptr [r14-24]
        mulx    rbx, rax, rdx
        vpsrlq  ymm8, ymm8, 6
        add     r10, rax
        vmovdqu ymm9, [rdi+5312]
        adc     r13, rbx
        mov     qword ptr [rsi+0], r8
        vpsrlq  ymm9, ymm9, 6
        mov     qword ptr [rsi+32], r11
        mov     qword ptr [rsi+8], r9
        vmovdqu ymm10, [rdi+5376]
        mov     qword ptr [rsi+40], r12
        vpsrlq  ymm10, ymm10, 6
        mov     qword ptr [rsi+16], r10
        mov     qword ptr [rsi+48], r13
        vmovdqu ymm11, [rdi+5440]
        mov     rdx, qword ptr [r14+0]
        mov     rcx, qword ptr [r14+8]
        vpsrlq  ymm11, ymm11, 6
        add     rcx, rcx
        vpsubq  ymm2, ymm10, ymm6
        mov     r15, qword ptr [r14+16]
        add     r15, r15
        vpsubq  ymm2, ymm2, ymm8
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpaddq  ymm2, ymm2, ymm7
        mulx    r13, r10, r15
        vpaddq  ymm2, ymm2, [rdi+5344]
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vpsubq  ymm2, ymm2, [rdi+5152]
        add     r8, rax
        adc     r11, rbx
        vpsubq  ymm2, ymm2, [rdi+5216]
        mulx    rbx, rax, qword ptr [r14+16]
        vmovdqu ymm3, [rdi+5280]
        add     r9, rax
        adc     r12, rbx
        vpermq  ymm3, ymm3, 0xd2
        mov     rdx, qword ptr [r14+8]
        mulx    rbx, rax, rdx
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     r10, rax
        vpaddq  ymm2, ymm2, ymm3
        adc     r13, rbx
        mov     qword ptr [rsi+64], r8
        vpsubq  ymm1, ymm9, ymm6
        mov     qword ptr [rsi+96], r11
        mov     qword ptr [rsi+72], r9
        vpsubq  ymm1, ymm1, ymm7
        mov     qword ptr [rsi+104], r12
        vpaddq  ymm1, ymm1, [rdi+5152]
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vpaddq  ymm3, ymm8, [rdi+5472]
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        vpsubq  ymm3, ymm3, [rdi+5216]
        mov     rcx, qword ptr [r14+40]
        vpsubq  ymm3, ymm3, [rdi+5280]
        add     rcx, rcx
        mov     r15, qword ptr [r14+48]
        vpermq  ymm3, ymm3, 0xd2
        add     r15, r15
        mulx    r11, r8, rdx
        vpsllvq ymm3, ymm3, [rdi+5920]
        mulx    r12, r9, rcx
        vpaddq  ymm1, ymm1, ymm3
        mulx    r13, r10, r15
        mov     rdx, r15
        vpsubq  ymm3, ymm11, ymm7
        mulx    rbx, rax, rcx
        add     r8, rax
        vpsubq  ymm3, ymm3, ymm8
        adc     r11, rbx
        vpaddq  ymm3, ymm3, [rdi+5408]
        mulx    rbx, rax, qword ptr [r14+48]
        add     r9, rax
        vpsubq  ymm3, ymm3, [rdi+5152]
        adc     r12, rbx
        mov     rdx, qword ptr [r14+40]
        vpsubq  ymm3, ymm3, [rdi+5280]
        mulx    rbx, rax, rdx
        vpaddq  ymm3, ymm3, [rdi+5216]
        add     r10, rax
        adc     r13, rbx
        vpermq  ymm3, ymm3, 0xd2
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vpsllvq ymm3, ymm3, [rdi+5920]
        mov     qword ptr [rsi-120], r9
        vpaddq  ymm0, ymm6, ymm3
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        vpaddq  ymm0, ymm0, [rdi+6048]
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14+64]
        vpaddq  ymm1, ymm1, [rdi+6080]
        mov     rcx, qword ptr [r14+72]
        vpaddq  ymm2, ymm2, [rdi+6112]
        add     rcx, rcx
        mov     r15, qword ptr [r14+80]
        vpsrlq  ymm3, ymm0, 58
        add     r15, r15
        mulx    r11, r8, rdx
        vpand   ymm0, ymm0, [rdi+5888]
        mulx    r12, r9, rcx
        vpsrlq  ymm4, ymm1, 58
        mulx    r13, r10, r15
        mov     rdx, r15
        vpand   ymm1, ymm1, [rdi+5888]
        mulx    rbx, rax, rcx
        add     r8, rax
        vpsrlq  ymm5, ymm2, 58
        adc     r11, rbx
        vpand   ymm2, ymm2, [rdi+5888]
        mulx    rbx, rax, qword ptr [r14+80]
        add     r9, rax
        vpaddq  ymm1, ymm1, ymm3
        adc     r12, rbx
        mov     rdx, qword ptr [r14+72]
        vpaddq  ymm2, ymm2, ymm4
        mulx    rbx, rax, rdx
        vpermq  ymm5, ymm5, 0xd2
        add     r10, rax
        adc     r13, rbx
        vpsllvq ymm5, ymm5, [rdi+5920]
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vpaddq  ymm0, ymm0, ymm5
        mov     qword ptr [rsi-56], r9
        vmovdqu [rdi+480], ymm0
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vmovdqu [rdi+512], ymm1
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+544], ymm2
        lea     r14, [rdi+4256]
        lea     rsi, [rdi+4480]
        mov     rdx, qword ptr [r14-96]
        vmovdqu ymm6, [rdi+5504]
        mov     rcx, qword ptr [r14-88]
        add     rcx, rcx
        mov     r15, qword ptr [r14-80]
        vpsrlq  ymm6, ymm6, 6
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vmovdqu ymm7, [rdi+5568]
        mulx    r13, r10, r15
        mov     rdx, r15
        vpsrlq  ymm7, ymm7, 6
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm8, [rdi+5632]
        mulx    rbx, rax, qword ptr [r14-80]
        add     r9, rax
        adc     r12, rbx
        vpsrlq  ymm8, ymm8, 6
        mov     rdx, qword ptr [r14-88]
        mulx    rbx, rax, rdx
        vmovdqu ymm9, [rdi+5696]
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi-128], r8
        vpsrlq  ymm9, ymm9, 6
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        vmovdqu ymm10, [rdi+5760]
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vpsrlq  ymm10, ymm10, 6
        mov     rdx, qword ptr [r14-64]
        mov     rcx, qword ptr [r14-56]
        add     rcx, rcx
        vmovdqu ymm11, [rdi+5824]
        mov     r15, qword ptr [r14-48]
        add     r15, r15
        mulx    r11, r8, rdx
        vpsrlq  ymm11, ymm11, 6
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vpsubq  ymm2, ymm10, ymm6
        mov     rdx, r15
        mulx    rbx, rax, rcx
        add     r8, rax
        vpsubq  ymm2, ymm2, ymm8
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14-48]
        add     r9, rax
        vpaddq  ymm2, ymm2, ymm7
        adc     r12, rbx
        mov     rdx, qword ptr [r14-56]
        vpaddq  ymm2, ymm2, [rdi+5728]
        mulx    rbx, rax, rdx
        add     r10, rax
        adc     r13, rbx
        vpsubq  ymm2, ymm2, [rdi+5536]
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        vpsubq  ymm2, ymm2, [rdi+5600]
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vmovdqu ymm3, [rdi+5664]
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        mov     rcx, qword ptr [r14-24]
        vpermq  ymm3, ymm3, 0xd2
        add     rcx, rcx
        mov     r15, qword ptr [r14-16]
        add     r15, r15
        vpsllvq ymm3, ymm3, [rdi+5920]
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vpaddq  ymm2, ymm2, ymm3
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vpsubq  ymm1, ymm9, ymm6
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14-16]
        vpsubq  ymm1, ymm1, ymm7
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14-24]
        vpaddq  ymm1, ymm1, [rdi+5536]
        mulx    rbx, rax, rdx
        add     r10, rax
        vpaddq  ymm3, ymm8, [rdi+5856]
        adc     r13, rbx
        mov     qword ptr [rsi+0], r8
        mov     qword ptr [rsi+32], r11
        vpsubq  ymm3, ymm3, [rdi+5600]
        mov     qword ptr [rsi+8], r9
        mov     qword ptr [rsi+40], r12
        mov     qword ptr [rsi+16], r10
        vpsubq  ymm3, ymm3, [rdi+5664]
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        vpermq  ymm3, ymm3, 0xd2
        mov     rcx, qword ptr [r14+8]
        add     rcx, rcx
        mov     r15, qword ptr [r14+16]
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpaddq  ymm1, ymm1, ymm3
        mulx    r13, r10, r15
        mov     rdx, r15
        vpsubq  ymm3, ymm11, ymm7
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        vpsubq  ymm3, ymm3, ymm8
        mulx    rbx, rax, qword ptr [r14+16]
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm3, ymm3, [rdi+5792]
        mov     rdx, qword ptr [r14+8]
        mulx    rbx, rax, rdx
        vpsubq  ymm3, ymm3, [rdi+5536]
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi+64], r8
        vpsubq  ymm3, ymm3, [rdi+5664]
        mov     qword ptr [rsi+96], r11
        mov     qword ptr [rsi+72], r9
        mov     qword ptr [rsi+104], r12
        vpaddq  ymm3, ymm3, [rdi+5600]
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vpermq  ymm3, ymm3, 0xd2
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        mov     rcx, qword ptr [r14+40]
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     rcx, rcx
        mov     r15, qword ptr [r14+48]
        add     r15, r15
        vpaddq  ymm0, ymm6, ymm3
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vpaddq  ymm0, ymm0, [rdi+6048]
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vpaddq  ymm1, ymm1, [rdi+6080]
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14+48]
        vpaddq  ymm2, ymm2, [rdi+6112]
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14+40]
        vpsrlq  ymm3, ymm0, 58
        mulx    rbx, rax, rdx
        add     r10, rax
        vpand   ymm0, ymm0, [rdi+5888]
        adc     r13, rbx
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vpsrlq  ymm4, ymm1, 58
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        vpand   ymm1, ymm1, [rdi+5888]
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14+64]
        vpsrlq  ymm5, ymm2, 58
        mov     rcx, qword ptr [r14+72]
        add     rcx, rcx
        mov     r15, qword ptr [r14+80]
        vpand   ymm2, ymm2, [rdi+5888]
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpaddq  ymm1, ymm1, ymm3
        mulx    r13, r10, r15
        mov     rdx, r15
        vpaddq  ymm2, ymm2, ymm4
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        vpermq  ymm5, ymm5, 0xd2
        mulx    rbx, rax, qword ptr [r14+80]
        add     r9, rax
        adc     r12, rbx
        vpsllvq ymm5, ymm5, [rdi+5920]
        mov     rdx, qword ptr [r14+72]
        mulx    rbx, rax, rdx
        vpaddq  ymm0, ymm0, ymm5
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi-64], r8
        vmovdqu [rdi+288], ymm0
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vmovdqu [rdi+320], ymm1
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+352], ymm2
        vmovdqu ymm6, [rdi+4352]
        vpsrlq  ymm6, ymm6, 6
        vmovdqu ymm7, [rdi+4416]
        vpsrlq  ymm7, ymm7, 6
        vmovdqu ymm8, [rdi+4480]
        vpsrlq  ymm8, ymm8, 6
        vmovdqu ymm9, [rdi+4544]
        vpsrlq  ymm9, ymm9, 6
        vmovdqu ymm10, [rdi+4608]
        vpsrlq  ymm10, ymm10, 6
        vmovdqu ymm11, [rdi+4672]
        vpsrlq  ymm11, ymm11, 6
        vpsubq  ymm2, ymm10, ymm6
        vpsubq  ymm2, ymm2, ymm8
        vpaddq  ymm2, ymm2, ymm7
        vpaddq  ymm2, ymm2, [rdi+4576]
        vpsubq  ymm2, ymm2, [rdi+4384]
        vpsubq  ymm2, ymm2, [rdi+4448]
        vmovdqu ymm3, [rdi+4512]
        vpermq  ymm3, ymm3, 0xd2
        vpsllvq ymm3, ymm3, [rdi+5920]
        vpaddq  ymm2, ymm2, ymm3
        vpsubq  ymm1, ymm9, ymm6
        vpsubq  ymm1, ymm1, ymm7
        vpaddq  ymm1, ymm1, [rdi+4384]
        vpaddq  ymm3, ymm8, [rdi+4704]
        vpsubq  ymm3, ymm3, [rdi+4448]
        vpsubq  ymm3, ymm3, [rdi+4512]
        vpermq  ymm3, ymm3, 0xd2
        vpsllvq ymm3, ymm3, [rdi+5920]
        vpaddq  ymm1, ymm1, ymm3
        vpsubq  ymm3, ymm11, ymm7
        vpsubq  ymm3, ymm3, ymm8
        vpaddq  ymm3, ymm3, [rdi+4640]
        vpsubq  ymm3, ymm3, [rdi+4384]
        vpsubq  ymm3, ymm3, [rdi+4512]
        vpaddq  ymm3, ymm3, [rdi+4448]
        vpermq  ymm3, ymm3, 0xd2
        vpsllvq ymm3, ymm3, [rdi+5920]
        vpaddq  ymm0, ymm6, ymm3
        vmovdqu ymm3, [rdi+1152]
        vpsllq  ymm3, ymm3, 1
        vpsubq  ymm0, ymm0, ymm3
        vmovdqu ymm3, [rdi+1184]
        vpsllq  ymm3, ymm3, 1
        vpsubq  ymm1, ymm1, ymm3
        vmovdqu ymm3, [rdi+1216]
        vpsllq  ymm3, ymm3, 1
        vpsubq  ymm2, ymm2, ymm3
        vpsubq  ymm0, ymm0, [rdi+96]
        vpsubq  ymm1, ymm1, [rdi+128]
        vpsubq  ymm2, ymm2, [rdi+160]
        vpsubq  ymm0, ymm0, [rdi+288]
        vpsubq  ymm1, ymm1, [rdi+320]
        vpsubq  ymm2, ymm2, [rdi+352]
        vpaddq  ymm0, ymm0, [rdi+6240]
        vpaddq  ymm1, ymm1, [rdi+6272]
        vpaddq  ymm2, ymm2, [rdi+6304]
        vpsrlq  ymm3, ymm0, 58
        vpand   ymm0, ymm0, [rdi+5888]
        vpsrlq  ymm4, ymm1, 58
        vpand   ymm1, ymm1, [rdi+5888]
        vpsrlq  ymm5, ymm2, 58
        vpand   ymm2, ymm2, [rdi+5888]
        vpaddq  ymm1, ymm1, ymm3
        vpaddq  ymm2, ymm2, ymm4
        vpermq  ymm5, ymm5, 0xd2
        vpsllvq ymm5, ymm5, [rdi+5920]
        vpaddq  ymm0, ymm0, ymm5
        vmovdqu [rdi], ymm0
        vmovdqu [rdi+32], ymm1
        vmovdqu [rdi+64], ymm2
        vpsllq  ymm3, ymm0, 3
        vpsllq  ymm4, ymm1, 3
        vpsllq  ymm5, ymm2, 3
        vmovdqu [rdi+2816], ymm3
        vmovdqu [rdi+2848], ymm4
        vmovdqu [rdi+2880], ymm5
        vpaddq  ymm6, ymm3, ymm4
        vmovdqu [rdi+2912], ymm6
        vpaddq  ymm6, ymm3, ymm5
        vmovdqu [rdi+2944], ymm6
        vpaddq  ymm6, ymm4, ymm5
        vmovdqu [rdi+2976], ymm6
        lea     r14, [rdi+2912]
        lea     rsi, [rdi+4864]
        mov     rdx, qword ptr [r14-96]
        mov     rcx, qword ptr [r14-88]
        add     rcx, rcx
        vmovdqu ymm0, [rdi+288]
        mov     r15, qword ptr [r14-80]
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vmovdqu ymm1, [rdi+320]
        mulx    r13, r10, r15
        mov     rdx, r15
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm2, [rdi+352]
        mulx    rbx, rax, qword ptr [r14-80]
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14-88]
        vpsllq  ymm0, ymm0, 3
        mulx    rbx, rax, rdx
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi-128], r8
        vpsllq  ymm1, ymm1, 3
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vpsllq  ymm2, ymm2, 3
        mov     rdx, qword ptr [r14-64]
        mov     rcx, qword ptr [r14-56]
        add     rcx, rcx
        mov     r15, qword ptr [r14-48]
        vpaddq  ymm0, ymm0, [rdi+6144]
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vpaddq  ymm1, ymm1, [rdi+6176]
        mov     rdx, r15
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14-48]
        vpaddq  ymm2, ymm2, [rdi+6208]
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14-56]
        mulx    rbx, rax, rdx
        vpsrlq  ymm3, ymm0, 58
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        vpand   ymm0, ymm0, [rdi+5888]
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        vpsrlq  ymm4, ymm1, 58
        mov     rcx, qword ptr [r14-24]
        add     rcx, rcx
        mov     r15, qword ptr [r14-16]
        add     r15, r15
        vpand   ymm1, ymm1, [rdi+5888]
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vpsrlq  ymm5, ymm2, 58
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14-16]
        add     r9, rax
        vpand   ymm2, ymm2, [rdi+5888]
        adc     r12, rbx
        mov     rdx, qword ptr [r14-24]
        mulx    rbx, rax, rdx
        add     r10, rax
        vpaddq  ymm1, ymm1, ymm3
        adc     r13, rbx
        mov     qword ptr [rsi+0], r8
        mov     qword ptr [rsi+32], r11
        mov     qword ptr [rsi+8], r9
        mov     qword ptr [rsi+40], r12
        vpaddq  ymm2, ymm2, ymm4
        mov     qword ptr [rsi+16], r10
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        mov     rcx, qword ptr [r14+8]
        vpermq  ymm5, ymm5, 0xd2
        add     rcx, rcx
        mov     r15, qword ptr [r14+16]
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpsllvq ymm5, ymm5, [rdi+5920]
        mulx    r13, r10, r15
        mov     rdx, r15
        mulx    rbx, rax, rcx
        add     r8, rax
        vpaddq  ymm0, ymm0, ymm5
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14+16]
        add     r9, rax
        adc     r12, rbx
        vmovdqu [rdi+1344], ymm0
        mov     rdx, qword ptr [r14+8]
        mulx    rbx, rax, rdx
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi+64], r8
        vmovdqu [rdi+1376], ymm1
        mov     qword ptr [rsi+96], r11
        mov     qword ptr [rsi+72], r9
        mov     qword ptr [rsi+104], r12
        mov     qword ptr [rsi+80], r10
        vmovdqu [rdi+1408], ymm2
        mov     qword ptr [rsi+112], r13
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        mov     rcx, qword ptr [r14+40]
        vpsllq  ymm3, ymm0, 3
        add     rcx, rcx
        mov     r15, qword ptr [r14+48]
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpsllq  ymm4, ymm1, 3
        mulx    r13, r10, r15
        mov     rdx, r15
        mulx    rbx, rax, rcx
        add     r8, rax
        vpsllq  ymm5, ymm2, 3
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14+48]
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14+40]
        vmovdqu [rdi+3008], ymm3
        mulx    rbx, rax, rdx
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi-128], r8
        vmovdqu [rdi+3040], ymm4
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        vmovdqu [rdi+3072], ymm5
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14+64]
        mov     rcx, qword ptr [r14+72]
        add     rcx, rcx
        mov     r15, qword ptr [r14+80]
        vpaddq  ymm6, ymm3, ymm4
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vmovdqu [rdi+3104], ymm6
        mov     rdx, r15
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm6, ymm3, ymm5
        mulx    rbx, rax, qword ptr [r14+80]
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14+72]
        mulx    rbx, rax, rdx
        vmovdqu [rdi+3136], ymm6
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vpaddq  ymm6, ymm4, ymm5
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+3168], ymm6
        lea     r14, [rdi+3104]
        lea     r15, [rdi+3680]
        lea     rsi, [rdi+5248]
        mov     rdx, qword ptr [r14-96]
        vmovdqu ymm6, [rdi+4736]
        mulx    r11, r8, qword ptr [r15-96]
        mulx    r12, r9, qword ptr [r15-88]
        mulx    r13, r10, qword ptr [r15-80]
        vpsrlq  ymm6, ymm6, 6
        mov     rdx, qword ptr [r14-88]
        mulx    rbx, rax, qword ptr [r15-96]
        add     r9, rax
        adc     r12, rbx
        vmovdqu ymm7, [rdi+4800]
        mulx    rbx, rax, qword ptr [r15-88]
        add     r10, rax
        adc     r13, rbx
        vpsrlq  ymm7, ymm7, 6
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-80]
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm8, [rdi+4864]
        mov     rdx, qword ptr [r14-80]
        mulx    rbx, rax, qword ptr [r15-96]
        add     r10, rax
        vpsrlq  ymm8, ymm8, 6
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-88]
        add     r8, rax
        vmovdqu ymm9, [rdi+4928]
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-80]
        add     r9, rax
        vpsrlq  ymm9, ymm9, 6
        adc     r12, rbx
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vmovdqu ymm10, [rdi+4992]
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vpsrlq  ymm10, ymm10, 6
        mov     rdx, qword ptr [r14-64]
        mulx    r11, r8, qword ptr [r15-64]
        mulx    r12, r9, qword ptr [r15-56]
        vmovdqu ymm11, [rdi+5056]
        mulx    r13, r10, qword ptr [r15-48]
        mov     rdx, qword ptr [r14-56]
        mulx    rbx, rax, qword ptr [r15-64]
        add     r9, rax
        vpsrlq  ymm11, ymm11, 6
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-56]
        add     r10, rax
        vpsubq  ymm2, ymm10, ymm6
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-48]
        add     r8, rax
        vpsubq  ymm2, ymm2, ymm8
        adc     r11, rbx
        mov     rdx, qword ptr [r14-48]
        mulx    rbx, rax, qword ptr [r15-64]
        vpaddq  ymm2, ymm2, ymm7
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-56]
        vpaddq  ymm2, ymm2, [rdi+4960]
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-48]
        vpsubq  ymm2, ymm2, [rdi+4768]
        add     r9, rax
        adc     r12, rbx
        mov     qword ptr [rsi-64], r8
        vpsubq  ymm2, ymm2, [rdi+4832]
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vmovdqu ymm3, [rdi+4896]
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        mulx    r11, r8, qword ptr [r15-32]
        vpermq  ymm3, ymm3, 0xd2
        mulx    r12, r9, qword ptr [r15-24]
        mulx    r13, r10, qword ptr [r15-16]
        mov     rdx, qword ptr [r14-24]
        mulx    rbx, rax, qword ptr [r15-32]
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     r9, rax
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-24]
        vpaddq  ymm2, ymm2, ymm3
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-16]
        vpsubq  ymm1, ymm9, ymm6
        add     r8, rax
        adc     r11, rbx
        mov     rdx, qword ptr [r14-16]
        vpsubq  ymm1, ymm1, ymm7
        mulx    rbx, rax, qword ptr [r15-32]
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm1, ymm1, [rdi+4768]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-24]
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm3, ymm8, [rdi+5088]
        mulx    rbx, rax, qword ptr [r15-16]
        add     r9, rax
        adc     r12, rbx
        vpsubq  ymm3, ymm3, [rdi+4832]
        mov     qword ptr [rsi+0], r8
        mov     qword ptr [rsi+32], r11
        mov     qword ptr [rsi+8], r9
        mov     qword ptr [rsi+40], r12
        vpsubq  ymm3, ymm3, [rdi+4896]
        mov     qword ptr [rsi+16], r10
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        vpermq  ymm3, ymm3, 0xd2
        mulx    r11, r8, qword ptr [r15+0]
        mulx    r12, r9, qword ptr [r15+8]
        mulx    r13, r10, qword ptr [r15+16]
        mov     rdx, qword ptr [r14+8]
        vpsllvq ymm3, ymm3, [rdi+5920]
        mulx    rbx, rax, qword ptr [r15+0]
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm1, ymm1, ymm3
        mulx    rbx, rax, qword ptr [r15+8]
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpsubq  ymm3, ymm11, ymm7
        mulx    rbx, rax, qword ptr [r15+16]
        add     r8, rax
        adc     r11, rbx
        vpsubq  ymm3, ymm3, ymm8
        mov     rdx, qword ptr [r14+16]
        mulx    rbx, rax, qword ptr [r15+0]
        add     r10, rax
        vpaddq  ymm3, ymm3, [rdi+5024]
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+8]
        add     r8, rax
        vpsubq  ymm3, ymm3, [rdi+4768]
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+16]
        add     r9, rax
        vpsubq  ymm3, ymm3, [rdi+4896]
        adc     r12, rbx
        mov     qword ptr [rsi+64], r8
        mov     qword ptr [rsi+96], r11
        mov     qword ptr [rsi+72], r9
        vpaddq  ymm3, ymm3, [rdi+4832]
        mov     qword ptr [rsi+104], r12
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vpermq  ymm3, ymm3, 0xd2
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        mulx    r11, r8, qword ptr [r15+32]
        mulx    r12, r9, qword ptr [r15+40]
        vpsllvq ymm3, ymm3, [rdi+5920]
        mulx    r13, r10, qword ptr [r15+48]
        mov     rdx, qword ptr [r14+40]
        mulx    rbx, rax, qword ptr [r15+32]
        vpaddq  ymm0, ymm6, ymm3
        add     r9, rax
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+40]
        vpaddq  ymm0, ymm0, [rdi+6048]
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+48]
        vpaddq  ymm1, ymm1, [rdi+6080]
        add     r8, rax
        adc     r11, rbx
        mov     rdx, qword ptr [r14+48]
        vpaddq  ymm2, ymm2, [rdi+6112]
        mulx    rbx, rax, qword ptr [r15+32]
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpsrlq  ymm3, ymm0, 58
        mulx    rbx, rax, qword ptr [r15+40]
        add     r8, rax
        adc     r11, rbx
        vpand   ymm0, ymm0, [rdi+5888]
        mulx    rbx, rax, qword ptr [r15+48]
        add     r9, rax
        adc     r12, rbx
        mov     qword ptr [rsi-128], r8
        vpsrlq  ymm4, ymm1, 58
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        vpand   ymm1, ymm1, [rdi+5888]
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14+64]
        mulx    r11, r8, qword ptr [r15+64]
        vpsrlq  ymm5, ymm2, 58
        mulx    r12, r9, qword ptr [r15+72]
        mulx    r13, r10, qword ptr [r15+80]
        mov     rdx, qword ptr [r14+72]
        vpand   ymm2, ymm2, [rdi+5888]
        mulx    rbx, rax, qword ptr [r15+64]
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm1, ymm1, ymm3
        mulx    rbx, rax, qword ptr [r15+72]
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpaddq  ymm2, ymm2, ymm4
        mulx    rbx, rax, qword ptr [r15+80]
        add     r8, rax
        adc     r11, rbx
        vpermq  ymm5, ymm5, 0xd2
        mov     rdx, qword ptr [r14+80]
        mulx    rbx, rax, qword ptr [r15+64]
        add     r10, rax
        adc     r13, rbx
        vpsllvq ymm5, ymm5, [rdi+5920]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+72]
        add     r8, rax
        vpaddq  ymm0, ymm0, ymm5
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+80]
        add     r9, rax
        adc     r12, rbx
        vmovdqu [rdi+96], ymm0
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        vmovdqu [rdi+128], ymm1
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+160], ymm2
        vmovdqu ymm6, [rdi+5120]
        vpsrlq  ymm6, ymm6, 6
        vmovdqu ymm7, [rdi+5184]
        vpsrlq  ymm7, ymm7, 6
        vmovdqu ymm8, [rdi+5248]
        vpsrlq  ymm8, ymm8, 6
        vmovdqu ymm9, [rdi+5312]
        vpsrlq  ymm9, ymm9, 6
        vmovdqu ymm10, [rdi+5376]
        vpsrlq  ymm10, ymm10, 6
        vmovdqu ymm11, [rdi+5440]
        vpsrlq  ymm11, ymm11, 6
        vpsubq  ymm2, ymm10, ymm6
        vpsubq  ymm2, ymm2, ymm8
        vpaddq  ymm2, ymm2, ymm7
        vpaddq  ymm2, ymm2, [rdi+5344]
        vpsubq  ymm2, ymm2, [rdi+5152]
        vpsubq  ymm2, ymm2, [rdi+5216]
        vmovdqu ymm3, [rdi+5280]
        vpermq  ymm3, ymm3, 0xd2
        vpsllvq ymm3, ymm3, [rdi+5920]
        vpaddq  ymm2, ymm2, ymm3
        vpsubq  ymm1, ymm9, ymm6
        vpsubq  ymm1, ymm1, ymm7
        vpaddq  ymm1, ymm1, [rdi+5152]
        vpaddq  ymm3, ymm8, [rdi+5472]
        vpsubq  ymm3, ymm3, [rdi+5216]
        vpsubq  ymm3, ymm3, [rdi+5280]
        vpermq  ymm3, ymm3, 0xd2
        vpsllvq ymm3, ymm3, [rdi+5920]
        vpaddq  ymm1, ymm1, ymm3
        vpsubq  ymm3, ymm11, ymm7
        vpsubq  ymm3, ymm3, ymm8
        vpaddq  ymm3, ymm3, [rdi+5408]
        vpsubq  ymm3, ymm3, [rdi+5152]
        vpsubq  ymm3, ymm3, [rdi+5280]
        vpaddq  ymm3, ymm3, [rdi+5216]
        vpermq  ymm3, ymm3, 0xd2
        vpsllvq ymm3, ymm3, [rdi+5920]
        vpaddq  ymm0, ymm6, ymm3
        vmovdqu ymm3, [rdi+96]
        vpsllq  ymm3, ymm3, 1
        vpsubq  ymm0, ymm0, ymm3
        vmovdqu ymm3, [rdi+128]
        vpsllq  ymm3, ymm3, 1
        vpsubq  ymm1, ymm1, ymm3
        vmovdqu ymm3, [rdi+160]
        vpsllq  ymm3, ymm3, 1
        vpsubq  ymm2, ymm2, ymm3
        vpaddq  ymm0, ymm0, [rdi+6336]
        vpaddq  ymm1, ymm1, [rdi+6368]
        vpaddq  ymm2, ymm2, [rdi+6400]
        vpsrlq  ymm3, ymm0, 58
        vpand   ymm0, ymm0, [rdi+5888]
        vpsrlq  ymm4, ymm1, 58
        vpand   ymm1, ymm1, [rdi+5888]
        vpsrlq  ymm5, ymm2, 58
        vpand   ymm2, ymm2, [rdi+5888]
        vpaddq  ymm1, ymm1, ymm3
        vpaddq  ymm2, ymm2, ymm4
        vpermq  ymm5, ymm5, 0xd2
        vpsllvq ymm5, ymm5, [rdi+5920]
        vpaddq  ymm0, ymm0, ymm5
        vmovdqu [rdi+192], ymm0
        vmovdqu [rdi+224], ymm1
        vmovdqu [rdi+256], ymm2
        mov     r14, 58
        lea     r15, [rbp+2032]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_hdbl)

// ****************************************************************************
// Local routine: the merged doubling and addition in H-form: R = -2Q from the state
// of Q, then R + T for the affine entry T = (x, y) at hb + 576, the state of R + T
// (12M + 7S, one halving) and its x at hb + 768; hybrid kernels, woven.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_hadd)

        .balign 64
Lp521_jscalarmul_hadd:
        CFI_START
        lea     rdi, [rbp+8639]
        and     rdi, -64
        vmovdqu ymm0, [rdi+384]
        vmovdqu ymm1, [rdi+416]
        vmovdqu ymm2, [rdi+448]
        vmovdqa ymm4, ymm0
        vpsllq  ymm3, ymm4, 1
        vpaddq  ymm0, ymm0, ymm3
        vmovdqa ymm4, ymm1
        vpsllq  ymm3, ymm4, 1
        vpaddq  ymm1, ymm1, ymm3
        vmovdqa ymm4, ymm2
        vpsllq  ymm3, ymm4, 1
        vpaddq  ymm2, ymm2, ymm3
        vpaddq  ymm0, ymm0, [rdi+6144]
        vpaddq  ymm1, ymm1, [rdi+6176]
        vpaddq  ymm2, ymm2, [rdi+6208]
        vpsrlq  ymm3, ymm0, 58
        vpand   ymm0, ymm0, [rdi+5888]
        vpsrlq  ymm4, ymm1, 58
        vpand   ymm1, ymm1, [rdi+5888]
        vpsrlq  ymm5, ymm2, 58
        vpand   ymm2, ymm2, [rdi+5888]
        vpaddq  ymm1, ymm1, ymm3
        vpaddq  ymm2, ymm2, ymm4
        vpermq  ymm5, ymm5, 0xd2
        vpsllvq ymm5, ymm5, [rdi+5920]
        vpaddq  ymm0, ymm0, ymm5
        vmovdqu [rdi+864], ymm0
        vmovdqu [rdi+896], ymm1
        vmovdqu [rdi+928], ymm2
        vpsllq  ymm3, ymm0, 4
        vpsllq  ymm4, ymm1, 4
        vpsllq  ymm5, ymm2, 4
        vmovdqu [rdi+2816], ymm3
        vmovdqu [rdi+2848], ymm4
        vmovdqu [rdi+2880], ymm5
        vpaddq  ymm6, ymm3, ymm4
        vmovdqu [rdi+2912], ymm6
        vpaddq  ymm6, ymm3, ymm5
        vmovdqu [rdi+2944], ymm6
        vpaddq  ymm6, ymm4, ymm5
        vmovdqu [rdi+2976], ymm6
        vmovdqu ymm3, [rdi+480]
        vpsllq  ymm3, ymm3, 3
        vmovdqu ymm4, [rdi+512]
        vpsllq  ymm4, ymm4, 3
        vmovdqu ymm5, [rdi+544]
        vpsllq  ymm5, ymm5, 3
        vmovdqu [rdi+3008], ymm3
        vmovdqu [rdi+3040], ymm4
        vmovdqu [rdi+3072], ymm5
        vpaddq  ymm6, ymm3, ymm4
        vmovdqu [rdi+3104], ymm6
        vpaddq  ymm6, ymm3, ymm5
        vmovdqu [rdi+3136], ymm6
        vpaddq  ymm6, ymm4, ymm5
        vmovdqu [rdi+3168], ymm6
        lea     r14, [rdi+3104]
        lea     r15, [rdi+2912]
        vmovdqu ymm3, [rdi+576]
        lea     rsi, [rdi+4480]
        mov     rdx, qword ptr [r14-96]
        vpsllq  ymm3, ymm3, 3
        mulx    r11, r8, qword ptr [r15-96]
        mulx    r12, r9, qword ptr [r15-88]
        vmovdqu ymm4, [rdi+608]
        mulx    r13, r10, qword ptr [r15-80]
        mov     rdx, qword ptr [r14-88]
        vpsllq  ymm4, ymm4, 3
        mulx    rbx, rax, qword ptr [r15-96]
        vmovdqu ymm5, [rdi+640]
        add     r9, rax
        adc     r12, rbx
        vpsllq  ymm5, ymm5, 3
        mulx    rbx, rax, qword ptr [r15-88]
        add     r10, rax
        vmovdqu [rdi+3200], ymm3
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu [rdi+3232], ymm4
        mulx    rbx, rax, qword ptr [r15-80]
        add     r8, rax
        vmovdqu [rdi+3264], ymm5
        adc     r11, rbx
        vpaddq  ymm6, ymm3, ymm4
        mov     rdx, qword ptr [r14-80]
        mulx    rbx, rax, qword ptr [r15-96]
        vmovdqu [rdi+3296], ymm6
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm6, ymm3, ymm5
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-88]
        vmovdqu [rdi+3328], ymm6
        add     r8, rax
        vpaddq  ymm6, ymm4, ymm5
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-80]
        vmovdqu [rdi+3360], ymm6
        add     r9, rax
        adc     r12, rbx
        vmovdqu ymm3, [rdi+672]
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vpsllq  ymm3, ymm3, 3
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        vmovdqu ymm4, [rdi+704]
        mov     qword ptr [rsi-112], r10
        vpsllq  ymm4, ymm4, 3
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14-64]
        vmovdqu ymm5, [rdi+736]
        mulx    r11, r8, qword ptr [r15-64]
        mulx    r12, r9, qword ptr [r15-56]
        vpsllq  ymm5, ymm5, 3
        mulx    r13, r10, qword ptr [r15-48]
        mov     rdx, qword ptr [r14-56]
        vmovdqu [rdi+3392], ymm3
        mulx    rbx, rax, qword ptr [r15-64]
        vmovdqu [rdi+3424], ymm4
        add     r9, rax
        adc     r12, rbx
        vmovdqu [rdi+3456], ymm5
        mulx    rbx, rax, qword ptr [r15-56]
        add     r10, rax
        vpaddq  ymm6, ymm3, ymm4
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu [rdi+3488], ymm6
        mulx    rbx, rax, qword ptr [r15-48]
        add     r8, rax
        vpaddq  ymm6, ymm3, ymm5
        adc     r11, rbx
        vmovdqu [rdi+3520], ymm6
        mov     rdx, qword ptr [r14-48]
        mulx    rbx, rax, qword ptr [r15-64]
        vpaddq  ymm6, ymm4, ymm5
        add     r10, rax
        adc     r13, rbx
        vmovdqu [rdi+3552], ymm6
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-56]
        vmovdqu ymm0, [rdi+96]
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm1, [rdi+128]
        mulx    rbx, rax, qword ptr [r15-48]
        vmovdqu ymm2, [rdi+160]
        add     r9, rax
        adc     r12, rbx
        vpsubq  ymm0, ymm0, [rdi+192]
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vpsubq  ymm1, ymm1, [rdi+224]
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vpsubq  ymm2, ymm2, [rdi+256]
        mov     qword ptr [rsi-48], r10
        vpaddq  ymm0, ymm0, [rdi+5952]
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        vpaddq  ymm1, ymm1, [rdi+5984]
        mulx    r11, r8, qword ptr [r15-32]
        mulx    r12, r9, qword ptr [r15-24]
        vpaddq  ymm2, ymm2, [rdi+6016]
        mulx    r13, r10, qword ptr [r15-16]
        mov     rdx, qword ptr [r14-24]
        vpsrlq  ymm3, ymm0, 58
        mulx    rbx, rax, qword ptr [r15-32]
        add     r9, rax
        vpand   ymm0, ymm0, [rdi+5888]
        adc     r12, rbx
        vpsrlq  ymm4, ymm1, 58
        mulx    rbx, rax, qword ptr [r15-24]
        add     r10, rax
        vpand   ymm1, ymm1, [rdi+5888]
        adc     r13, rbx
        add     rdx, rdx
        vpsrlq  ymm5, ymm2, 58
        mulx    rbx, rax, qword ptr [r15-16]
        add     r8, rax
        vpand   ymm2, ymm2, [rdi+5888]
        adc     r11, rbx
        vpaddq  ymm1, ymm1, ymm3
        mov     rdx, qword ptr [r14-16]
        mulx    rbx, rax, qword ptr [r15-32]
        vpaddq  ymm2, ymm2, ymm4
        add     r10, rax
        adc     r13, rbx
        vpermq  ymm5, ymm5, 0xd2
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-24]
        vpsllvq ymm5, ymm5, [rdi+5920]
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm0, ymm0, ymm5
        mulx    rbx, rax, qword ptr [r15-16]
        vmovdqu [rdi+960], ymm0
        add     r9, rax
        adc     r12, rbx
        vmovdqu [rdi+992], ymm1
        mov     qword ptr [rsi+0], r8
        mov     qword ptr [rsi+32], r11
        vmovdqu [rdi+1024], ymm2
        mov     qword ptr [rsi+8], r9
        mov     qword ptr [rsi+40], r12
        vpsllq  ymm3, ymm0, 3
        mov     qword ptr [rsi+16], r10
        vpsllq  ymm4, ymm1, 3
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        vpsllq  ymm5, ymm2, 3
        mulx    r11, r8, qword ptr [r15+0]
        mulx    r12, r9, qword ptr [r15+8]
        vmovdqu [rdi+3584], ymm3
        mulx    r13, r10, qword ptr [r15+16]
        mov     rdx, qword ptr [r14+8]
        vmovdqu [rdi+3616], ymm4
        mulx    rbx, rax, qword ptr [r15+0]
        add     r9, rax
        vmovdqu [rdi+3648], ymm5
        adc     r12, rbx
        vpaddq  ymm6, ymm3, ymm4
        mulx    rbx, rax, qword ptr [r15+8]
        add     r10, rax
        vmovdqu [rdi+3680], ymm6
        adc     r13, rbx
        add     rdx, rdx
        vpaddq  ymm6, ymm3, ymm5
        mulx    rbx, rax, qword ptr [r15+16]
        add     r8, rax
        vmovdqu [rdi+3712], ymm6
        adc     r11, rbx
        mov     rdx, qword ptr [r14+16]
        vpaddq  ymm6, ymm4, ymm5
        mulx    rbx, rax, qword ptr [r15+0]
        vmovdqu [rdi+3744], ymm6
        add     r10, rax
        adc     r13, rbx
        vmovdqu ymm3, [rdi+288]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+8]
        vpsllq  ymm3, ymm3, 3
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm4, [rdi+320]
        mulx    rbx, rax, qword ptr [r15+16]
        vpsllq  ymm4, ymm4, 3
        add     r9, rax
        adc     r12, rbx
        vmovdqu ymm5, [rdi+352]
        mov     qword ptr [rsi+64], r8
        mov     qword ptr [rsi+96], r11
        vpsllq  ymm5, ymm5, 3
        mov     qword ptr [rsi+72], r9
        mov     qword ptr [rsi+104], r12
        vmovdqu [rdi+3776], ymm3
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vmovdqu [rdi+3808], ymm4
        add     rsi, 256
        vmovdqu [rdi+3840], ymm5
        mov     rdx, qword ptr [r14+32]
        mulx    r11, r8, qword ptr [r15+32]
        vpaddq  ymm6, ymm3, ymm4
        mulx    r12, r9, qword ptr [r15+40]
        mulx    r13, r10, qword ptr [r15+48]
        vmovdqu [rdi+3872], ymm6
        mov     rdx, qword ptr [r14+40]
        mulx    rbx, rax, qword ptr [r15+32]
        vpaddq  ymm6, ymm3, ymm5
        add     r9, rax
        vmovdqu [rdi+3904], ymm6
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+40]
        vpaddq  ymm6, ymm4, ymm5
        add     r10, rax
        adc     r13, rbx
        vmovdqu [rdi+3936], ymm6
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+48]
        vmovdqu ymm3, [rdi+192]
        add     r8, rax
        adc     r11, rbx
        vpsllq  ymm3, ymm3, 3
        mov     rdx, qword ptr [r14+48]
        vmovdqu ymm4, [rdi+224]
        mulx    rbx, rax, qword ptr [r15+32]
        add     r10, rax
        vpsllq  ymm4, ymm4, 3
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu ymm5, [rdi+256]
        mulx    rbx, rax, qword ptr [r15+40]
        add     r8, rax
        vpsllq  ymm5, ymm5, 3
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+48]
        vmovdqu [rdi+3968], ymm3
        add     r9, rax
        vmovdqu [rdi+4000], ymm4
        adc     r12, rbx
        mov     qword ptr [rsi-128], r8
        vmovdqu [rdi+4032], ymm5
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        vpaddq  ymm6, ymm3, ymm4
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        vmovdqu [rdi+4064], ymm6
        mov     qword ptr [rsi-80], r13
        vpaddq  ymm6, ymm3, ymm5
        mov     rdx, qword ptr [r14+64]
        mulx    r11, r8, qword ptr [r15+64]
        vmovdqu [rdi+4096], ymm6
        mulx    r12, r9, qword ptr [r15+72]
        mulx    r13, r10, qword ptr [r15+80]
        vpaddq  ymm6, ymm4, ymm5
        mov     rdx, qword ptr [r14+72]
        mulx    rbx, rax, qword ptr [r15+64]
        vmovdqu [rdi+4128], ymm6
        add     r9, rax
        adc     r12, rbx
        vmovdqu ymm3, [rdi]
        mulx    rbx, rax, qword ptr [r15+72]
        vpsllq  ymm3, ymm3, 3
        add     r10, rax
        adc     r13, rbx
        vmovdqu ymm4, [rdi+32]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+80]
        vpsllq  ymm4, ymm4, 3
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm5, [rdi+64]
        mov     rdx, qword ptr [r14+80]
        vpsllq  ymm5, ymm5, 3
        mulx    rbx, rax, qword ptr [r15+64]
        add     r10, rax
        vmovdqu [rdi+4160], ymm3
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu [rdi+4192], ymm4
        mulx    rbx, rax, qword ptr [r15+72]
        add     r8, rax
        vmovdqu [rdi+4224], ymm5
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+80]
        vpaddq  ymm6, ymm3, ymm4
        add     r9, rax
        vmovdqu [rdi+4256], ymm6
        adc     r12, rbx
        mov     qword ptr [rsi-64], r8
        vpaddq  ymm6, ymm3, ymm5
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        vmovdqu [rdi+4288], ymm6
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vpaddq  ymm6, ymm4, ymm5
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+4320], ymm6
        lea     r14, [rdi+3872]
        lea     rsi, [rdi+4864]
        mov     rdx, qword ptr [r14-96]
        vmovdqu ymm6, [rdi+4352]
        mov     rcx, qword ptr [r14-88]
        add     rcx, rcx
        vpsrlq  ymm6, ymm6, 6
        mov     r15, qword ptr [r14-80]
        add     r15, r15
        vmovdqu ymm7, [rdi+4416]
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpsrlq  ymm7, ymm7, 6
        mulx    r13, r10, r15
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vmovdqu ymm8, [rdi+4480]
        add     r8, rax
        adc     r11, rbx
        vpsrlq  ymm8, ymm8, 6
        mulx    rbx, rax, qword ptr [r14-80]
        add     r9, rax
        vmovdqu ymm9, [rdi+4544]
        adc     r12, rbx
        mov     rdx, qword ptr [r14-88]
        vpsrlq  ymm9, ymm9, 6
        mulx    rbx, rax, rdx
        add     r10, rax
        vmovdqu ymm10, [rdi+4608]
        adc     r13, rbx
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vpsrlq  ymm10, ymm10, 6
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        vmovdqu ymm11, [rdi+4672]
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vpsrlq  ymm11, ymm11, 6
        mov     rdx, qword ptr [r14-64]
        mov     rcx, qword ptr [r14-56]
        vpsubq  ymm2, ymm10, ymm6
        add     rcx, rcx
        mov     r15, qword ptr [r14-48]
        add     r15, r15
        vpsubq  ymm2, ymm2, ymm8
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpaddq  ymm2, ymm2, ymm7
        mulx    r13, r10, r15
        mov     rdx, r15
        vpaddq  ymm2, ymm2, [rdi+4576]
        mulx    rbx, rax, rcx
        add     r8, rax
        vpsubq  ymm2, ymm2, [rdi+4384]
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14-48]
        vpsubq  ymm2, ymm2, [rdi+4448]
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14-56]
        vmovdqu ymm3, [rdi+4512]
        mulx    rbx, rax, rdx
        add     r10, rax
        vpermq  ymm3, ymm3, 0xd2
        adc     r13, rbx
        mov     qword ptr [rsi-64], r8
        vpsllvq ymm3, ymm3, [rdi+5920]
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        vpaddq  ymm2, ymm2, ymm3
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vpsubq  ymm1, ymm9, ymm6
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        mov     rcx, qword ptr [r14-24]
        vpsubq  ymm1, ymm1, ymm7
        add     rcx, rcx
        mov     r15, qword ptr [r14-16]
        vpaddq  ymm1, ymm1, [rdi+4384]
        add     r15, r15
        mulx    r11, r8, rdx
        vpaddq  ymm3, ymm8, [rdi+4704]
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vpsubq  ymm3, ymm3, [rdi+4448]
        mov     rdx, r15
        mulx    rbx, rax, rcx
        add     r8, rax
        vpsubq  ymm3, ymm3, [rdi+4512]
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14-16]
        vpermq  ymm3, ymm3, 0xd2
        add     r9, rax
        adc     r12, rbx
        vpsllvq ymm3, ymm3, [rdi+5920]
        mov     rdx, qword ptr [r14-24]
        mulx    rbx, rax, rdx
        vpaddq  ymm1, ymm1, ymm3
        add     r10, rax
        adc     r13, rbx
        vpsubq  ymm3, ymm11, ymm7
        mov     qword ptr [rsi+0], r8
        mov     qword ptr [rsi+32], r11
        mov     qword ptr [rsi+8], r9
        vpsubq  ymm3, ymm3, ymm8
        mov     qword ptr [rsi+40], r12
        mov     qword ptr [rsi+16], r10
        vpaddq  ymm3, ymm3, [rdi+4640]
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        vpsubq  ymm3, ymm3, [rdi+4384]
        mov     rcx, qword ptr [r14+8]
        add     rcx, rcx
        vpsubq  ymm3, ymm3, [rdi+4512]
        mov     r15, qword ptr [r14+16]
        add     r15, r15
        mulx    r11, r8, rdx
        vpaddq  ymm3, ymm3, [rdi+4448]
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vpermq  ymm3, ymm3, 0xd2
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm0, ymm6, ymm3
        mulx    rbx, rax, qword ptr [r14+16]
        add     r9, rax
        vpaddq  ymm0, ymm0, [rdi+6048]
        adc     r12, rbx
        mov     rdx, qword ptr [r14+8]
        mulx    rbx, rax, rdx
        vpaddq  ymm1, ymm1, [rdi+6080]
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm2, ymm2, [rdi+6112]
        mov     qword ptr [rsi+64], r8
        mov     qword ptr [rsi+96], r11
        vpsrlq  ymm3, ymm0, 58
        mov     qword ptr [rsi+72], r9
        mov     qword ptr [rsi+104], r12
        vpand   ymm0, ymm0, [rdi+5888]
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vpsrlq  ymm4, ymm1, 58
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        mov     rcx, qword ptr [r14+40]
        vpand   ymm1, ymm1, [rdi+5888]
        add     rcx, rcx
        mov     r15, qword ptr [r14+48]
        vpsrlq  ymm5, ymm2, 58
        add     r15, r15
        mulx    r11, r8, rdx
        vpand   ymm2, ymm2, [rdi+5888]
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vpaddq  ymm1, ymm1, ymm3
        mov     rdx, r15
        mulx    rbx, rax, rcx
        add     r8, rax
        vpaddq  ymm2, ymm2, ymm4
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14+48]
        vpermq  ymm5, ymm5, 0xd2
        add     r9, rax
        adc     r12, rbx
        vpsllvq ymm5, ymm5, [rdi+5920]
        mov     rdx, qword ptr [r14+40]
        mulx    rbx, rax, rdx
        vpaddq  ymm0, ymm0, ymm5
        add     r10, rax
        adc     r13, rbx
        vmovdqu [rdi+1056], ymm0
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        vmovdqu [rdi+1088], ymm1
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        vmovdqu [rdi+1120], ymm2
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14+64]
        vpsllq  ymm3, ymm0, 3
        mov     rcx, qword ptr [r14+72]
        add     rcx, rcx
        vpsllq  ymm4, ymm1, 3
        mov     r15, qword ptr [r14+80]
        add     r15, r15
        mulx    r11, r8, rdx
        vpsllq  ymm5, ymm2, 3
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vmovdqu [rdi+3008], ymm3
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vmovdqu [rdi+3040], ymm4
        add     r8, rax
        adc     r11, rbx
        vmovdqu [rdi+3072], ymm5
        mulx    rbx, rax, qword ptr [r14+80]
        add     r9, rax
        vpaddq  ymm6, ymm3, ymm4
        adc     r12, rbx
        mov     rdx, qword ptr [r14+72]
        mulx    rbx, rax, rdx
        vmovdqu [rdi+3104], ymm6
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm6, ymm3, ymm5
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vmovdqu [rdi+3136], ymm6
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vpaddq  ymm6, ymm4, ymm5
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+3168], ymm6
        lea     r14, [rdi+3104]
        lea     rsi, [rdi+5248]
        mov     rdx, qword ptr [r14-96]
        vmovdqu ymm6, [rdi+4736]
        mov     rcx, qword ptr [r14-88]
        add     rcx, rcx
        mov     r15, qword ptr [r14-80]
        vpsrlq  ymm6, ymm6, 6
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vmovdqu ymm7, [rdi+4800]
        mulx    r13, r10, r15
        mov     rdx, r15
        vpsrlq  ymm7, ymm7, 6
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm8, [rdi+4864]
        mulx    rbx, rax, qword ptr [r14-80]
        add     r9, rax
        adc     r12, rbx
        vpsrlq  ymm8, ymm8, 6
        mov     rdx, qword ptr [r14-88]
        mulx    rbx, rax, rdx
        vmovdqu ymm9, [rdi+4928]
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi-128], r8
        vpsrlq  ymm9, ymm9, 6
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        vmovdqu ymm10, [rdi+4992]
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vpsrlq  ymm10, ymm10, 6
        mov     rdx, qword ptr [r14-64]
        mov     rcx, qword ptr [r14-56]
        add     rcx, rcx
        vmovdqu ymm11, [rdi+5056]
        mov     r15, qword ptr [r14-48]
        add     r15, r15
        mulx    r11, r8, rdx
        vpsrlq  ymm11, ymm11, 6
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vpsubq  ymm2, ymm10, ymm6
        mov     rdx, r15
        mulx    rbx, rax, rcx
        add     r8, rax
        vpsubq  ymm2, ymm2, ymm8
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14-48]
        add     r9, rax
        vpaddq  ymm2, ymm2, ymm7
        adc     r12, rbx
        mov     rdx, qword ptr [r14-56]
        vpaddq  ymm2, ymm2, [rdi+4960]
        mulx    rbx, rax, rdx
        add     r10, rax
        adc     r13, rbx
        vpsubq  ymm2, ymm2, [rdi+4768]
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        vpsubq  ymm2, ymm2, [rdi+4832]
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vmovdqu ymm3, [rdi+4896]
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        mov     rcx, qword ptr [r14-24]
        vpermq  ymm3, ymm3, 0xd2
        add     rcx, rcx
        mov     r15, qword ptr [r14-16]
        add     r15, r15
        vpsllvq ymm3, ymm3, [rdi+5920]
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vpaddq  ymm2, ymm2, ymm3
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vpsubq  ymm1, ymm9, ymm6
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14-16]
        vpsubq  ymm1, ymm1, ymm7
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14-24]
        vpaddq  ymm1, ymm1, [rdi+4768]
        mulx    rbx, rax, rdx
        add     r10, rax
        vpaddq  ymm3, ymm8, [rdi+5088]
        adc     r13, rbx
        mov     qword ptr [rsi+0], r8
        mov     qword ptr [rsi+32], r11
        vpsubq  ymm3, ymm3, [rdi+4832]
        mov     qword ptr [rsi+8], r9
        mov     qword ptr [rsi+40], r12
        mov     qword ptr [rsi+16], r10
        vpsubq  ymm3, ymm3, [rdi+4896]
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        vpermq  ymm3, ymm3, 0xd2
        mov     rcx, qword ptr [r14+8]
        add     rcx, rcx
        mov     r15, qword ptr [r14+16]
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpaddq  ymm1, ymm1, ymm3
        mulx    r13, r10, r15
        mov     rdx, r15
        vpsubq  ymm3, ymm11, ymm7
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        vpsubq  ymm3, ymm3, ymm8
        mulx    rbx, rax, qword ptr [r14+16]
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm3, ymm3, [rdi+5024]
        mov     rdx, qword ptr [r14+8]
        mulx    rbx, rax, rdx
        vpsubq  ymm3, ymm3, [rdi+4768]
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi+64], r8
        vpsubq  ymm3, ymm3, [rdi+4896]
        mov     qword ptr [rsi+96], r11
        mov     qword ptr [rsi+72], r9
        mov     qword ptr [rsi+104], r12
        vpaddq  ymm3, ymm3, [rdi+4832]
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vpermq  ymm3, ymm3, 0xd2
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        mov     rcx, qword ptr [r14+40]
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     rcx, rcx
        mov     r15, qword ptr [r14+48]
        add     r15, r15
        vpaddq  ymm0, ymm6, ymm3
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vpaddq  ymm0, ymm0, [rdi+6048]
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vpaddq  ymm1, ymm1, [rdi+6080]
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14+48]
        vpaddq  ymm2, ymm2, [rdi+6112]
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14+40]
        vpsrlq  ymm3, ymm0, 58
        mulx    rbx, rax, rdx
        add     r10, rax
        vpand   ymm0, ymm0, [rdi+5888]
        adc     r13, rbx
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vpsrlq  ymm4, ymm1, 58
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        vpand   ymm1, ymm1, [rdi+5888]
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14+64]
        vpsrlq  ymm5, ymm2, 58
        mov     rcx, qword ptr [r14+72]
        add     rcx, rcx
        mov     r15, qword ptr [r14+80]
        vpand   ymm2, ymm2, [rdi+5888]
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpaddq  ymm1, ymm1, ymm3
        mulx    r13, r10, r15
        mov     rdx, r15
        vpaddq  ymm2, ymm2, ymm4
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        vpermq  ymm5, ymm5, 0xd2
        mulx    rbx, rax, qword ptr [r14+80]
        add     r9, rax
        adc     r12, rbx
        vpsllvq ymm5, ymm5, [rdi+5920]
        mov     rdx, qword ptr [r14+72]
        mulx    rbx, rax, rdx
        vpaddq  ymm0, ymm0, ymm5
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi-64], r8
        vmovdqu [rdi+1152], ymm0
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vmovdqu [rdi+1184], ymm1
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+1216], ymm2
        lea     r14, [rdi+3488]
        lea     r15, [rdi+3104]
        lea     rsi, [rdi+5632]
        vmovdqu ymm6, [rdi+5120]
        mov     rdx, qword ptr [r14-96]
        mulx    r11, r8, qword ptr [r15-96]
        mulx    r12, r9, qword ptr [r15-88]
        vpsrlq  ymm6, ymm6, 6
        mulx    r13, r10, qword ptr [r15-80]
        mov     rdx, qword ptr [r14-88]
        mulx    rbx, rax, qword ptr [r15-96]
        vmovdqu ymm7, [rdi+5184]
        add     r9, rax
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-88]
        vpsrlq  ymm7, ymm7, 6
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu ymm8, [rdi+5248]
        mulx    rbx, rax, qword ptr [r15-80]
        add     r8, rax
        adc     r11, rbx
        vpsrlq  ymm8, ymm8, 6
        mov     rdx, qword ptr [r14-80]
        mulx    rbx, rax, qword ptr [r15-96]
        vmovdqu ymm9, [rdi+5312]
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpsrlq  ymm9, ymm9, 6
        mulx    rbx, rax, qword ptr [r15-88]
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm10, [rdi+5376]
        mulx    rbx, rax, qword ptr [r15-80]
        add     r9, rax
        adc     r12, rbx
        vpsrlq  ymm10, ymm10, 6
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        vmovdqu ymm11, [rdi+5440]
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vpsrlq  ymm11, ymm11, 6
        mov     rdx, qword ptr [r14-64]
        mulx    r11, r8, qword ptr [r15-64]
        vpsubq  ymm2, ymm10, ymm6
        mulx    r12, r9, qword ptr [r15-56]
        mulx    r13, r10, qword ptr [r15-48]
        mov     rdx, qword ptr [r14-56]
        vpsubq  ymm2, ymm2, ymm8
        mulx    rbx, rax, qword ptr [r15-64]
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm2, ymm2, ymm7
        mulx    rbx, rax, qword ptr [r15-56]
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm2, ymm2, [rdi+5344]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-48]
        add     r8, rax
        vpsubq  ymm2, ymm2, [rdi+5152]
        adc     r11, rbx
        mov     rdx, qword ptr [r14-48]
        mulx    rbx, rax, qword ptr [r15-64]
        vpsubq  ymm2, ymm2, [rdi+5216]
        add     r10, rax
        adc     r13, rbx
        vmovdqu ymm3, [rdi+5280]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-56]
        add     r8, rax
        vpermq  ymm3, ymm3, 0xd2
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-48]
        add     r9, rax
        vpsllvq ymm3, ymm3, [rdi+5920]
        adc     r12, rbx
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vpaddq  ymm2, ymm2, ymm3
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vpsubq  ymm1, ymm9, ymm6
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        mulx    r11, r8, qword ptr [r15-32]
        vpsubq  ymm1, ymm1, ymm7
        mulx    r12, r9, qword ptr [r15-24]
        mulx    r13, r10, qword ptr [r15-16]
        mov     rdx, qword ptr [r14-24]
        vpaddq  ymm1, ymm1, [rdi+5152]
        mulx    rbx, rax, qword ptr [r15-32]
        add     r9, rax
        vpaddq  ymm3, ymm8, [rdi+5472]
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-24]
        add     r10, rax
        vpsubq  ymm3, ymm3, [rdi+5216]
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-16]
        vpsubq  ymm3, ymm3, [rdi+5280]
        add     r8, rax
        adc     r11, rbx
        mov     rdx, qword ptr [r14-16]
        vpermq  ymm3, ymm3, 0xd2
        mulx    rbx, rax, qword ptr [r15-32]
        add     r10, rax
        adc     r13, rbx
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-24]
        add     r8, rax
        vpaddq  ymm1, ymm1, ymm3
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-16]
        vpsubq  ymm3, ymm11, ymm7
        add     r9, rax
        adc     r12, rbx
        mov     qword ptr [rsi+0], r8
        vpsubq  ymm3, ymm3, ymm8
        mov     qword ptr [rsi+32], r11
        mov     qword ptr [rsi+8], r9
        mov     qword ptr [rsi+40], r12
        vpaddq  ymm3, ymm3, [rdi+5408]
        mov     qword ptr [rsi+16], r10
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        vpsubq  ymm3, ymm3, [rdi+5152]
        mulx    r11, r8, qword ptr [r15+0]
        mulx    r12, r9, qword ptr [r15+8]
        mulx    r13, r10, qword ptr [r15+16]
        vpsubq  ymm3, ymm3, [rdi+5280]
        mov     rdx, qword ptr [r14+8]
        mulx    rbx, rax, qword ptr [r15+0]
        add     r9, rax
        vpaddq  ymm3, ymm3, [rdi+5216]
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+8]
        vpermq  ymm3, ymm3, 0xd2
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpsllvq ymm3, ymm3, [rdi+5920]
        mulx    rbx, rax, qword ptr [r15+16]
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm0, ymm6, ymm3
        mov     rdx, qword ptr [r14+16]
        mulx    rbx, rax, qword ptr [r15+0]
        add     r10, rax
        vpaddq  ymm0, ymm0, [rdi+6048]
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+8]
        vpaddq  ymm1, ymm1, [rdi+6080]
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+16]
        vpaddq  ymm2, ymm2, [rdi+6112]
        add     r9, rax
        adc     r12, rbx
        vpsrlq  ymm3, ymm0, 58
        mov     qword ptr [rsi+64], r8
        mov     qword ptr [rsi+96], r11
        mov     qword ptr [rsi+72], r9
        vpand   ymm0, ymm0, [rdi+5888]
        mov     qword ptr [rsi+104], r12
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vpsrlq  ymm4, ymm1, 58
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        mulx    r11, r8, qword ptr [r15+32]
        vpand   ymm1, ymm1, [rdi+5888]
        mulx    r12, r9, qword ptr [r15+40]
        mulx    r13, r10, qword ptr [r15+48]
        mov     rdx, qword ptr [r14+40]
        vpsrlq  ymm5, ymm2, 58
        mulx    rbx, rax, qword ptr [r15+32]
        add     r9, rax
        adc     r12, rbx
        vpand   ymm2, ymm2, [rdi+5888]
        mulx    rbx, rax, qword ptr [r15+40]
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm1, ymm1, ymm3
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+48]
        vpaddq  ymm2, ymm2, ymm4
        add     r8, rax
        adc     r11, rbx
        mov     rdx, qword ptr [r14+48]
        vpermq  ymm5, ymm5, 0xd2
        mulx    rbx, rax, qword ptr [r15+32]
        add     r10, rax
        adc     r13, rbx
        vpsllvq ymm5, ymm5, [rdi+5920]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+40]
        add     r8, rax
        vpaddq  ymm0, ymm0, ymm5
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+48]
        add     r9, rax
        vmovdqu [rdi+1248], ymm0
        adc     r12, rbx
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vmovdqu [rdi+1280], ymm1
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        vmovdqu [rdi+1312], ymm2
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14+64]
        vpsllq  ymm3, ymm0, 3
        mulx    r11, r8, qword ptr [r15+64]
        mulx    r12, r9, qword ptr [r15+72]
        mulx    r13, r10, qword ptr [r15+80]
        vpsllq  ymm4, ymm1, 3
        mov     rdx, qword ptr [r14+72]
        mulx    rbx, rax, qword ptr [r15+64]
        add     r9, rax
        vpsllq  ymm5, ymm2, 3
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+72]
        add     r10, rax
        vmovdqu [rdi+2816], ymm3
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+80]
        vmovdqu [rdi+2848], ymm4
        add     r8, rax
        adc     r11, rbx
        vmovdqu [rdi+2880], ymm5
        mov     rdx, qword ptr [r14+80]
        mulx    rbx, rax, qword ptr [r15+64]
        add     r10, rax
        vpaddq  ymm6, ymm3, ymm4
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+72]
        vmovdqu [rdi+2912], ymm6
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+80]
        vpaddq  ymm6, ymm3, ymm5
        add     r9, rax
        adc     r12, rbx
        mov     qword ptr [rsi-64], r8
        vmovdqu [rdi+2944], ymm6
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vpaddq  ymm6, ymm4, ymm5
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+2976], ymm6
        lea     r14, [rdi+3296]
        lea     r15, [rdi+2912]
        lea     rsi, [rdi+4480]
        vmovdqu ymm6, [rdi+5504]
        mov     rdx, qword ptr [r14-96]
        mulx    r11, r8, qword ptr [r15-96]
        mulx    r12, r9, qword ptr [r15-88]
        vpsrlq  ymm6, ymm6, 6
        mulx    r13, r10, qword ptr [r15-80]
        mov     rdx, qword ptr [r14-88]
        mulx    rbx, rax, qword ptr [r15-96]
        vmovdqu ymm7, [rdi+5568]
        add     r9, rax
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-88]
        vpsrlq  ymm7, ymm7, 6
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu ymm8, [rdi+5632]
        mulx    rbx, rax, qword ptr [r15-80]
        add     r8, rax
        adc     r11, rbx
        vpsrlq  ymm8, ymm8, 6
        mov     rdx, qword ptr [r14-80]
        mulx    rbx, rax, qword ptr [r15-96]
        vmovdqu ymm9, [rdi+5696]
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpsrlq  ymm9, ymm9, 6
        mulx    rbx, rax, qword ptr [r15-88]
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm10, [rdi+5760]
        mulx    rbx, rax, qword ptr [r15-80]
        add     r9, rax
        adc     r12, rbx
        vpsrlq  ymm10, ymm10, 6
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        vmovdqu ymm11, [rdi+5824]
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vpsrlq  ymm11, ymm11, 6
        mov     rdx, qword ptr [r14-64]
        mulx    r11, r8, qword ptr [r15-64]
        vpsubq  ymm2, ymm10, ymm6
        mulx    r12, r9, qword ptr [r15-56]
        mulx    r13, r10, qword ptr [r15-48]
        mov     rdx, qword ptr [r14-56]
        vpsubq  ymm2, ymm2, ymm8
        mulx    rbx, rax, qword ptr [r15-64]
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm2, ymm2, ymm7
        mulx    rbx, rax, qword ptr [r15-56]
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm2, ymm2, [rdi+5728]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-48]
        add     r8, rax
        vpsubq  ymm2, ymm2, [rdi+5536]
        adc     r11, rbx
        mov     rdx, qword ptr [r14-48]
        mulx    rbx, rax, qword ptr [r15-64]
        vpsubq  ymm2, ymm2, [rdi+5600]
        add     r10, rax
        adc     r13, rbx
        vmovdqu ymm3, [rdi+5664]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-56]
        add     r8, rax
        vpermq  ymm3, ymm3, 0xd2
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-48]
        add     r9, rax
        vpsllvq ymm3, ymm3, [rdi+5920]
        adc     r12, rbx
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vpaddq  ymm2, ymm2, ymm3
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vpsubq  ymm1, ymm9, ymm6
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        mulx    r11, r8, qword ptr [r15-32]
        vpsubq  ymm1, ymm1, ymm7
        mulx    r12, r9, qword ptr [r15-24]
        mulx    r13, r10, qword ptr [r15-16]
        mov     rdx, qword ptr [r14-24]
        vpaddq  ymm1, ymm1, [rdi+5536]
        mulx    rbx, rax, qword ptr [r15-32]
        add     r9, rax
        vpaddq  ymm3, ymm8, [rdi+5856]
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-24]
        add     r10, rax
        vpsubq  ymm3, ymm3, [rdi+5600]
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-16]
        vpsubq  ymm3, ymm3, [rdi+5664]
        add     r8, rax
        adc     r11, rbx
        mov     rdx, qword ptr [r14-16]
        vpermq  ymm3, ymm3, 0xd2
        mulx    rbx, rax, qword ptr [r15-32]
        add     r10, rax
        adc     r13, rbx
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-24]
        add     r8, rax
        vpaddq  ymm1, ymm1, ymm3
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-16]
        vpsubq  ymm3, ymm11, ymm7
        add     r9, rax
        adc     r12, rbx
        mov     qword ptr [rsi+0], r8
        vpsubq  ymm3, ymm3, ymm8
        mov     qword ptr [rsi+32], r11
        mov     qword ptr [rsi+8], r9
        mov     qword ptr [rsi+40], r12
        vpaddq  ymm3, ymm3, [rdi+5792]
        mov     qword ptr [rsi+16], r10
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        vpsubq  ymm3, ymm3, [rdi+5536]
        mulx    r11, r8, qword ptr [r15+0]
        mulx    r12, r9, qword ptr [r15+8]
        mulx    r13, r10, qword ptr [r15+16]
        vpsubq  ymm3, ymm3, [rdi+5664]
        mov     rdx, qword ptr [r14+8]
        mulx    rbx, rax, qword ptr [r15+0]
        add     r9, rax
        vpaddq  ymm3, ymm3, [rdi+5600]
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+8]
        vpermq  ymm3, ymm3, 0xd2
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpsllvq ymm3, ymm3, [rdi+5920]
        mulx    rbx, rax, qword ptr [r15+16]
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm0, ymm6, ymm3
        mov     rdx, qword ptr [r14+16]
        mulx    rbx, rax, qword ptr [r15+0]
        add     r10, rax
        vpaddq  ymm0, ymm0, [rdi+6048]
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+8]
        vpaddq  ymm1, ymm1, [rdi+6080]
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+16]
        vpaddq  ymm2, ymm2, [rdi+6112]
        add     r9, rax
        adc     r12, rbx
        vpsrlq  ymm3, ymm0, 58
        mov     qword ptr [rsi+64], r8
        mov     qword ptr [rsi+96], r11
        mov     qword ptr [rsi+72], r9
        vpand   ymm0, ymm0, [rdi+5888]
        mov     qword ptr [rsi+104], r12
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vpsrlq  ymm4, ymm1, 58
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        mulx    r11, r8, qword ptr [r15+32]
        vpand   ymm1, ymm1, [rdi+5888]
        mulx    r12, r9, qword ptr [r15+40]
        mulx    r13, r10, qword ptr [r15+48]
        mov     rdx, qword ptr [r14+40]
        vpsrlq  ymm5, ymm2, 58
        mulx    rbx, rax, qword ptr [r15+32]
        add     r9, rax
        adc     r12, rbx
        vpand   ymm2, ymm2, [rdi+5888]
        mulx    rbx, rax, qword ptr [r15+40]
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm1, ymm1, ymm3
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+48]
        vpaddq  ymm2, ymm2, ymm4
        add     r8, rax
        adc     r11, rbx
        mov     rdx, qword ptr [r14+48]
        vpermq  ymm5, ymm5, 0xd2
        mulx    rbx, rax, qword ptr [r15+32]
        add     r10, rax
        adc     r13, rbx
        vpsllvq ymm5, ymm5, [rdi+5920]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+40]
        add     r8, rax
        vpaddq  ymm0, ymm0, ymm5
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+48]
        add     r9, rax
        vmovdqu [rdi+1344], ymm0
        adc     r12, rbx
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vmovdqu [rdi+1376], ymm1
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        vmovdqu [rdi+1408], ymm2
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14+64]
        vpsllq  ymm3, ymm0, 3
        mulx    r11, r8, qword ptr [r15+64]
        mulx    r12, r9, qword ptr [r15+72]
        mulx    r13, r10, qword ptr [r15+80]
        vpsllq  ymm4, ymm1, 3
        mov     rdx, qword ptr [r14+72]
        mulx    rbx, rax, qword ptr [r15+64]
        add     r9, rax
        vpsllq  ymm5, ymm2, 3
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+72]
        add     r10, rax
        vmovdqu [rdi+3776], ymm3
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+80]
        vmovdqu [rdi+3808], ymm4
        add     r8, rax
        adc     r11, rbx
        vmovdqu [rdi+3840], ymm5
        mov     rdx, qword ptr [r14+80]
        mulx    rbx, rax, qword ptr [r15+64]
        add     r10, rax
        vpaddq  ymm6, ymm3, ymm4
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+72]
        vmovdqu [rdi+3872], ymm6
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+80]
        vpaddq  ymm6, ymm3, ymm5
        add     r9, rax
        adc     r12, rbx
        mov     qword ptr [rsi-64], r8
        vmovdqu [rdi+3904], ymm6
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vpaddq  ymm6, ymm4, ymm5
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+3936], ymm6
        lea     r14, [rdi+4064]
        lea     r15, [rdi+4256]
        lea     rsi, [rdi+4864]
        vmovdqu ymm6, [rdi+4352]
        mov     rdx, qword ptr [r14-96]
        mulx    r11, r8, qword ptr [r15-96]
        vpsrlq  ymm6, ymm6, 6
        mulx    r12, r9, qword ptr [r15-88]
        mulx    r13, r10, qword ptr [r15-80]
        vmovdqu ymm7, [rdi+4416]
        mov     rdx, qword ptr [r14-88]
        mulx    rbx, rax, qword ptr [r15-96]
        add     r9, rax
        vpsrlq  ymm7, ymm7, 6
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-88]
        vmovdqu ymm8, [rdi+4480]
        add     r10, rax
        adc     r13, rbx
        vpsrlq  ymm8, ymm8, 6
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-80]
        add     r8, rax
        vmovdqu ymm9, [rdi+4544]
        adc     r11, rbx
        mov     rdx, qword ptr [r14-80]
        vpsrlq  ymm9, ymm9, 6
        mulx    rbx, rax, qword ptr [r15-96]
        add     r10, rax
        vmovdqu ymm10, [rdi+4608]
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-88]
        vpsrlq  ymm10, ymm10, 6
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm11, [rdi+4672]
        mulx    rbx, rax, qword ptr [r15-80]
        add     r9, rax
        vpsrlq  ymm11, ymm11, 6
        adc     r12, rbx
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vpsubq  ymm2, ymm10, ymm6
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        vpsubq  ymm2, ymm2, ymm8
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vpaddq  ymm2, ymm2, ymm7
        mov     rdx, qword ptr [r14-64]
        mulx    r11, r8, qword ptr [r15-64]
        mulx    r12, r9, qword ptr [r15-56]
        vpaddq  ymm2, ymm2, [rdi+4576]
        mulx    r13, r10, qword ptr [r15-48]
        mov     rdx, qword ptr [r14-56]
        vpsubq  ymm2, ymm2, [rdi+4384]
        mulx    rbx, rax, qword ptr [r15-64]
        add     r9, rax
        vpsubq  ymm2, ymm2, [rdi+4448]
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-56]
        add     r10, rax
        vmovdqu ymm3, [rdi+4512]
        adc     r13, rbx
        add     rdx, rdx
        vpermq  ymm3, ymm3, 0xd2
        mulx    rbx, rax, qword ptr [r15-48]
        add     r8, rax
        vpsllvq ymm3, ymm3, [rdi+5920]
        adc     r11, rbx
        mov     rdx, qword ptr [r14-48]
        mulx    rbx, rax, qword ptr [r15-64]
        vpaddq  ymm2, ymm2, ymm3
        add     r10, rax
        adc     r13, rbx
        vpsubq  ymm1, ymm9, ymm6
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-56]
        vpsubq  ymm1, ymm1, ymm7
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-48]
        vpaddq  ymm1, ymm1, [rdi+4384]
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm3, ymm8, [rdi+4704]
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vpsubq  ymm3, ymm3, [rdi+4448]
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vpsubq  ymm3, ymm3, [rdi+4512]
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        vpermq  ymm3, ymm3, 0xd2
        mulx    r11, r8, qword ptr [r15-32]
        mulx    r12, r9, qword ptr [r15-24]
        vpsllvq ymm3, ymm3, [rdi+5920]
        mulx    r13, r10, qword ptr [r15-16]
        mov     rdx, qword ptr [r14-24]
        mulx    rbx, rax, qword ptr [r15-32]
        vpaddq  ymm1, ymm1, ymm3
        add     r9, rax
        adc     r12, rbx
        vpsubq  ymm3, ymm11, ymm7
        mulx    rbx, rax, qword ptr [r15-24]
        add     r10, rax
        vpsubq  ymm3, ymm3, ymm8
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-16]
        vpaddq  ymm3, ymm3, [rdi+4640]
        add     r8, rax
        adc     r11, rbx
        vpsubq  ymm3, ymm3, [rdi+4384]
        mov     rdx, qword ptr [r14-16]
        mulx    rbx, rax, qword ptr [r15-32]
        vpsubq  ymm3, ymm3, [rdi+4512]
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpaddq  ymm3, ymm3, [rdi+4448]
        mulx    rbx, rax, qword ptr [r15-24]
        add     r8, rax
        vpermq  ymm3, ymm3, 0xd2
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-16]
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     r9, rax
        adc     r12, rbx
        mov     qword ptr [rsi+0], r8
        vpaddq  ymm0, ymm6, ymm3
        mov     qword ptr [rsi+32], r11
        mov     qword ptr [rsi+8], r9
        vmovdqu ymm4, [rdi+960]
        mov     qword ptr [rsi+40], r12
        mov     qword ptr [rsi+16], r10
        vpsllq  ymm3, ymm4, 2
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        mulx    r11, r8, qword ptr [r15+0]
        vpsubq  ymm0, ymm0, ymm3
        mulx    r12, r9, qword ptr [r15+8]
        mulx    r13, r10, qword ptr [r15+16]
        vpsllq  ymm3, ymm4, 3
        mov     rdx, qword ptr [r14+8]
        mulx    rbx, rax, qword ptr [r15+0]
        vpsubq  ymm0, ymm0, ymm3
        add     r9, rax
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+8]
        vmovdqu ymm4, [rdi+992]
        add     r10, rax
        adc     r13, rbx
        vpsllq  ymm3, ymm4, 2
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+16]
        vpsubq  ymm1, ymm1, ymm3
        add     r8, rax
        adc     r11, rbx
        mov     rdx, qword ptr [r14+16]
        vpsllq  ymm3, ymm4, 3
        mulx    rbx, rax, qword ptr [r15+0]
        add     r10, rax
        vpsubq  ymm1, ymm1, ymm3
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu ymm4, [rdi+1024]
        mulx    rbx, rax, qword ptr [r15+8]
        add     r8, rax
        adc     r11, rbx
        vpsllq  ymm3, ymm4, 2
        mulx    rbx, rax, qword ptr [r15+16]
        add     r9, rax
        vpsubq  ymm2, ymm2, ymm3
        adc     r12, rbx
        mov     qword ptr [rsi+64], r8
        vpsllq  ymm3, ymm4, 3
        mov     qword ptr [rsi+96], r11
        mov     qword ptr [rsi+72], r9
        mov     qword ptr [rsi+104], r12
        vpsubq  ymm2, ymm2, ymm3
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vpaddq  ymm0, ymm0, [rdi+6432]
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        vpaddq  ymm1, ymm1, [rdi+6464]
        mulx    r11, r8, qword ptr [r15+32]
        mulx    r12, r9, qword ptr [r15+40]
        mulx    r13, r10, qword ptr [r15+48]
        vpaddq  ymm2, ymm2, [rdi+6496]
        mov     rdx, qword ptr [r14+40]
        mulx    rbx, rax, qword ptr [r15+32]
        vpsrlq  ymm3, ymm0, 58
        add     r9, rax
        adc     r12, rbx
        vpand   ymm0, ymm0, [rdi+5888]
        mulx    rbx, rax, qword ptr [r15+40]
        add     r10, rax
        adc     r13, rbx
        vpsrlq  ymm4, ymm1, 58
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+48]
        vpand   ymm1, ymm1, [rdi+5888]
        add     r8, rax
        adc     r11, rbx
        vpsrlq  ymm5, ymm2, 58
        mov     rdx, qword ptr [r14+48]
        mulx    rbx, rax, qword ptr [r15+32]
        add     r10, rax
        vpand   ymm2, ymm2, [rdi+5888]
        adc     r13, rbx
        add     rdx, rdx
        vpaddq  ymm1, ymm1, ymm3
        mulx    rbx, rax, qword ptr [r15+40]
        add     r8, rax
        vpaddq  ymm2, ymm2, ymm4
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+48]
        add     r9, rax
        vpermq  ymm5, ymm5, 0xd2
        adc     r12, rbx
        mov     qword ptr [rsi-128], r8
        vpsllvq ymm5, ymm5, [rdi+5920]
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        vpaddq  ymm0, ymm0, ymm5
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vmovdqu [rdi+1440], ymm0
        mov     rdx, qword ptr [r14+64]
        mulx    r11, r8, qword ptr [r15+64]
        vmovdqu [rdi+1472], ymm1
        mulx    r12, r9, qword ptr [r15+72]
        mulx    r13, r10, qword ptr [r15+80]
        vmovdqu [rdi+1504], ymm2
        mov     rdx, qword ptr [r14+72]
        mulx    rbx, rax, qword ptr [r15+64]
        add     r9, rax
        vpsllq  ymm3, ymm0, 3
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+72]
        vpsllq  ymm4, ymm1, 3
        add     r10, rax
        adc     r13, rbx
        vpsllq  ymm5, ymm2, 3
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+80]
        add     r8, rax
        vmovdqu [rdi+3392], ymm3
        adc     r11, rbx
        mov     rdx, qword ptr [r14+80]
        vmovdqu [rdi+3424], ymm4
        mulx    rbx, rax, qword ptr [r15+64]
        add     r10, rax
        vmovdqu [rdi+3456], ymm5
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+72]
        vpaddq  ymm6, ymm3, ymm4
        add     r8, rax
        adc     r11, rbx
        vmovdqu [rdi+3488], ymm6
        mulx    rbx, rax, qword ptr [r15+80]
        add     r9, rax
        vpaddq  ymm6, ymm3, ymm5
        adc     r12, rbx
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vmovdqu [rdi+3520], ymm6
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vpaddq  ymm6, ymm4, ymm5
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+3552], ymm6
        lea     r14, [rdi+3488]
        lea     rsi, [rdi+5248]
        mov     rdx, qword ptr [r14-96]
        vmovdqu ymm6, [rdi+4736]
        mov     rcx, qword ptr [r14-88]
        add     rcx, rcx
        vpsrlq  ymm6, ymm6, 6
        mov     r15, qword ptr [r14-80]
        add     r15, r15
        vmovdqu ymm7, [rdi+4800]
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vpsrlq  ymm7, ymm7, 6
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vmovdqu ymm8, [rdi+4864]
        add     r8, rax
        adc     r11, rbx
        vpsrlq  ymm8, ymm8, 6
        mulx    rbx, rax, qword ptr [r14-80]
        add     r9, rax
        adc     r12, rbx
        vmovdqu ymm9, [rdi+4928]
        mov     rdx, qword ptr [r14-88]
        mulx    rbx, rax, rdx
        vpsrlq  ymm9, ymm9, 6
        add     r10, rax
        adc     r13, rbx
        vmovdqu ymm10, [rdi+4992]
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        vpsrlq  ymm10, ymm10, 6
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        vmovdqu ymm11, [rdi+5056]
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14-64]
        vpsrlq  ymm11, ymm11, 6
        mov     rcx, qword ptr [r14-56]
        add     rcx, rcx
        mov     r15, qword ptr [r14-48]
        vpsubq  ymm2, ymm10, ymm6
        add     r15, r15
        mulx    r11, r8, rdx
        vpsubq  ymm2, ymm2, ymm8
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vpaddq  ymm2, ymm2, ymm7
        mov     rdx, r15
        mulx    rbx, rax, rcx
        add     r8, rax
        vpaddq  ymm2, ymm2, [rdi+4960]
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14-48]
        vpsubq  ymm2, ymm2, [rdi+4768]
        add     r9, rax
        adc     r12, rbx
        vpsubq  ymm2, ymm2, [rdi+4832]
        mov     rdx, qword ptr [r14-56]
        mulx    rbx, rax, rdx
        add     r10, rax
        vmovdqu ymm3, [rdi+4896]
        adc     r13, rbx
        mov     qword ptr [rsi-64], r8
        vpermq  ymm3, ymm3, 0xd2
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        vpsllvq ymm3, ymm3, [rdi+5920]
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vpaddq  ymm2, ymm2, ymm3
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        mov     rcx, qword ptr [r14-24]
        vpsubq  ymm1, ymm9, ymm6
        add     rcx, rcx
        mov     r15, qword ptr [r14-16]
        vpsubq  ymm1, ymm1, ymm7
        add     r15, r15
        mulx    r11, r8, rdx
        vpaddq  ymm1, ymm1, [rdi+4768]
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        mov     rdx, r15
        vpaddq  ymm3, ymm8, [rdi+5088]
        mulx    rbx, rax, rcx
        add     r8, rax
        vpsubq  ymm3, ymm3, [rdi+4832]
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14-16]
        vpsubq  ymm3, ymm3, [rdi+4896]
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14-24]
        vpermq  ymm3, ymm3, 0xd2
        mulx    rbx, rax, rdx
        add     r10, rax
        vpsllvq ymm3, ymm3, [rdi+5920]
        adc     r13, rbx
        mov     qword ptr [rsi+0], r8
        vpaddq  ymm1, ymm1, ymm3
        mov     qword ptr [rsi+32], r11
        mov     qword ptr [rsi+8], r9
        mov     qword ptr [rsi+40], r12
        vpsubq  ymm3, ymm11, ymm7
        mov     qword ptr [rsi+16], r10
        mov     qword ptr [rsi+48], r13
        vpsubq  ymm3, ymm3, ymm8
        mov     rdx, qword ptr [r14+0]
        mov     rcx, qword ptr [r14+8]
        vpaddq  ymm3, ymm3, [rdi+5024]
        add     rcx, rcx
        mov     r15, qword ptr [r14+16]
        add     r15, r15
        vpsubq  ymm3, ymm3, [rdi+4768]
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpsubq  ymm3, ymm3, [rdi+4896]
        mulx    r13, r10, r15
        mov     rdx, r15
        vpaddq  ymm3, ymm3, [rdi+4832]
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        vpermq  ymm3, ymm3, 0xd2
        mulx    rbx, rax, qword ptr [r14+16]
        add     r9, rax
        vpsllvq ymm3, ymm3, [rdi+5920]
        adc     r12, rbx
        mov     rdx, qword ptr [r14+8]
        vpaddq  ymm0, ymm6, ymm3
        mulx    rbx, rax, rdx
        add     r10, rax
        adc     r13, rbx
        vmovdqu ymm3, [rdi+1152]
        mov     qword ptr [rsi+64], r8
        mov     qword ptr [rsi+96], r11
        vpsllq  ymm3, ymm3, 1
        mov     qword ptr [rsi+72], r9
        mov     qword ptr [rsi+104], r12
        vpaddq  ymm0, ymm0, ymm3
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vmovdqu ymm3, [rdi+1184]
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        mov     rcx, qword ptr [r14+40]
        vpsllq  ymm3, ymm3, 1
        add     rcx, rcx
        mov     r15, qword ptr [r14+48]
        vpaddq  ymm1, ymm1, ymm3
        add     r15, r15
        mulx    r11, r8, rdx
        vmovdqu ymm3, [rdi+1216]
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        mov     rdx, r15
        vpsllq  ymm3, ymm3, 1
        mulx    rbx, rax, rcx
        add     r8, rax
        vpaddq  ymm2, ymm2, ymm3
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14+48]
        vpaddq  ymm0, ymm0, [rdi+6048]
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14+40]
        vpaddq  ymm1, ymm1, [rdi+6080]
        mulx    rbx, rax, rdx
        add     r10, rax
        vpaddq  ymm2, ymm2, [rdi+6112]
        adc     r13, rbx
        mov     qword ptr [rsi-128], r8
        vpsrlq  ymm3, ymm0, 58
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        vpand   ymm0, ymm0, [rdi+5888]
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vpsrlq  ymm4, ymm1, 58
        mov     rdx, qword ptr [r14+64]
        mov     rcx, qword ptr [r14+72]
        vpand   ymm1, ymm1, [rdi+5888]
        add     rcx, rcx
        mov     r15, qword ptr [r14+80]
        add     r15, r15
        vpsrlq  ymm5, ymm2, 58
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpand   ymm2, ymm2, [rdi+5888]
        mulx    r13, r10, r15
        mov     rdx, r15
        vpaddq  ymm1, ymm1, ymm3
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm2, ymm2, ymm4
        mulx    rbx, rax, qword ptr [r14+80]
        add     r9, rax
        vpermq  ymm5, ymm5, 0xd2
        adc     r12, rbx
        mov     rdx, qword ptr [r14+72]
        vpsllvq ymm5, ymm5, [rdi+5920]
        mulx    rbx, rax, rdx
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm0, ymm0, ymm5
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vmovdqu [rdi+1536], ymm0
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vmovdqu [rdi+1568], ymm1
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+1600], ymm2
        lea     r14, [rdi+3872]
        lea     r15, [rdi+2912]
        vmovdqu ymm6, [rdi+5120]
        lea     rsi, [rdi+5632]
        mov     rdx, qword ptr [r14-96]
        vpsrlq  ymm6, ymm6, 6
        mulx    r11, r8, qword ptr [r15-96]
        vmovdqu ymm7, [rdi+5184]
        mulx    r12, r9, qword ptr [r15-88]
        mulx    r13, r10, qword ptr [r15-80]
        vpsrlq  ymm7, ymm7, 6
        mov     rdx, qword ptr [r14-88]
        mulx    rbx, rax, qword ptr [r15-96]
        vmovdqu ymm8, [rdi+5248]
        add     r9, rax
        vpsrlq  ymm8, ymm8, 6
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-88]
        vmovdqu ymm9, [rdi+5312]
        add     r10, rax
        vpsrlq  ymm9, ymm9, 6
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu ymm10, [rdi+5376]
        mulx    rbx, rax, qword ptr [r15-80]
        add     r8, rax
        vpsrlq  ymm10, ymm10, 6
        adc     r11, rbx
        vmovdqu ymm11, [rdi+5440]
        mov     rdx, qword ptr [r14-80]
        mulx    rbx, rax, qword ptr [r15-96]
        vpsrlq  ymm11, ymm11, 6
        add     r10, rax
        vpsubq  ymm2, ymm10, ymm6
        adc     r13, rbx
        add     rdx, rdx
        vpsubq  ymm2, ymm2, ymm8
        mulx    rbx, rax, qword ptr [r15-88]
        add     r8, rax
        vpaddq  ymm2, ymm2, ymm7
        adc     r11, rbx
        vpaddq  ymm2, ymm2, [rdi+5344]
        mulx    rbx, rax, qword ptr [r15-80]
        add     r9, rax
        vpsubq  ymm2, ymm2, [rdi+5152]
        adc     r12, rbx
        vpsubq  ymm2, ymm2, [rdi+5216]
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vmovdqu ymm3, [rdi+5280]
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        vpermq  ymm3, ymm3, 0xd2
        mov     qword ptr [rsi-112], r10
        vpsllvq ymm3, ymm3, [rdi+5920]
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14-64]
        vpaddq  ymm2, ymm2, ymm3
        mulx    r11, r8, qword ptr [r15-64]
        vpsubq  ymm1, ymm9, ymm6
        mulx    r12, r9, qword ptr [r15-56]
        mulx    r13, r10, qword ptr [r15-48]
        vpsubq  ymm1, ymm1, ymm7
        mov     rdx, qword ptr [r14-56]
        mulx    rbx, rax, qword ptr [r15-64]
        vpaddq  ymm1, ymm1, [rdi+5152]
        add     r9, rax
        vpaddq  ymm3, ymm8, [rdi+5472]
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-56]
        vpsubq  ymm3, ymm3, [rdi+5216]
        add     r10, rax
        vpsubq  ymm3, ymm3, [rdi+5280]
        adc     r13, rbx
        add     rdx, rdx
        vpermq  ymm3, ymm3, 0xd2
        mulx    rbx, rax, qword ptr [r15-48]
        add     r8, rax
        vpsllvq ymm3, ymm3, [rdi+5920]
        adc     r11, rbx
        vpaddq  ymm1, ymm1, ymm3
        mov     rdx, qword ptr [r14-48]
        mulx    rbx, rax, qword ptr [r15-64]
        vpsubq  ymm3, ymm11, ymm7
        add     r10, rax
        adc     r13, rbx
        vpsubq  ymm3, ymm3, ymm8
        add     rdx, rdx
        vpaddq  ymm3, ymm3, [rdi+5408]
        mulx    rbx, rax, qword ptr [r15-56]
        add     r8, rax
        vpsubq  ymm3, ymm3, [rdi+5152]
        adc     r11, rbx
        vpsubq  ymm3, ymm3, [rdi+5280]
        mulx    rbx, rax, qword ptr [r15-48]
        add     r9, rax
        vpaddq  ymm3, ymm3, [rdi+5216]
        adc     r12, rbx
        mov     qword ptr [rsi-64], r8
        vpermq  ymm3, ymm3, 0xd2
        mov     qword ptr [rsi-32], r11
        vpsllvq ymm3, ymm3, [rdi+5920]
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vpaddq  ymm0, ymm6, ymm3
        mov     qword ptr [rsi-48], r10
        vpaddq  ymm0, ymm0, [rdi+6048]
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        vpaddq  ymm1, ymm1, [rdi+6080]
        mulx    r11, r8, qword ptr [r15-32]
        mulx    r12, r9, qword ptr [r15-24]
        vpaddq  ymm2, ymm2, [rdi+6112]
        mulx    r13, r10, qword ptr [r15-16]
        vpsrlq  ymm3, ymm0, 58
        mov     rdx, qword ptr [r14-24]
        mulx    rbx, rax, qword ptr [r15-32]
        vpand   ymm0, ymm0, [rdi+5888]
        add     r9, rax
        vpsrlq  ymm4, ymm1, 58
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-24]
        vpand   ymm1, ymm1, [rdi+5888]
        add     r10, rax
        adc     r13, rbx
        vpsrlq  ymm5, ymm2, 58
        add     rdx, rdx
        vpand   ymm2, ymm2, [rdi+5888]
        mulx    rbx, rax, qword ptr [r15-16]
        add     r8, rax
        vpaddq  ymm1, ymm1, ymm3
        adc     r11, rbx
        vpaddq  ymm2, ymm2, ymm4
        mov     rdx, qword ptr [r14-16]
        mulx    rbx, rax, qword ptr [r15-32]
        vpermq  ymm5, ymm5, 0xd2
        add     r10, rax
        adc     r13, rbx
        vpsllvq ymm5, ymm5, [rdi+5920]
        add     rdx, rdx
        vpaddq  ymm0, ymm0, ymm5
        mulx    rbx, rax, qword ptr [r15-24]
        add     r8, rax
        vmovdqu [rdi+1632], ymm0
        adc     r11, rbx
        vmovdqu [rdi+1664], ymm1
        mulx    rbx, rax, qword ptr [r15-16]
        add     r9, rax
        vmovdqu [rdi+1696], ymm2
        adc     r12, rbx
        mov     qword ptr [rsi+0], r8
        vpsllq  ymm3, ymm0, 3
        mov     qword ptr [rsi+32], r11
        vpsllq  ymm4, ymm1, 3
        mov     qword ptr [rsi+8], r9
        mov     qword ptr [rsi+40], r12
        vpsllq  ymm5, ymm2, 3
        mov     qword ptr [rsi+16], r10
        vmovdqu [rdi+3200], ymm3
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        vmovdqu [rdi+3232], ymm4
        mulx    r11, r8, qword ptr [r15+0]
        mulx    r12, r9, qword ptr [r15+8]
        vmovdqu [rdi+3264], ymm5
        mulx    r13, r10, qword ptr [r15+16]
        vpaddq  ymm6, ymm3, ymm4
        mov     rdx, qword ptr [r14+8]
        mulx    rbx, rax, qword ptr [r15+0]
        vmovdqu [rdi+3296], ymm6
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm6, ymm3, ymm5
        mulx    rbx, rax, qword ptr [r15+8]
        vmovdqu [rdi+3328], ymm6
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm6, ymm4, ymm5
        add     rdx, rdx
        vmovdqu [rdi+3360], ymm6
        mulx    rbx, rax, qword ptr [r15+16]
        add     r8, rax
        vmovdqu ymm0, [rdi+1536]
        adc     r11, rbx
        mov     rdx, qword ptr [r14+16]
        vmovdqu ymm1, [rdi+1568]
        mulx    rbx, rax, qword ptr [r15+0]
        vmovdqu ymm2, [rdi+1600]
        add     r10, rax
        adc     r13, rbx
        vmovdqa ymm4, ymm0
        add     rdx, rdx
        vpsllq  ymm3, ymm4, 1
        mulx    rbx, rax, qword ptr [r15+8]
        add     r8, rax
        vpaddq  ymm0, ymm0, ymm3
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+16]
        vpsllq  ymm3, ymm4, 3
        add     r9, rax
        vpaddq  ymm0, ymm0, ymm3
        adc     r12, rbx
        mov     qword ptr [rsi+64], r8
        vpsllq  ymm3, ymm4, 4
        mov     qword ptr [rsi+96], r11
        vpaddq  ymm0, ymm0, ymm3
        mov     qword ptr [rsi+72], r9
        mov     qword ptr [rsi+104], r12
        vmovdqa ymm4, ymm1
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vpsllq  ymm3, ymm4, 1
        add     rsi, 256
        vpaddq  ymm1, ymm1, ymm3
        mov     rdx, qword ptr [r14+32]
        mulx    r11, r8, qword ptr [r15+32]
        vpsllq  ymm3, ymm4, 3
        mulx    r12, r9, qword ptr [r15+40]
        vpaddq  ymm1, ymm1, ymm3
        mulx    r13, r10, qword ptr [r15+48]
        mov     rdx, qword ptr [r14+40]
        vpsllq  ymm3, ymm4, 4
        mulx    rbx, rax, qword ptr [r15+32]
        add     r9, rax
        vpaddq  ymm1, ymm1, ymm3
        adc     r12, rbx
        vmovdqa ymm4, ymm2
        mulx    rbx, rax, qword ptr [r15+40]
        add     r10, rax
        vpsllq  ymm3, ymm4, 1
        adc     r13, rbx
        vpaddq  ymm2, ymm2, ymm3
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+48]
        vpsllq  ymm3, ymm4, 3
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm2, ymm2, ymm3
        mov     rdx, qword ptr [r14+48]
        vpsllq  ymm3, ymm4, 4
        mulx    rbx, rax, qword ptr [r15+32]
        add     r10, rax
        vpaddq  ymm2, ymm2, ymm3
        adc     r13, rbx
        add     rdx, rdx
        vpaddq  ymm0, ymm0, [rdi+6144]
        mulx    rbx, rax, qword ptr [r15+40]
        vpaddq  ymm1, ymm1, [rdi+6176]
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm2, ymm2, [rdi+6208]
        mulx    rbx, rax, qword ptr [r15+48]
        vpsrlq  ymm3, ymm0, 58
        add     r9, rax
        adc     r12, rbx
        vpand   ymm0, ymm0, [rdi+5888]
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vpsrlq  ymm4, ymm1, 58
        mov     qword ptr [rsi-120], r9
        vpand   ymm1, ymm1, [rdi+5888]
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        vpsrlq  ymm5, ymm2, 58
        mov     qword ptr [rsi-80], r13
        vpand   ymm2, ymm2, [rdi+5888]
        mov     rdx, qword ptr [r14+64]
        mulx    r11, r8, qword ptr [r15+64]
        vpaddq  ymm1, ymm1, ymm3
        mulx    r12, r9, qword ptr [r15+72]
        mulx    r13, r10, qword ptr [r15+80]
        vpaddq  ymm2, ymm2, ymm4
        mov     rdx, qword ptr [r14+72]
        vpermq  ymm5, ymm5, 0xd2
        mulx    rbx, rax, qword ptr [r15+64]
        add     r9, rax
        vpsllvq ymm5, ymm5, [rdi+5920]
        adc     r12, rbx
        vpaddq  ymm0, ymm0, ymm5
        mulx    rbx, rax, qword ptr [r15+72]
        add     r10, rax
        vmovdqu [rdi+1728], ymm0
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu [rdi+1760], ymm1
        mulx    rbx, rax, qword ptr [r15+80]
        vmovdqu [rdi+1792], ymm2
        add     r8, rax
        adc     r11, rbx
        vpsllq  ymm3, ymm0, 3
        mov     rdx, qword ptr [r14+80]
        vpsllq  ymm4, ymm1, 3
        mulx    rbx, rax, qword ptr [r15+64]
        add     r10, rax
        vpsllq  ymm5, ymm2, 3
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu [rdi+3968], ymm3
        mulx    rbx, rax, qword ptr [r15+72]
        vmovdqu [rdi+4000], ymm4
        add     r8, rax
        adc     r11, rbx
        vmovdqu [rdi+4032], ymm5
        mulx    rbx, rax, qword ptr [r15+80]
        vpaddq  ymm6, ymm3, ymm4
        add     r9, rax
        adc     r12, rbx
        vmovdqu [rdi+4064], ymm6
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vpaddq  ymm6, ymm3, ymm5
        mov     qword ptr [rsi-56], r9
        vmovdqu [rdi+4096], ymm6
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vpaddq  ymm6, ymm4, ymm5
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+4128], ymm6
        lea     r14, [rdi+3488]
        lea     r15, [rdi+3296]
        lea     rsi, [rdi+4480]
        vmovdqu ymm6, [rdi+5504]
        mov     rdx, qword ptr [r14-96]
        mulx    r11, r8, qword ptr [r15-96]
        mulx    r12, r9, qword ptr [r15-88]
        vpsrlq  ymm6, ymm6, 6
        mulx    r13, r10, qword ptr [r15-80]
        mov     rdx, qword ptr [r14-88]
        vmovdqu ymm7, [rdi+5568]
        mulx    rbx, rax, qword ptr [r15-96]
        add     r9, rax
        adc     r12, rbx
        vpsrlq  ymm7, ymm7, 6
        mulx    rbx, rax, qword ptr [r15-88]
        add     r10, rax
        vmovdqu ymm8, [rdi+5632]
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-80]
        vpsrlq  ymm8, ymm8, 6
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm9, [rdi+5696]
        mov     rdx, qword ptr [r14-80]
        mulx    rbx, rax, qword ptr [r15-96]
        add     r10, rax
        vpsrlq  ymm9, ymm9, 6
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu ymm10, [rdi+5760]
        mulx    rbx, rax, qword ptr [r15-88]
        add     r8, rax
        adc     r11, rbx
        vpsrlq  ymm10, ymm10, 6
        mulx    rbx, rax, qword ptr [r15-80]
        add     r9, rax
        vmovdqu ymm11, [rdi+5824]
        adc     r12, rbx
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vpsrlq  ymm11, ymm11, 6
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        vpsubq  ymm2, ymm10, ymm6
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14-64]
        vpsubq  ymm2, ymm2, ymm8
        mulx    r11, r8, qword ptr [r15-64]
        mulx    r12, r9, qword ptr [r15-56]
        vpaddq  ymm2, ymm2, ymm7
        mulx    r13, r10, qword ptr [r15-48]
        mov     rdx, qword ptr [r14-56]
        mulx    rbx, rax, qword ptr [r15-64]
        vpaddq  ymm2, ymm2, [rdi+5728]
        add     r9, rax
        adc     r12, rbx
        vpsubq  ymm2, ymm2, [rdi+5536]
        mulx    rbx, rax, qword ptr [r15-56]
        add     r10, rax
        adc     r13, rbx
        vpsubq  ymm2, ymm2, [rdi+5600]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-48]
        vmovdqu ymm3, [rdi+5664]
        add     r8, rax
        adc     r11, rbx
        mov     rdx, qword ptr [r14-48]
        vpermq  ymm3, ymm3, 0xd2
        mulx    rbx, rax, qword ptr [r15-64]
        add     r10, rax
        vpsllvq ymm3, ymm3, [rdi+5920]
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-56]
        vpaddq  ymm2, ymm2, ymm3
        add     r8, rax
        adc     r11, rbx
        vpsubq  ymm1, ymm9, ymm6
        mulx    rbx, rax, qword ptr [r15-48]
        add     r9, rax
        adc     r12, rbx
        vpsubq  ymm1, ymm1, ymm7
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vpaddq  ymm1, ymm1, [rdi+5536]
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vpaddq  ymm3, ymm8, [rdi+5856]
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        vpsubq  ymm3, ymm3, [rdi+5600]
        mulx    r11, r8, qword ptr [r15-32]
        mulx    r12, r9, qword ptr [r15-24]
        mulx    r13, r10, qword ptr [r15-16]
        vpsubq  ymm3, ymm3, [rdi+5664]
        mov     rdx, qword ptr [r14-24]
        mulx    rbx, rax, qword ptr [r15-32]
        vpermq  ymm3, ymm3, 0xd2
        add     r9, rax
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-24]
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm1, ymm1, ymm3
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-16]
        add     r8, rax
        vpsubq  ymm3, ymm11, ymm7
        adc     r11, rbx
        mov     rdx, qword ptr [r14-16]
        vpsubq  ymm3, ymm3, ymm8
        mulx    rbx, rax, qword ptr [r15-32]
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm3, ymm3, [rdi+5792]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-24]
        vpsubq  ymm3, ymm3, [rdi+5536]
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-16]
        vpsubq  ymm3, ymm3, [rdi+5664]
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm3, ymm3, [rdi+5600]
        mov     qword ptr [rsi+0], r8
        mov     qword ptr [rsi+32], r11
        mov     qword ptr [rsi+8], r9
        vpermq  ymm3, ymm3, 0xd2
        mov     qword ptr [rsi+40], r12
        mov     qword ptr [rsi+16], r10
        vpsllvq ymm3, ymm3, [rdi+5920]
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        mulx    r11, r8, qword ptr [r15+0]
        vpaddq  ymm0, ymm6, ymm3
        mulx    r12, r9, qword ptr [r15+8]
        mulx    r13, r10, qword ptr [r15+16]
        mov     rdx, qword ptr [r14+8]
        vmovdqu ymm3, [rdi+1728]
        mulx    rbx, rax, qword ptr [r15+0]
        add     r9, rax
        vpsllq  ymm3, ymm3, 2
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+8]
        add     r10, rax
        vpsubq  ymm0, ymm0, ymm3
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu ymm3, [rdi+1760]
        mulx    rbx, rax, qword ptr [r15+16]
        add     r8, rax
        adc     r11, rbx
        vpsllq  ymm3, ymm3, 2
        mov     rdx, qword ptr [r14+16]
        mulx    rbx, rax, qword ptr [r15+0]
        vpsubq  ymm1, ymm1, ymm3
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu ymm3, [rdi+1792]
        mulx    rbx, rax, qword ptr [r15+8]
        add     r8, rax
        vpsllq  ymm3, ymm3, 2
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+16]
        add     r9, rax
        vpsubq  ymm2, ymm2, ymm3
        adc     r12, rbx
        mov     qword ptr [rsi+64], r8
        vpaddq  ymm0, ymm0, [rdi+6240]
        mov     qword ptr [rsi+96], r11
        mov     qword ptr [rsi+72], r9
        mov     qword ptr [rsi+104], r12
        vpaddq  ymm1, ymm1, [rdi+6272]
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vpaddq  ymm2, ymm2, [rdi+6304]
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        mulx    r11, r8, qword ptr [r15+32]
        vpsrlq  ymm3, ymm0, 58
        mulx    r12, r9, qword ptr [r15+40]
        mulx    r13, r10, qword ptr [r15+48]
        vpand   ymm0, ymm0, [rdi+5888]
        mov     rdx, qword ptr [r14+40]
        mulx    rbx, rax, qword ptr [r15+32]
        add     r9, rax
        vpsrlq  ymm4, ymm1, 58
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+40]
        vpand   ymm1, ymm1, [rdi+5888]
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpsrlq  ymm5, ymm2, 58
        mulx    rbx, rax, qword ptr [r15+48]
        add     r8, rax
        vpand   ymm2, ymm2, [rdi+5888]
        adc     r11, rbx
        mov     rdx, qword ptr [r14+48]
        mulx    rbx, rax, qword ptr [r15+32]
        vpaddq  ymm1, ymm1, ymm3
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm2, ymm2, ymm4
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+40]
        add     r8, rax
        vpermq  ymm5, ymm5, 0xd2
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+48]
        vpsllvq ymm5, ymm5, [rdi+5920]
        add     r9, rax
        adc     r12, rbx
        mov     qword ptr [rsi-128], r8
        vpaddq  ymm0, ymm0, ymm5
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        vmovdqu [rdi+1824], ymm0
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vmovdqu [rdi+1856], ymm1
        mov     rdx, qword ptr [r14+64]
        mulx    r11, r8, qword ptr [r15+64]
        vmovdqu [rdi+1888], ymm2
        mulx    r12, r9, qword ptr [r15+72]
        mulx    r13, r10, qword ptr [r15+80]
        mov     rdx, qword ptr [r14+72]
        vpsllq  ymm3, ymm0, 3
        mulx    rbx, rax, qword ptr [r15+64]
        add     r9, rax
        vpsllq  ymm4, ymm1, 3
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+72]
        add     r10, rax
        vpsllq  ymm5, ymm2, 3
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu [rdi+4160], ymm3
        mulx    rbx, rax, qword ptr [r15+80]
        add     r8, rax
        adc     r11, rbx
        vmovdqu [rdi+4192], ymm4
        mov     rdx, qword ptr [r14+80]
        mulx    rbx, rax, qword ptr [r15+64]
        vmovdqu [rdi+4224], ymm5
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpaddq  ymm6, ymm3, ymm4
        mulx    rbx, rax, qword ptr [r15+72]
        add     r8, rax
        vmovdqu [rdi+4256], ymm6
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+80]
        add     r9, rax
        vpaddq  ymm6, ymm3, ymm5
        adc     r12, rbx
        mov     qword ptr [rsi-64], r8
        vmovdqu [rdi+4288], ymm6
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vpaddq  ymm6, ymm4, ymm5
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+4320], ymm6
        lea     r14, [rdi+3680]
        lea     r15, [rdi+3296]
        lea     rsi, [rdi+4864]
        vmovdqu ymm6, [rdi+4352]
        mov     rdx, qword ptr [r14-96]
        mulx    r11, r8, qword ptr [r15-96]
        mulx    r12, r9, qword ptr [r15-88]
        vpsrlq  ymm6, ymm6, 6
        mulx    r13, r10, qword ptr [r15-80]
        mov     rdx, qword ptr [r14-88]
        mulx    rbx, rax, qword ptr [r15-96]
        vmovdqu ymm7, [rdi+4416]
        add     r9, rax
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-88]
        vpsrlq  ymm7, ymm7, 6
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu ymm8, [rdi+4480]
        mulx    rbx, rax, qword ptr [r15-80]
        add     r8, rax
        adc     r11, rbx
        vpsrlq  ymm8, ymm8, 6
        mov     rdx, qword ptr [r14-80]
        mulx    rbx, rax, qword ptr [r15-96]
        vmovdqu ymm9, [rdi+4544]
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpsrlq  ymm9, ymm9, 6
        mulx    rbx, rax, qword ptr [r15-88]
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm10, [rdi+4608]
        mulx    rbx, rax, qword ptr [r15-80]
        add     r9, rax
        adc     r12, rbx
        vpsrlq  ymm10, ymm10, 6
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        vmovdqu ymm11, [rdi+4672]
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vpsrlq  ymm11, ymm11, 6
        mov     rdx, qword ptr [r14-64]
        mulx    r11, r8, qword ptr [r15-64]
        vpsubq  ymm2, ymm10, ymm6
        mulx    r12, r9, qword ptr [r15-56]
        mulx    r13, r10, qword ptr [r15-48]
        mov     rdx, qword ptr [r14-56]
        vpsubq  ymm2, ymm2, ymm8
        mulx    rbx, rax, qword ptr [r15-64]
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm2, ymm2, ymm7
        mulx    rbx, rax, qword ptr [r15-56]
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm2, ymm2, [rdi+4576]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-48]
        add     r8, rax
        vpsubq  ymm2, ymm2, [rdi+4384]
        adc     r11, rbx
        mov     rdx, qword ptr [r14-48]
        mulx    rbx, rax, qword ptr [r15-64]
        vpsubq  ymm2, ymm2, [rdi+4448]
        add     r10, rax
        adc     r13, rbx
        vmovdqu ymm3, [rdi+4512]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-56]
        add     r8, rax
        vpermq  ymm3, ymm3, 0xd2
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-48]
        add     r9, rax
        vpsllvq ymm3, ymm3, [rdi+5920]
        adc     r12, rbx
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vpaddq  ymm2, ymm2, ymm3
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vpsubq  ymm1, ymm9, ymm6
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        mulx    r11, r8, qword ptr [r15-32]
        vpsubq  ymm1, ymm1, ymm7
        mulx    r12, r9, qword ptr [r15-24]
        mulx    r13, r10, qword ptr [r15-16]
        mov     rdx, qword ptr [r14-24]
        vpaddq  ymm1, ymm1, [rdi+4384]
        mulx    rbx, rax, qword ptr [r15-32]
        add     r9, rax
        vpaddq  ymm3, ymm8, [rdi+4704]
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-24]
        add     r10, rax
        vpsubq  ymm3, ymm3, [rdi+4448]
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-16]
        vpsubq  ymm3, ymm3, [rdi+4512]
        add     r8, rax
        adc     r11, rbx
        mov     rdx, qword ptr [r14-16]
        vpermq  ymm3, ymm3, 0xd2
        mulx    rbx, rax, qword ptr [r15-32]
        add     r10, rax
        adc     r13, rbx
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-24]
        add     r8, rax
        vpaddq  ymm1, ymm1, ymm3
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-16]
        vpsubq  ymm3, ymm11, ymm7
        add     r9, rax
        adc     r12, rbx
        mov     qword ptr [rsi+0], r8
        vpsubq  ymm3, ymm3, ymm8
        mov     qword ptr [rsi+32], r11
        mov     qword ptr [rsi+8], r9
        mov     qword ptr [rsi+40], r12
        vpaddq  ymm3, ymm3, [rdi+4640]
        mov     qword ptr [rsi+16], r10
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        vpsubq  ymm3, ymm3, [rdi+4384]
        mulx    r11, r8, qword ptr [r15+0]
        mulx    r12, r9, qword ptr [r15+8]
        mulx    r13, r10, qword ptr [r15+16]
        vpsubq  ymm3, ymm3, [rdi+4512]
        mov     rdx, qword ptr [r14+8]
        mulx    rbx, rax, qword ptr [r15+0]
        add     r9, rax
        vpaddq  ymm3, ymm3, [rdi+4448]
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+8]
        vpermq  ymm3, ymm3, 0xd2
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpsllvq ymm3, ymm3, [rdi+5920]
        mulx    rbx, rax, qword ptr [r15+16]
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm0, ymm6, ymm3
        mov     rdx, qword ptr [r14+16]
        mulx    rbx, rax, qword ptr [r15+0]
        add     r10, rax
        vpaddq  ymm0, ymm0, [rdi+6048]
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+8]
        vpaddq  ymm1, ymm1, [rdi+6080]
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+16]
        vpaddq  ymm2, ymm2, [rdi+6112]
        add     r9, rax
        adc     r12, rbx
        vpsrlq  ymm3, ymm0, 58
        mov     qword ptr [rsi+64], r8
        mov     qword ptr [rsi+96], r11
        mov     qword ptr [rsi+72], r9
        vpand   ymm0, ymm0, [rdi+5888]
        mov     qword ptr [rsi+104], r12
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vpsrlq  ymm4, ymm1, 58
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        mulx    r11, r8, qword ptr [r15+32]
        vpand   ymm1, ymm1, [rdi+5888]
        mulx    r12, r9, qword ptr [r15+40]
        mulx    r13, r10, qword ptr [r15+48]
        mov     rdx, qword ptr [r14+40]
        vpsrlq  ymm5, ymm2, 58
        mulx    rbx, rax, qword ptr [r15+32]
        add     r9, rax
        adc     r12, rbx
        vpand   ymm2, ymm2, [rdi+5888]
        mulx    rbx, rax, qword ptr [r15+40]
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm1, ymm1, ymm3
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+48]
        vpaddq  ymm2, ymm2, ymm4
        add     r8, rax
        adc     r11, rbx
        mov     rdx, qword ptr [r14+48]
        vpermq  ymm5, ymm5, 0xd2
        mulx    rbx, rax, qword ptr [r15+32]
        add     r10, rax
        adc     r13, rbx
        vpsllvq ymm5, ymm5, [rdi+5920]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+40]
        add     r8, rax
        vpaddq  ymm0, ymm0, ymm5
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+48]
        add     r9, rax
        vmovdqu [rdi+1920], ymm0
        adc     r12, rbx
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vmovdqu [rdi+1952], ymm1
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        vmovdqu [rdi+1984], ymm2
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14+64]
        vpsllq  ymm3, ymm0, 3
        mulx    r11, r8, qword ptr [r15+64]
        mulx    r12, r9, qword ptr [r15+72]
        mulx    r13, r10, qword ptr [r15+80]
        vpsllq  ymm4, ymm1, 3
        mov     rdx, qword ptr [r14+72]
        mulx    rbx, rax, qword ptr [r15+64]
        add     r9, rax
        vpsllq  ymm5, ymm2, 3
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+72]
        add     r10, rax
        vmovdqu [rdi+3776], ymm3
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+80]
        vmovdqu [rdi+3808], ymm4
        add     r8, rax
        adc     r11, rbx
        vmovdqu [rdi+3840], ymm5
        mov     rdx, qword ptr [r14+80]
        mulx    rbx, rax, qword ptr [r15+64]
        add     r10, rax
        vpaddq  ymm6, ymm3, ymm4
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+72]
        vmovdqu [rdi+3872], ymm6
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+80]
        vpaddq  ymm6, ymm3, ymm5
        add     r9, rax
        adc     r12, rbx
        mov     qword ptr [rsi-64], r8
        vmovdqu [rdi+3904], ymm6
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vpaddq  ymm6, ymm4, ymm5
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+3936], ymm6
        lea     r14, [rdi+4256]
        lea     rsi, [rdi+5248]
        mov     rdx, qword ptr [r14-96]
        vmovdqu ymm6, [rdi+4736]
        mov     rcx, qword ptr [r14-88]
        add     rcx, rcx
        mov     r15, qword ptr [r14-80]
        vpsrlq  ymm6, ymm6, 6
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vmovdqu ymm7, [rdi+4800]
        mulx    r13, r10, r15
        mov     rdx, r15
        vpsrlq  ymm7, ymm7, 6
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm8, [rdi+4864]
        mulx    rbx, rax, qword ptr [r14-80]
        add     r9, rax
        adc     r12, rbx
        vpsrlq  ymm8, ymm8, 6
        mov     rdx, qword ptr [r14-88]
        mulx    rbx, rax, rdx
        vmovdqu ymm9, [rdi+4928]
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi-128], r8
        vpsrlq  ymm9, ymm9, 6
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        vmovdqu ymm10, [rdi+4992]
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vpsrlq  ymm10, ymm10, 6
        mov     rdx, qword ptr [r14-64]
        mov     rcx, qword ptr [r14-56]
        add     rcx, rcx
        vmovdqu ymm11, [rdi+5056]
        mov     r15, qword ptr [r14-48]
        add     r15, r15
        mulx    r11, r8, rdx
        vpsrlq  ymm11, ymm11, 6
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vpsubq  ymm2, ymm10, ymm6
        mov     rdx, r15
        mulx    rbx, rax, rcx
        add     r8, rax
        vpsubq  ymm2, ymm2, ymm8
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14-48]
        add     r9, rax
        vpaddq  ymm2, ymm2, ymm7
        adc     r12, rbx
        mov     rdx, qword ptr [r14-56]
        vpaddq  ymm2, ymm2, [rdi+4960]
        mulx    rbx, rax, rdx
        add     r10, rax
        adc     r13, rbx
        vpsubq  ymm2, ymm2, [rdi+4768]
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        vpsubq  ymm2, ymm2, [rdi+4832]
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vmovdqu ymm3, [rdi+4896]
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        mov     rcx, qword ptr [r14-24]
        vpermq  ymm3, ymm3, 0xd2
        add     rcx, rcx
        mov     r15, qword ptr [r14-16]
        add     r15, r15
        vpsllvq ymm3, ymm3, [rdi+5920]
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vpaddq  ymm2, ymm2, ymm3
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vpsubq  ymm1, ymm9, ymm6
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14-16]
        vpsubq  ymm1, ymm1, ymm7
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14-24]
        vpaddq  ymm1, ymm1, [rdi+4768]
        mulx    rbx, rax, rdx
        add     r10, rax
        vpaddq  ymm3, ymm8, [rdi+5088]
        adc     r13, rbx
        mov     qword ptr [rsi+0], r8
        mov     qword ptr [rsi+32], r11
        vpsubq  ymm3, ymm3, [rdi+4832]
        mov     qword ptr [rsi+8], r9
        mov     qword ptr [rsi+40], r12
        mov     qword ptr [rsi+16], r10
        vpsubq  ymm3, ymm3, [rdi+4896]
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        vpermq  ymm3, ymm3, 0xd2
        mov     rcx, qword ptr [r14+8]
        add     rcx, rcx
        mov     r15, qword ptr [r14+16]
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpaddq  ymm1, ymm1, ymm3
        mulx    r13, r10, r15
        mov     rdx, r15
        vpsubq  ymm3, ymm11, ymm7
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        vpsubq  ymm3, ymm3, ymm8
        mulx    rbx, rax, qword ptr [r14+16]
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm3, ymm3, [rdi+5024]
        mov     rdx, qword ptr [r14+8]
        mulx    rbx, rax, rdx
        vpsubq  ymm3, ymm3, [rdi+4768]
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi+64], r8
        vpsubq  ymm3, ymm3, [rdi+4896]
        mov     qword ptr [rsi+96], r11
        mov     qword ptr [rsi+72], r9
        mov     qword ptr [rsi+104], r12
        vpaddq  ymm3, ymm3, [rdi+4832]
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vpermq  ymm3, ymm3, 0xd2
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        mov     rcx, qword ptr [r14+40]
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     rcx, rcx
        mov     r15, qword ptr [r14+48]
        add     r15, r15
        vpaddq  ymm0, ymm6, ymm3
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vpaddq  ymm0, ymm0, [rdi+6048]
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vpaddq  ymm1, ymm1, [rdi+6080]
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14+48]
        vpaddq  ymm2, ymm2, [rdi+6112]
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14+40]
        vpsrlq  ymm3, ymm0, 58
        mulx    rbx, rax, rdx
        add     r10, rax
        vpand   ymm0, ymm0, [rdi+5888]
        adc     r13, rbx
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vpsrlq  ymm4, ymm1, 58
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        vpand   ymm1, ymm1, [rdi+5888]
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14+64]
        vpsrlq  ymm5, ymm2, 58
        mov     rcx, qword ptr [r14+72]
        add     rcx, rcx
        mov     r15, qword ptr [r14+80]
        vpand   ymm2, ymm2, [rdi+5888]
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpaddq  ymm1, ymm1, ymm3
        mulx    r13, r10, r15
        mov     rdx, r15
        vpaddq  ymm2, ymm2, ymm4
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        vpermq  ymm5, ymm5, 0xd2
        mulx    rbx, rax, qword ptr [r14+80]
        add     r9, rax
        adc     r12, rbx
        vpsllvq ymm5, ymm5, [rdi+5920]
        mov     rdx, qword ptr [r14+72]
        mulx    rbx, rax, rdx
        vpaddq  ymm0, ymm0, ymm5
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi-64], r8
        vmovdqu [rdi+2016], ymm0
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vmovdqu [rdi+2048], ymm1
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+2080], ymm2
        lea     r14, [rdi+4064]
        lea     r15, [rdi+3872]
        lea     rsi, [rdi+5632]
        vmovdqu ymm6, [rdi+5120]
        mov     rdx, qword ptr [r14-96]
        mulx    r11, r8, qword ptr [r15-96]
        mulx    r12, r9, qword ptr [r15-88]
        vpsrlq  ymm6, ymm6, 6
        mulx    r13, r10, qword ptr [r15-80]
        mov     rdx, qword ptr [r14-88]
        vmovdqu ymm7, [rdi+5184]
        mulx    rbx, rax, qword ptr [r15-96]
        add     r9, rax
        adc     r12, rbx
        vpsrlq  ymm7, ymm7, 6
        mulx    rbx, rax, qword ptr [r15-88]
        add     r10, rax
        adc     r13, rbx
        vmovdqu ymm8, [rdi+5248]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-80]
        vpsrlq  ymm8, ymm8, 6
        add     r8, rax
        adc     r11, rbx
        mov     rdx, qword ptr [r14-80]
        vmovdqu ymm9, [rdi+5312]
        mulx    rbx, rax, qword ptr [r15-96]
        add     r10, rax
        vpsrlq  ymm9, ymm9, 6
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-88]
        vmovdqu ymm10, [rdi+5376]
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-80]
        vpsrlq  ymm10, ymm10, 6
        add     r9, rax
        adc     r12, rbx
        vmovdqu ymm11, [rdi+5440]
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        vpsrlq  ymm11, ymm11, 6
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        vpsubq  ymm2, ymm10, ymm6
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14-64]
        mulx    r11, r8, qword ptr [r15-64]
        vpsubq  ymm2, ymm2, ymm8
        mulx    r12, r9, qword ptr [r15-56]
        mulx    r13, r10, qword ptr [r15-48]
        mov     rdx, qword ptr [r14-56]
        vpaddq  ymm2, ymm2, ymm7
        mulx    rbx, rax, qword ptr [r15-64]
        add     r9, rax
        vpaddq  ymm2, ymm2, [rdi+5344]
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-56]
        add     r10, rax
        vpsubq  ymm2, ymm2, [rdi+5152]
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-48]
        vpsubq  ymm2, ymm2, [rdi+5216]
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm3, [rdi+5280]
        mov     rdx, qword ptr [r14-48]
        mulx    rbx, rax, qword ptr [r15-64]
        add     r10, rax
        vpermq  ymm3, ymm3, 0xd2
        adc     r13, rbx
        add     rdx, rdx
        vpsllvq ymm3, ymm3, [rdi+5920]
        mulx    rbx, rax, qword ptr [r15-56]
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm2, ymm2, ymm3
        mulx    rbx, rax, qword ptr [r15-48]
        add     r9, rax
        adc     r12, rbx
        vpsubq  ymm1, ymm9, ymm6
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vpsubq  ymm1, ymm1, ymm7
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vpaddq  ymm1, ymm1, [rdi+5152]
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        vpaddq  ymm3, ymm8, [rdi+5472]
        mulx    r11, r8, qword ptr [r15-32]
        mulx    r12, r9, qword ptr [r15-24]
        mulx    r13, r10, qword ptr [r15-16]
        vpsubq  ymm3, ymm3, [rdi+5216]
        mov     rdx, qword ptr [r14-24]
        mulx    rbx, rax, qword ptr [r15-32]
        add     r9, rax
        vpsubq  ymm3, ymm3, [rdi+5280]
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-24]
        vpermq  ymm3, ymm3, 0xd2
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpsllvq ymm3, ymm3, [rdi+5920]
        mulx    rbx, rax, qword ptr [r15-16]
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm1, ymm1, ymm3
        mov     rdx, qword ptr [r14-16]
        mulx    rbx, rax, qword ptr [r15-32]
        vpsubq  ymm3, ymm11, ymm7
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpsubq  ymm3, ymm3, ymm8
        mulx    rbx, rax, qword ptr [r15-24]
        add     r8, rax
        vpaddq  ymm3, ymm3, [rdi+5408]
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-16]
        add     r9, rax
        vpsubq  ymm3, ymm3, [rdi+5152]
        adc     r12, rbx
        mov     qword ptr [rsi+0], r8
        mov     qword ptr [rsi+32], r11
        vpsubq  ymm3, ymm3, [rdi+5280]
        mov     qword ptr [rsi+8], r9
        mov     qword ptr [rsi+40], r12
        vpaddq  ymm3, ymm3, [rdi+5216]
        mov     qword ptr [rsi+16], r10
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        vpermq  ymm3, ymm3, 0xd2
        mulx    r11, r8, qword ptr [r15+0]
        mulx    r12, r9, qword ptr [r15+8]
        vpsllvq ymm3, ymm3, [rdi+5920]
        mulx    r13, r10, qword ptr [r15+16]
        mov     rdx, qword ptr [r14+8]
        mulx    rbx, rax, qword ptr [r15+0]
        vpaddq  ymm0, ymm6, ymm3
        add     r9, rax
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+8]
        vpsubq  ymm0, ymm0, [rdi+1920]
        add     r10, rax
        adc     r13, rbx
        vpsubq  ymm1, ymm1, [rdi+1952]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+16]
        add     r8, rax
        vpsubq  ymm2, ymm2, [rdi+1984]
        adc     r11, rbx
        mov     rdx, qword ptr [r14+16]
        vmovdqu ymm4, [rdi+2016]
        mulx    rbx, rax, qword ptr [r15+0]
        add     r10, rax
        adc     r13, rbx
        vpsllq  ymm3, ymm4, 3
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+8]
        add     r8, rax
        vpsubq  ymm0, ymm0, ymm3
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+16]
        vpsllq  ymm3, ymm4, 4
        add     r9, rax
        adc     r12, rbx
        mov     qword ptr [rsi+64], r8
        vpsubq  ymm0, ymm0, ymm3
        mov     qword ptr [rsi+96], r11
        mov     qword ptr [rsi+72], r9
        mov     qword ptr [rsi+104], r12
        vmovdqu ymm4, [rdi+2048]
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vpsllq  ymm3, ymm4, 3
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        mulx    r11, r8, qword ptr [r15+32]
        vpsubq  ymm1, ymm1, ymm3
        mulx    r12, r9, qword ptr [r15+40]
        mulx    r13, r10, qword ptr [r15+48]
        vpsllq  ymm3, ymm4, 4
        mov     rdx, qword ptr [r14+40]
        mulx    rbx, rax, qword ptr [r15+32]
        add     r9, rax
        vpsubq  ymm1, ymm1, ymm3
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+40]
        add     r10, rax
        vmovdqu ymm4, [rdi+2080]
        adc     r13, rbx
        add     rdx, rdx
        vpsllq  ymm3, ymm4, 3
        mulx    rbx, rax, qword ptr [r15+48]
        add     r8, rax
        adc     r11, rbx
        vpsubq  ymm2, ymm2, ymm3
        mov     rdx, qword ptr [r14+48]
        mulx    rbx, rax, qword ptr [r15+32]
        vpsllq  ymm3, ymm4, 4
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpsubq  ymm2, ymm2, ymm3
        mulx    rbx, rax, qword ptr [r15+40]
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm0, ymm0, [rdi+6528]
        mulx    rbx, rax, qword ptr [r15+48]
        add     r9, rax
        vpaddq  ymm1, ymm1, [rdi+6560]
        adc     r12, rbx
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vpaddq  ymm2, ymm2, [rdi+6592]
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        vpsrlq  ymm3, ymm0, 58
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14+64]
        vpand   ymm0, ymm0, [rdi+5888]
        mulx    r11, r8, qword ptr [r15+64]
        mulx    r12, r9, qword ptr [r15+72]
        mulx    r13, r10, qword ptr [r15+80]
        vpsrlq  ymm4, ymm1, 58
        mov     rdx, qword ptr [r14+72]
        mulx    rbx, rax, qword ptr [r15+64]
        vpand   ymm1, ymm1, [rdi+5888]
        add     r9, rax
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+72]
        vpsrlq  ymm5, ymm2, 58
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpand   ymm2, ymm2, [rdi+5888]
        mulx    rbx, rax, qword ptr [r15+80]
        add     r8, rax
        vpaddq  ymm1, ymm1, ymm3
        adc     r11, rbx
        mov     rdx, qword ptr [r14+80]
        mulx    rbx, rax, qword ptr [r15+64]
        vpaddq  ymm2, ymm2, ymm4
        add     r10, rax
        adc     r13, rbx
        vpermq  ymm5, ymm5, 0xd2
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+72]
        add     r8, rax
        vpsllvq ymm5, ymm5, [rdi+5920]
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+80]
        add     r9, rax
        vpaddq  ymm0, ymm0, ymm5
        adc     r12, rbx
        mov     qword ptr [rsi-64], r8
        vmovdqu [rdi+768], ymm0
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vmovdqu [rdi+800], ymm1
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+832], ymm2
        lea     r14, [rdi+3488]
        lea     r15, [rdi+3104]
        vmovdqu ymm0, [rdi+2016]
        lea     rsi, [rdi+4480]
        vmovdqu ymm1, [rdi+2048]
        mov     rdx, qword ptr [r14-96]
        mulx    r11, r8, qword ptr [r15-96]
        vmovdqu ymm2, [rdi+2080]
        mulx    r12, r9, qword ptr [r15-88]
        vmovdqa ymm4, ymm0
        mulx    r13, r10, qword ptr [r15-80]
        vpsllq  ymm0, ymm4, 2
        mov     rdx, qword ptr [r14-88]
        mulx    rbx, rax, qword ptr [r15-96]
        vpsllq  ymm3, ymm4, 3
        add     r9, rax
        vpaddq  ymm0, ymm0, ymm3
        adc     r12, rbx
        vmovdqa ymm4, ymm1
        mulx    rbx, rax, qword ptr [r15-88]
        add     r10, rax
        vpsllq  ymm1, ymm4, 2
        adc     r13, rbx
        vpsllq  ymm3, ymm4, 3
        add     rdx, rdx
        vpaddq  ymm1, ymm1, ymm3
        mulx    rbx, rax, qword ptr [r15-80]
        add     r8, rax
        vmovdqa ymm4, ymm2
        adc     r11, rbx
        vpsllq  ymm2, ymm4, 2
        mov     rdx, qword ptr [r14-80]
        vpsllq  ymm3, ymm4, 3
        mulx    rbx, rax, qword ptr [r15-96]
        add     r10, rax
        vpaddq  ymm2, ymm2, ymm3
        adc     r13, rbx
        vpsubq  ymm0, ymm0, [rdi+768]
        add     rdx, rdx
        vpsubq  ymm1, ymm1, [rdi+800]
        mulx    rbx, rax, qword ptr [r15-88]
        add     r8, rax
        vpsubq  ymm2, ymm2, [rdi+832]
        adc     r11, rbx
        vpaddq  ymm0, ymm0, [rdi+5952]
        mulx    rbx, rax, qword ptr [r15-80]
        add     r9, rax
        vpaddq  ymm1, ymm1, [rdi+5984]
        adc     r12, rbx
        vpaddq  ymm2, ymm2, [rdi+6016]
        mov     qword ptr [rsi-128], r8
        vpsrlq  ymm3, ymm0, 58
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        vpand   ymm0, ymm0, [rdi+5888]
        mov     qword ptr [rsi-88], r12
        vpsrlq  ymm4, ymm1, 58
        mov     qword ptr [rsi-112], r10
        vpand   ymm1, ymm1, [rdi+5888]
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14-64]
        vpsrlq  ymm5, ymm2, 58
        mulx    r11, r8, qword ptr [r15-64]
        vpand   ymm2, ymm2, [rdi+5888]
        mulx    r12, r9, qword ptr [r15-56]
        vpaddq  ymm1, ymm1, ymm3
        mulx    r13, r10, qword ptr [r15-48]
        mov     rdx, qword ptr [r14-56]
        vpaddq  ymm2, ymm2, ymm4
        mulx    rbx, rax, qword ptr [r15-64]
        vpermq  ymm5, ymm5, 0xd2
        add     r9, rax
        vpsllvq ymm5, ymm5, [rdi+5920]
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-56]
        vpaddq  ymm0, ymm0, ymm5
        add     r10, rax
        vmovdqu [rdi+2112], ymm0
        adc     r13, rbx
        vmovdqu [rdi+2144], ymm1
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-48]
        vmovdqu [rdi+2176], ymm2
        add     r8, rax
        vpsllq  ymm3, ymm0, 3
        adc     r11, rbx
        mov     rdx, qword ptr [r14-48]
        vpsllq  ymm4, ymm1, 3
        mulx    rbx, rax, qword ptr [r15-64]
        vpsllq  ymm5, ymm2, 3
        add     r10, rax
        vmovdqu [rdi+2816], ymm3
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu [rdi+2848], ymm4
        mulx    rbx, rax, qword ptr [r15-56]
        vmovdqu [rdi+2880], ymm5
        add     r8, rax
        vpaddq  ymm6, ymm3, ymm4
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-48]
        vmovdqu [rdi+2912], ymm6
        add     r9, rax
        vpaddq  ymm6, ymm3, ymm5
        adc     r12, rbx
        vmovdqu [rdi+2944], ymm6
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vpaddq  ymm6, ymm4, ymm5
        mov     qword ptr [rsi-56], r9
        vmovdqu [rdi+2976], ymm6
        mov     qword ptr [rsi-24], r12
        vmovdqu ymm6, [rdi+5504]
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vpsrlq  ymm6, ymm6, 6
        mov     rdx, qword ptr [r14-32]
        vmovdqu ymm7, [rdi+5568]
        mulx    r11, r8, qword ptr [r15-32]
        vpsrlq  ymm7, ymm7, 6
        mulx    r12, r9, qword ptr [r15-24]
        mulx    r13, r10, qword ptr [r15-16]
        vmovdqu ymm8, [rdi+5632]
        mov     rdx, qword ptr [r14-24]
        vpsrlq  ymm8, ymm8, 6
        mulx    rbx, rax, qword ptr [r15-32]
        vmovdqu ymm9, [rdi+5696]
        add     r9, rax
        adc     r12, rbx
        vpsrlq  ymm9, ymm9, 6
        mulx    rbx, rax, qword ptr [r15-24]
        vmovdqu ymm10, [rdi+5760]
        add     r10, rax
        adc     r13, rbx
        vpsrlq  ymm10, ymm10, 6
        add     rdx, rdx
        vmovdqu ymm11, [rdi+5824]
        mulx    rbx, rax, qword ptr [r15-16]
        vpsrlq  ymm11, ymm11, 6
        add     r8, rax
        adc     r11, rbx
        vpsubq  ymm2, ymm10, ymm6
        mov     rdx, qword ptr [r14-16]
        vpsubq  ymm2, ymm2, ymm8
        mulx    rbx, rax, qword ptr [r15-32]
        vpaddq  ymm2, ymm2, ymm7
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm2, ymm2, [rdi+5728]
        add     rdx, rdx
        vpsubq  ymm2, ymm2, [rdi+5536]
        mulx    rbx, rax, qword ptr [r15-24]
        vpsubq  ymm2, ymm2, [rdi+5600]
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm3, [rdi+5664]
        mulx    rbx, rax, qword ptr [r15-16]
        vpermq  ymm3, ymm3, 0xd2
        add     r9, rax
        vpsllvq ymm3, ymm3, [rdi+5920]
        adc     r12, rbx
        mov     qword ptr [rsi+0], r8
        vpaddq  ymm2, ymm2, ymm3
        mov     qword ptr [rsi+32], r11
        vpsubq  ymm1, ymm9, ymm6
        mov     qword ptr [rsi+8], r9
        vpsubq  ymm1, ymm1, ymm7
        mov     qword ptr [rsi+40], r12
        mov     qword ptr [rsi+16], r10
        vpaddq  ymm1, ymm1, [rdi+5536]
        mov     qword ptr [rsi+48], r13
        vpaddq  ymm3, ymm8, [rdi+5856]
        mov     rdx, qword ptr [r14+0]
        mulx    r11, r8, qword ptr [r15+0]
        vpsubq  ymm3, ymm3, [rdi+5600]
        mulx    r12, r9, qword ptr [r15+8]
        vpsubq  ymm3, ymm3, [rdi+5664]
        mulx    r13, r10, qword ptr [r15+16]
        vpermq  ymm3, ymm3, 0xd2
        mov     rdx, qword ptr [r14+8]
        mulx    rbx, rax, qword ptr [r15+0]
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     r9, rax
        vpaddq  ymm1, ymm1, ymm3
        adc     r12, rbx
        vpsubq  ymm3, ymm11, ymm7
        mulx    rbx, rax, qword ptr [r15+8]
        add     r10, rax
        vpsubq  ymm3, ymm3, ymm8
        adc     r13, rbx
        vpaddq  ymm3, ymm3, [rdi+5792]
        add     rdx, rdx
        vpsubq  ymm3, ymm3, [rdi+5536]
        mulx    rbx, rax, qword ptr [r15+16]
        add     r8, rax
        vpsubq  ymm3, ymm3, [rdi+5664]
        adc     r11, rbx
        vpaddq  ymm3, ymm3, [rdi+5600]
        mov     rdx, qword ptr [r14+16]
        vpermq  ymm3, ymm3, 0xd2
        mulx    rbx, rax, qword ptr [r15+0]
        add     r10, rax
        vpsllvq ymm3, ymm3, [rdi+5920]
        adc     r13, rbx
        vpaddq  ymm0, ymm6, ymm3
        add     rdx, rdx
        vpaddq  ymm0, ymm0, [rdi+6048]
        mulx    rbx, rax, qword ptr [r15+8]
        add     r8, rax
        vpaddq  ymm1, ymm1, [rdi+6080]
        adc     r11, rbx
        vpaddq  ymm2, ymm2, [rdi+6112]
        mulx    rbx, rax, qword ptr [r15+16]
        add     r9, rax
        vpsrlq  ymm3, ymm0, 58
        adc     r12, rbx
        vpand   ymm0, ymm0, [rdi+5888]
        mov     qword ptr [rsi+64], r8
        vpsrlq  ymm4, ymm1, 58
        mov     qword ptr [rsi+96], r11
        mov     qword ptr [rsi+72], r9
        vpand   ymm1, ymm1, [rdi+5888]
        mov     qword ptr [rsi+104], r12
        vpsrlq  ymm5, ymm2, 58
        mov     qword ptr [rsi+80], r10
        vpand   ymm2, ymm2, [rdi+5888]
        mov     qword ptr [rsi+112], r13
        add     rsi, 256
        vpaddq  ymm1, ymm1, ymm3
        mov     rdx, qword ptr [r14+32]
        vpaddq  ymm2, ymm2, ymm4
        mulx    r11, r8, qword ptr [r15+32]
        vpermq  ymm5, ymm5, 0xd2
        mulx    r12, r9, qword ptr [r15+40]
        mulx    r13, r10, qword ptr [r15+48]
        vpsllvq ymm5, ymm5, [rdi+5920]
        mov     rdx, qword ptr [r14+40]
        vpaddq  ymm0, ymm0, ymm5
        mulx    rbx, rax, qword ptr [r15+32]
        vmovdqu [rdi+2208], ymm0
        add     r9, rax
        adc     r12, rbx
        vmovdqu [rdi+2240], ymm1
        mulx    rbx, rax, qword ptr [r15+40]
        vmovdqu [rdi+2272], ymm2
        add     r10, rax
        vmovdqu ymm0, [rdi+768]
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu ymm1, [rdi+800]
        mulx    rbx, rax, qword ptr [r15+48]
        vmovdqu ymm2, [rdi+832]
        add     r8, rax
        vmovdqa ymm4, ymm0
        adc     r11, rbx
        mov     rdx, qword ptr [r14+48]
        vpsllq  ymm3, ymm4, 1
        mulx    rbx, rax, qword ptr [r15+32]
        vpaddq  ymm0, ymm0, ymm3
        add     r10, rax
        adc     r13, rbx
        vmovdqa ymm4, ymm1
        add     rdx, rdx
        vpsllq  ymm3, ymm4, 1
        mulx    rbx, rax, qword ptr [r15+40]
        vpaddq  ymm1, ymm1, ymm3
        add     r8, rax
        adc     r11, rbx
        vmovdqa ymm4, ymm2
        mulx    rbx, rax, qword ptr [r15+48]
        vpsllq  ymm3, ymm4, 1
        add     r9, rax
        vpaddq  ymm2, ymm2, ymm3
        adc     r12, rbx
        mov     qword ptr [rsi-128], r8
        vpaddq  ymm0, ymm0, [rdi+6144]
        mov     qword ptr [rsi-96], r11
        vpaddq  ymm1, ymm1, [rdi+6176]
        mov     qword ptr [rsi-120], r9
        vpaddq  ymm2, ymm2, [rdi+6208]
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        vpsrlq  ymm3, ymm0, 58
        mov     qword ptr [rsi-80], r13
        vpand   ymm0, ymm0, [rdi+5888]
        mov     rdx, qword ptr [r14+64]
        vpsrlq  ymm4, ymm1, 58
        mulx    r11, r8, qword ptr [r15+64]
        mulx    r12, r9, qword ptr [r15+72]
        vpand   ymm1, ymm1, [rdi+5888]
        mulx    r13, r10, qword ptr [r15+80]
        vpsrlq  ymm5, ymm2, 58
        mov     rdx, qword ptr [r14+72]
        vpand   ymm2, ymm2, [rdi+5888]
        mulx    rbx, rax, qword ptr [r15+64]
        add     r9, rax
        vpaddq  ymm1, ymm1, ymm3
        adc     r12, rbx
        vpaddq  ymm2, ymm2, ymm4
        mulx    rbx, rax, qword ptr [r15+72]
        add     r10, rax
        vpermq  ymm5, ymm5, 0xd2
        adc     r13, rbx
        vpsllvq ymm5, ymm5, [rdi+5920]
        add     rdx, rdx
        vpaddq  ymm0, ymm0, ymm5
        mulx    rbx, rax, qword ptr [r15+80]
        add     r8, rax
        vmovdqu [rdi+2304], ymm0
        adc     r11, rbx
        vmovdqu [rdi+2336], ymm1
        mov     rdx, qword ptr [r14+80]
        vmovdqu [rdi+2368], ymm2
        mulx    rbx, rax, qword ptr [r15+64]
        add     r10, rax
        vpsllq  ymm3, ymm0, 3
        adc     r13, rbx
        vpsllq  ymm4, ymm1, 3
        add     rdx, rdx
        vpsllq  ymm5, ymm2, 3
        mulx    rbx, rax, qword ptr [r15+72]
        add     r8, rax
        vmovdqu [rdi+3584], ymm3
        adc     r11, rbx
        vmovdqu [rdi+3616], ymm4
        mulx    rbx, rax, qword ptr [r15+80]
        vmovdqu [rdi+3648], ymm5
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm6, ymm3, ymm4
        mov     qword ptr [rsi-64], r8
        vmovdqu [rdi+3680], ymm6
        mov     qword ptr [rsi-32], r11
        vpaddq  ymm6, ymm3, ymm5
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vmovdqu [rdi+3712], ymm6
        mov     qword ptr [rsi-48], r10
        vpaddq  ymm6, ymm4, ymm5
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+3744], ymm6
        lea     r14, [rdi+4256]
        lea     r15, [rdi+2912]
        lea     rsi, [rdi+4864]
        vmovdqu ymm0, [rdi+2112]
        mov     rdx, qword ptr [r14-96]
        mulx    r11, r8, qword ptr [r15-96]
        vmovdqu ymm1, [rdi+2144]
        mulx    r12, r9, qword ptr [r15-88]
        mulx    r13, r10, qword ptr [r15-80]
        vmovdqu ymm2, [rdi+2176]
        mov     rdx, qword ptr [r14-88]
        mulx    rbx, rax, qword ptr [r15-96]
        vpaddq  ymm0, ymm0, [rdi+1920]
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm1, ymm1, [rdi+1952]
        mulx    rbx, rax, qword ptr [r15-88]
        add     r10, rax
        vpaddq  ymm2, ymm2, [rdi+1984]
        adc     r13, rbx
        add     rdx, rdx
        vpaddq  ymm0, ymm0, [rdi+6144]
        mulx    rbx, rax, qword ptr [r15-80]
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm1, ymm1, [rdi+6176]
        mov     rdx, qword ptr [r14-80]
        mulx    rbx, rax, qword ptr [r15-96]
        vpaddq  ymm2, ymm2, [rdi+6208]
        add     r10, rax
        adc     r13, rbx
        vpsrlq  ymm3, ymm0, 58
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-88]
        vpand   ymm0, ymm0, [rdi+5888]
        add     r8, rax
        adc     r11, rbx
        vpsrlq  ymm4, ymm1, 58
        mulx    rbx, rax, qword ptr [r15-80]
        add     r9, rax
        vpand   ymm1, ymm1, [rdi+5888]
        adc     r12, rbx
        mov     qword ptr [rsi-128], r8
        vpsrlq  ymm5, ymm2, 58
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        vpand   ymm2, ymm2, [rdi+5888]
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vpaddq  ymm1, ymm1, ymm3
        mov     rdx, qword ptr [r14-64]
        mulx    r11, r8, qword ptr [r15-64]
        vpaddq  ymm2, ymm2, ymm4
        mulx    r12, r9, qword ptr [r15-56]
        mulx    r13, r10, qword ptr [r15-48]
        vpermq  ymm5, ymm5, 0xd2
        mov     rdx, qword ptr [r14-56]
        mulx    rbx, rax, qword ptr [r15-64]
        vpsllvq ymm5, ymm5, [rdi+5920]
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm0, ymm0, ymm5
        mulx    rbx, rax, qword ptr [r15-56]
        add     r10, rax
        vmovdqu [rdi+2400], ymm0
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu [rdi+2432], ymm1
        mulx    rbx, rax, qword ptr [r15-48]
        add     r8, rax
        vmovdqu [rdi+2464], ymm2
        adc     r11, rbx
        mov     rdx, qword ptr [r14-48]
        mulx    rbx, rax, qword ptr [r15-64]
        vpsllq  ymm3, ymm0, 3
        add     r10, rax
        adc     r13, rbx
        vpsllq  ymm4, ymm1, 3
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-56]
        vpsllq  ymm5, ymm2, 3
        add     r8, rax
        adc     r11, rbx
        vmovdqu [rdi+3200], ymm3
        mulx    rbx, rax, qword ptr [r15-48]
        add     r9, rax
        vmovdqu [rdi+3232], ymm4
        adc     r12, rbx
        mov     qword ptr [rsi-64], r8
        vmovdqu [rdi+3264], ymm5
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        vpaddq  ymm6, ymm3, ymm4
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+3296], ymm6
        mov     rdx, qword ptr [r14-32]
        mulx    r11, r8, qword ptr [r15-32]
        vpaddq  ymm6, ymm3, ymm5
        mulx    r12, r9, qword ptr [r15-24]
        mulx    r13, r10, qword ptr [r15-16]
        vmovdqu [rdi+3328], ymm6
        mov     rdx, qword ptr [r14-24]
        mulx    rbx, rax, qword ptr [r15-32]
        vpaddq  ymm6, ymm4, ymm5
        add     r9, rax
        adc     r12, rbx
        vmovdqu [rdi+3360], ymm6
        mulx    rbx, rax, qword ptr [r15-24]
        add     r10, rax
        vmovdqu ymm6, [rdi+4352]
        adc     r13, rbx
        add     rdx, rdx
        vpsrlq  ymm6, ymm6, 6
        mulx    rbx, rax, qword ptr [r15-16]
        add     r8, rax
        vmovdqu ymm7, [rdi+4416]
        adc     r11, rbx
        mov     rdx, qword ptr [r14-16]
        mulx    rbx, rax, qword ptr [r15-32]
        vpsrlq  ymm7, ymm7, 6
        add     r10, rax
        adc     r13, rbx
        vmovdqu ymm8, [rdi+4480]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-24]
        vpsrlq  ymm8, ymm8, 6
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm9, [rdi+4544]
        mulx    rbx, rax, qword ptr [r15-16]
        add     r9, rax
        vpsrlq  ymm9, ymm9, 6
        adc     r12, rbx
        mov     qword ptr [rsi+0], r8
        vmovdqu ymm10, [rdi+4608]
        mov     qword ptr [rsi+32], r11
        mov     qword ptr [rsi+8], r9
        vpsrlq  ymm10, ymm10, 6
        mov     qword ptr [rsi+40], r12
        mov     qword ptr [rsi+16], r10
        vmovdqu ymm11, [rdi+4672]
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        mulx    r11, r8, qword ptr [r15+0]
        vpsrlq  ymm11, ymm11, 6
        mulx    r12, r9, qword ptr [r15+8]
        mulx    r13, r10, qword ptr [r15+16]
        vpsubq  ymm2, ymm10, ymm6
        mov     rdx, qword ptr [r14+8]
        mulx    rbx, rax, qword ptr [r15+0]
        vpsubq  ymm2, ymm2, ymm8
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm2, ymm2, ymm7
        mulx    rbx, rax, qword ptr [r15+8]
        add     r10, rax
        vpaddq  ymm2, ymm2, [rdi+4576]
        adc     r13, rbx
        add     rdx, rdx
        vpsubq  ymm2, ymm2, [rdi+4384]
        mulx    rbx, rax, qword ptr [r15+16]
        add     r8, rax
        vpsubq  ymm2, ymm2, [rdi+4448]
        adc     r11, rbx
        mov     rdx, qword ptr [r14+16]
        mulx    rbx, rax, qword ptr [r15+0]
        vmovdqu ymm3, [rdi+4512]
        add     r10, rax
        adc     r13, rbx
        vpermq  ymm3, ymm3, 0xd2
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+8]
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm2, ymm2, ymm3
        mulx    rbx, rax, qword ptr [r15+16]
        add     r9, rax
        vpsubq  ymm1, ymm9, ymm6
        adc     r12, rbx
        mov     qword ptr [rsi+64], r8
        vpsubq  ymm1, ymm1, ymm7
        mov     qword ptr [rsi+96], r11
        mov     qword ptr [rsi+72], r9
        vpaddq  ymm1, ymm1, [rdi+4384]
        mov     qword ptr [rsi+104], r12
        mov     qword ptr [rsi+80], r10
        vpaddq  ymm3, ymm8, [rdi+4704]
        mov     qword ptr [rsi+112], r13
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        vpsubq  ymm3, ymm3, [rdi+4448]
        mulx    r11, r8, qword ptr [r15+32]
        mulx    r12, r9, qword ptr [r15+40]
        vpsubq  ymm3, ymm3, [rdi+4512]
        mulx    r13, r10, qword ptr [r15+48]
        mov     rdx, qword ptr [r14+40]
        vpermq  ymm3, ymm3, 0xd2
        mulx    rbx, rax, qword ptr [r15+32]
        add     r9, rax
        vpsllvq ymm3, ymm3, [rdi+5920]
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+40]
        vpaddq  ymm1, ymm1, ymm3
        add     r10, rax
        adc     r13, rbx
        vpsubq  ymm3, ymm11, ymm7
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+48]
        vpsubq  ymm3, ymm3, ymm8
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm3, ymm3, [rdi+4640]
        mov     rdx, qword ptr [r14+48]
        mulx    rbx, rax, qword ptr [r15+32]
        add     r10, rax
        vpsubq  ymm3, ymm3, [rdi+4384]
        adc     r13, rbx
        add     rdx, rdx
        vpsubq  ymm3, ymm3, [rdi+4512]
        mulx    rbx, rax, qword ptr [r15+40]
        add     r8, rax
        vpaddq  ymm3, ymm3, [rdi+4448]
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+48]
        vpermq  ymm3, ymm3, 0xd2
        add     r9, rax
        adc     r12, rbx
        vpsllvq ymm3, ymm3, [rdi+5920]
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vpaddq  ymm0, ymm6, ymm3
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        vpaddq  ymm0, ymm0, [rdi+6048]
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14+64]
        vpaddq  ymm1, ymm1, [rdi+6080]
        mulx    r11, r8, qword ptr [r15+64]
        mulx    r12, r9, qword ptr [r15+72]
        vpaddq  ymm2, ymm2, [rdi+6112]
        mulx    r13, r10, qword ptr [r15+80]
        mov     rdx, qword ptr [r14+72]
        vpsrlq  ymm3, ymm0, 58
        mulx    rbx, rax, qword ptr [r15+64]
        add     r9, rax
        vpand   ymm0, ymm0, [rdi+5888]
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+72]
        vpsrlq  ymm4, ymm1, 58
        add     r10, rax
        adc     r13, rbx
        vpand   ymm1, ymm1, [rdi+5888]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+80]
        vpsrlq  ymm5, ymm2, 58
        add     r8, rax
        adc     r11, rbx
        vpand   ymm2, ymm2, [rdi+5888]
        mov     rdx, qword ptr [r14+80]
        mulx    rbx, rax, qword ptr [r15+64]
        add     r10, rax
        vpaddq  ymm1, ymm1, ymm3
        adc     r13, rbx
        add     rdx, rdx
        vpaddq  ymm2, ymm2, ymm4
        mulx    rbx, rax, qword ptr [r15+72]
        add     r8, rax
        vpermq  ymm5, ymm5, 0xd2
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+80]
        vpsllvq ymm5, ymm5, [rdi+5920]
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm0, ymm0, ymm5
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vmovdqu [rdi+480], ymm0
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vmovdqu [rdi+512], ymm1
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+544], ymm2
        lea     r14, [rdi+2912]
        lea     r15, [rdi+3296]
        lea     rsi, [rdi+5248]
        vmovdqu ymm6, [rdi+4736]
        mov     rdx, qword ptr [r14-96]
        mulx    r11, r8, qword ptr [r15-96]
        mulx    r12, r9, qword ptr [r15-88]
        vpsrlq  ymm6, ymm6, 6
        mulx    r13, r10, qword ptr [r15-80]
        mov     rdx, qword ptr [r14-88]
        vmovdqu ymm7, [rdi+4800]
        mulx    rbx, rax, qword ptr [r15-96]
        add     r9, rax
        adc     r12, rbx
        vpsrlq  ymm7, ymm7, 6
        mulx    rbx, rax, qword ptr [r15-88]
        add     r10, rax
        vmovdqu ymm8, [rdi+4864]
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-80]
        vpsrlq  ymm8, ymm8, 6
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm9, [rdi+4928]
        mov     rdx, qword ptr [r14-80]
        mulx    rbx, rax, qword ptr [r15-96]
        add     r10, rax
        vpsrlq  ymm9, ymm9, 6
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu ymm10, [rdi+4992]
        mulx    rbx, rax, qword ptr [r15-88]
        add     r8, rax
        adc     r11, rbx
        vpsrlq  ymm10, ymm10, 6
        mulx    rbx, rax, qword ptr [r15-80]
        add     r9, rax
        vmovdqu ymm11, [rdi+5056]
        adc     r12, rbx
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vpsrlq  ymm11, ymm11, 6
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        vpsubq  ymm2, ymm10, ymm6
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14-64]
        vpsubq  ymm2, ymm2, ymm8
        mulx    r11, r8, qword ptr [r15-64]
        mulx    r12, r9, qword ptr [r15-56]
        vpaddq  ymm2, ymm2, ymm7
        mulx    r13, r10, qword ptr [r15-48]
        mov     rdx, qword ptr [r14-56]
        mulx    rbx, rax, qword ptr [r15-64]
        vpaddq  ymm2, ymm2, [rdi+4960]
        add     r9, rax
        adc     r12, rbx
        vpsubq  ymm2, ymm2, [rdi+4768]
        mulx    rbx, rax, qword ptr [r15-56]
        add     r10, rax
        adc     r13, rbx
        vpsubq  ymm2, ymm2, [rdi+4832]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-48]
        vmovdqu ymm3, [rdi+4896]
        add     r8, rax
        adc     r11, rbx
        mov     rdx, qword ptr [r14-48]
        vpermq  ymm3, ymm3, 0xd2
        mulx    rbx, rax, qword ptr [r15-64]
        add     r10, rax
        vpsllvq ymm3, ymm3, [rdi+5920]
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-56]
        vpaddq  ymm2, ymm2, ymm3
        add     r8, rax
        adc     r11, rbx
        vpsubq  ymm1, ymm9, ymm6
        mulx    rbx, rax, qword ptr [r15-48]
        add     r9, rax
        adc     r12, rbx
        vpsubq  ymm1, ymm1, ymm7
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vpaddq  ymm1, ymm1, [rdi+4768]
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vpaddq  ymm3, ymm8, [rdi+5088]
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        vpsubq  ymm3, ymm3, [rdi+4832]
        mulx    r11, r8, qword ptr [r15-32]
        mulx    r12, r9, qword ptr [r15-24]
        mulx    r13, r10, qword ptr [r15-16]
        vpsubq  ymm3, ymm3, [rdi+4896]
        mov     rdx, qword ptr [r14-24]
        mulx    rbx, rax, qword ptr [r15-32]
        vpermq  ymm3, ymm3, 0xd2
        add     r9, rax
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-24]
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm1, ymm1, ymm3
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-16]
        add     r8, rax
        vpsubq  ymm3, ymm11, ymm7
        adc     r11, rbx
        mov     rdx, qword ptr [r14-16]
        vpsubq  ymm3, ymm3, ymm8
        mulx    rbx, rax, qword ptr [r15-32]
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm3, ymm3, [rdi+5024]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-24]
        vpsubq  ymm3, ymm3, [rdi+4768]
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-16]
        vpsubq  ymm3, ymm3, [rdi+4896]
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm3, ymm3, [rdi+4832]
        mov     qword ptr [rsi+0], r8
        mov     qword ptr [rsi+32], r11
        mov     qword ptr [rsi+8], r9
        vpermq  ymm3, ymm3, 0xd2
        mov     qword ptr [rsi+40], r12
        mov     qword ptr [rsi+16], r10
        vpsllvq ymm3, ymm3, [rdi+5920]
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        mulx    r11, r8, qword ptr [r15+0]
        vpaddq  ymm0, ymm6, ymm3
        mulx    r12, r9, qword ptr [r15+8]
        mulx    r13, r10, qword ptr [r15+16]
        mov     rdx, qword ptr [r14+8]
        vmovdqu ymm3, [rdi+2208]
        mulx    rbx, rax, qword ptr [r15+0]
        add     r9, rax
        vpsllq  ymm3, ymm3, 2
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+8]
        add     r10, rax
        vpsubq  ymm0, ymm0, ymm3
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu ymm3, [rdi+2240]
        mulx    rbx, rax, qword ptr [r15+16]
        add     r8, rax
        adc     r11, rbx
        vpsllq  ymm3, ymm3, 2
        mov     rdx, qword ptr [r14+16]
        mulx    rbx, rax, qword ptr [r15+0]
        vpsubq  ymm1, ymm1, ymm3
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu ymm3, [rdi+2272]
        mulx    rbx, rax, qword ptr [r15+8]
        add     r8, rax
        vpsllq  ymm3, ymm3, 2
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+16]
        add     r9, rax
        vpsubq  ymm2, ymm2, ymm3
        adc     r12, rbx
        mov     qword ptr [rsi+64], r8
        vpaddq  ymm0, ymm0, [rdi+6240]
        mov     qword ptr [rsi+96], r11
        mov     qword ptr [rsi+72], r9
        mov     qword ptr [rsi+104], r12
        vpaddq  ymm1, ymm1, [rdi+6272]
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vpaddq  ymm2, ymm2, [rdi+6304]
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        mulx    r11, r8, qword ptr [r15+32]
        vpsrlq  ymm3, ymm0, 58
        mulx    r12, r9, qword ptr [r15+40]
        mulx    r13, r10, qword ptr [r15+48]
        vpand   ymm0, ymm0, [rdi+5888]
        mov     rdx, qword ptr [r14+40]
        mulx    rbx, rax, qword ptr [r15+32]
        add     r9, rax
        vpsrlq  ymm4, ymm1, 58
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+40]
        vpand   ymm1, ymm1, [rdi+5888]
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpsrlq  ymm5, ymm2, 58
        mulx    rbx, rax, qword ptr [r15+48]
        add     r8, rax
        vpand   ymm2, ymm2, [rdi+5888]
        adc     r11, rbx
        mov     rdx, qword ptr [r14+48]
        mulx    rbx, rax, qword ptr [r15+32]
        vpaddq  ymm1, ymm1, ymm3
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm2, ymm2, ymm4
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+40]
        add     r8, rax
        vpermq  ymm5, ymm5, 0xd2
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+48]
        vpsllvq ymm5, ymm5, [rdi+5920]
        add     r9, rax
        adc     r12, rbx
        mov     qword ptr [rsi-128], r8
        vpaddq  ymm0, ymm0, ymm5
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        vmovdqu [rdi+384], ymm0
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vmovdqu [rdi+416], ymm1
        mov     rdx, qword ptr [r14+64]
        mulx    r11, r8, qword ptr [r15+64]
        vmovdqu [rdi+448], ymm2
        mulx    r12, r9, qword ptr [r15+72]
        mulx    r13, r10, qword ptr [r15+80]
        mov     rdx, qword ptr [r14+72]
        vpsllq  ymm3, ymm0, 3
        mulx    rbx, rax, qword ptr [r15+64]
        add     r9, rax
        vpsllq  ymm4, ymm1, 3
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+72]
        add     r10, rax
        vpsllq  ymm5, ymm2, 3
        adc     r13, rbx
        add     rdx, rdx
        vmovdqu [rdi+3968], ymm3
        mulx    rbx, rax, qword ptr [r15+80]
        add     r8, rax
        adc     r11, rbx
        vmovdqu [rdi+4000], ymm4
        mov     rdx, qword ptr [r14+80]
        mulx    rbx, rax, qword ptr [r15+64]
        vmovdqu [rdi+4032], ymm5
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpaddq  ymm6, ymm3, ymm4
        mulx    rbx, rax, qword ptr [r15+72]
        add     r8, rax
        vmovdqu [rdi+4064], ymm6
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+80]
        add     r9, rax
        vpaddq  ymm6, ymm3, ymm5
        adc     r12, rbx
        mov     qword ptr [rsi-64], r8
        vmovdqu [rdi+4096], ymm6
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vpaddq  ymm6, ymm4, ymm5
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+4128], ymm6
        lea     r14, [rdi+4064]
        lea     rsi, [rdi+5632]
        vmovdqu ymm0, [rdi+1824]
        mov     rdx, qword ptr [r14-96]
        mov     rcx, qword ptr [r14-88]
        vmovdqu ymm1, [rdi+1856]
        add     rcx, rcx
        vmovdqu ymm2, [rdi+1888]
        mov     r15, qword ptr [r14-80]
        add     r15, r15
        vpaddq  ymm0, ymm0, [rdi+384]
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpaddq  ymm1, ymm1, [rdi+416]
        mulx    r13, r10, r15
        vpaddq  ymm2, ymm2, [rdi+448]
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vpaddq  ymm0, ymm0, [rdi+6144]
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm1, ymm1, [rdi+6176]
        mulx    rbx, rax, qword ptr [r14-80]
        vpaddq  ymm2, ymm2, [rdi+6208]
        add     r9, rax
        adc     r12, rbx
        vpsrlq  ymm3, ymm0, 58
        mov     rdx, qword ptr [r14-88]
        mulx    rbx, rax, rdx
        vpand   ymm0, ymm0, [rdi+5888]
        add     r10, rax
        vpsrlq  ymm4, ymm1, 58
        adc     r13, rbx
        mov     qword ptr [rsi-128], r8
        vpand   ymm1, ymm1, [rdi+5888]
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        vpsrlq  ymm5, ymm2, 58
        mov     qword ptr [rsi-88], r12
        vpand   ymm2, ymm2, [rdi+5888]
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vpaddq  ymm1, ymm1, ymm3
        mov     rdx, qword ptr [r14-64]
        mov     rcx, qword ptr [r14-56]
        vpaddq  ymm2, ymm2, ymm4
        add     rcx, rcx
        vpermq  ymm5, ymm5, 0xd2
        mov     r15, qword ptr [r14-48]
        add     r15, r15
        vpsllvq ymm5, ymm5, [rdi+5920]
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpaddq  ymm0, ymm0, ymm5
        mulx    r13, r10, r15
        vmovdqu [rdi+2496], ymm0
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vmovdqu [rdi+2528], ymm1
        add     r8, rax
        adc     r11, rbx
        vmovdqu [rdi+2560], ymm2
        mulx    rbx, rax, qword ptr [r14-48]
        vpsllq  ymm3, ymm0, 3
        add     r9, rax
        adc     r12, rbx
        vpsllq  ymm4, ymm1, 3
        mov     rdx, qword ptr [r14-56]
        mulx    rbx, rax, rdx
        vpsllq  ymm5, ymm2, 3
        add     r10, rax
        vmovdqu [rdi+3776], ymm3
        adc     r13, rbx
        mov     qword ptr [rsi-64], r8
        vmovdqu [rdi+3808], ymm4
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        vmovdqu [rdi+3840], ymm5
        mov     qword ptr [rsi-24], r12
        vpaddq  ymm6, ymm3, ymm4
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+3872], ymm6
        mov     rdx, qword ptr [r14-32]
        mov     rcx, qword ptr [r14-24]
        vpaddq  ymm6, ymm3, ymm5
        add     rcx, rcx
        vmovdqu [rdi+3904], ymm6
        mov     r15, qword ptr [r14-16]
        add     r15, r15
        vpaddq  ymm6, ymm4, ymm5
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vmovdqu [rdi+3936], ymm6
        mulx    r13, r10, r15
        vmovdqu ymm6, [rdi+5120]
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vpsrlq  ymm6, ymm6, 6
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm7, [rdi+5184]
        mulx    rbx, rax, qword ptr [r14-16]
        vpsrlq  ymm7, ymm7, 6
        add     r9, rax
        adc     r12, rbx
        vmovdqu ymm8, [rdi+5248]
        mov     rdx, qword ptr [r14-24]
        mulx    rbx, rax, rdx
        vpsrlq  ymm8, ymm8, 6
        add     r10, rax
        vmovdqu ymm9, [rdi+5312]
        adc     r13, rbx
        mov     qword ptr [rsi+0], r8
        vpsrlq  ymm9, ymm9, 6
        mov     qword ptr [rsi+32], r11
        mov     qword ptr [rsi+8], r9
        vmovdqu ymm10, [rdi+5376]
        mov     qword ptr [rsi+40], r12
        vpsrlq  ymm10, ymm10, 6
        mov     qword ptr [rsi+16], r10
        mov     qword ptr [rsi+48], r13
        vmovdqu ymm11, [rdi+5440]
        mov     rdx, qword ptr [r14+0]
        mov     rcx, qword ptr [r14+8]
        vpsrlq  ymm11, ymm11, 6
        add     rcx, rcx
        vpsubq  ymm2, ymm10, ymm6
        mov     r15, qword ptr [r14+16]
        add     r15, r15
        vpsubq  ymm2, ymm2, ymm8
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpaddq  ymm2, ymm2, ymm7
        mulx    r13, r10, r15
        vpaddq  ymm2, ymm2, [rdi+5344]
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vpsubq  ymm2, ymm2, [rdi+5152]
        add     r8, rax
        adc     r11, rbx
        vpsubq  ymm2, ymm2, [rdi+5216]
        mulx    rbx, rax, qword ptr [r14+16]
        vmovdqu ymm3, [rdi+5280]
        add     r9, rax
        adc     r12, rbx
        vpermq  ymm3, ymm3, 0xd2
        mov     rdx, qword ptr [r14+8]
        mulx    rbx, rax, rdx
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     r10, rax
        vpaddq  ymm2, ymm2, ymm3
        adc     r13, rbx
        mov     qword ptr [rsi+64], r8
        vpsubq  ymm1, ymm9, ymm6
        mov     qword ptr [rsi+96], r11
        mov     qword ptr [rsi+72], r9
        vpsubq  ymm1, ymm1, ymm7
        mov     qword ptr [rsi+104], r12
        vpaddq  ymm1, ymm1, [rdi+5152]
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vpaddq  ymm3, ymm8, [rdi+5472]
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        vpsubq  ymm3, ymm3, [rdi+5216]
        mov     rcx, qword ptr [r14+40]
        vpsubq  ymm3, ymm3, [rdi+5280]
        add     rcx, rcx
        mov     r15, qword ptr [r14+48]
        vpermq  ymm3, ymm3, 0xd2
        add     r15, r15
        mulx    r11, r8, rdx
        vpsllvq ymm3, ymm3, [rdi+5920]
        mulx    r12, r9, rcx
        vpaddq  ymm1, ymm1, ymm3
        mulx    r13, r10, r15
        mov     rdx, r15
        vpsubq  ymm3, ymm11, ymm7
        mulx    rbx, rax, rcx
        add     r8, rax
        vpsubq  ymm3, ymm3, ymm8
        adc     r11, rbx
        vpaddq  ymm3, ymm3, [rdi+5408]
        mulx    rbx, rax, qword ptr [r14+48]
        add     r9, rax
        vpsubq  ymm3, ymm3, [rdi+5152]
        adc     r12, rbx
        mov     rdx, qword ptr [r14+40]
        vpsubq  ymm3, ymm3, [rdi+5280]
        mulx    rbx, rax, rdx
        vpaddq  ymm3, ymm3, [rdi+5216]
        add     r10, rax
        adc     r13, rbx
        vpermq  ymm3, ymm3, 0xd2
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vpsllvq ymm3, ymm3, [rdi+5920]
        mov     qword ptr [rsi-120], r9
        vpaddq  ymm0, ymm6, ymm3
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        vpaddq  ymm0, ymm0, [rdi+6048]
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14+64]
        vpaddq  ymm1, ymm1, [rdi+6080]
        mov     rcx, qword ptr [r14+72]
        vpaddq  ymm2, ymm2, [rdi+6112]
        add     rcx, rcx
        mov     r15, qword ptr [r14+80]
        vpsrlq  ymm3, ymm0, 58
        add     r15, r15
        mulx    r11, r8, rdx
        vpand   ymm0, ymm0, [rdi+5888]
        mulx    r12, r9, rcx
        vpsrlq  ymm4, ymm1, 58
        mulx    r13, r10, r15
        mov     rdx, r15
        vpand   ymm1, ymm1, [rdi+5888]
        mulx    rbx, rax, rcx
        add     r8, rax
        vpsrlq  ymm5, ymm2, 58
        adc     r11, rbx
        vpand   ymm2, ymm2, [rdi+5888]
        mulx    rbx, rax, qword ptr [r14+80]
        add     r9, rax
        vpaddq  ymm1, ymm1, ymm3
        adc     r12, rbx
        mov     rdx, qword ptr [r14+72]
        vpaddq  ymm2, ymm2, ymm4
        mulx    rbx, rax, rdx
        vpermq  ymm5, ymm5, 0xd2
        add     r10, rax
        adc     r13, rbx
        vpsllvq ymm5, ymm5, [rdi+5920]
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vpaddq  ymm0, ymm0, ymm5
        mov     qword ptr [rsi-56], r9
        vmovdqu [rdi+2592], ymm0
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vmovdqu [rdi+2624], ymm1
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+2656], ymm2
        lea     r14, [rdi+3872]
        lea     rsi, [rdi+4480]
        mov     rdx, qword ptr [r14-96]
        vmovdqu ymm6, [rdi+5504]
        mov     rcx, qword ptr [r14-88]
        add     rcx, rcx
        vpsrlq  ymm6, ymm6, 6
        mov     r15, qword ptr [r14-80]
        add     r15, r15
        vmovdqu ymm7, [rdi+5568]
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpsrlq  ymm7, ymm7, 6
        mulx    r13, r10, r15
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vmovdqu ymm8, [rdi+5632]
        add     r8, rax
        adc     r11, rbx
        vpsrlq  ymm8, ymm8, 6
        mulx    rbx, rax, qword ptr [r14-80]
        add     r9, rax
        vmovdqu ymm9, [rdi+5696]
        adc     r12, rbx
        mov     rdx, qword ptr [r14-88]
        vpsrlq  ymm9, ymm9, 6
        mulx    rbx, rax, rdx
        add     r10, rax
        vmovdqu ymm10, [rdi+5760]
        adc     r13, rbx
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vpsrlq  ymm10, ymm10, 6
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        vmovdqu ymm11, [rdi+5824]
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vpsrlq  ymm11, ymm11, 6
        mov     rdx, qword ptr [r14-64]
        mov     rcx, qword ptr [r14-56]
        vpsubq  ymm2, ymm10, ymm6
        add     rcx, rcx
        mov     r15, qword ptr [r14-48]
        add     r15, r15
        vpsubq  ymm2, ymm2, ymm8
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        vpaddq  ymm2, ymm2, ymm7
        mulx    r13, r10, r15
        mov     rdx, r15
        vpaddq  ymm2, ymm2, [rdi+5728]
        mulx    rbx, rax, rcx
        add     r8, rax
        vpsubq  ymm2, ymm2, [rdi+5536]
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14-48]
        vpsubq  ymm2, ymm2, [rdi+5600]
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14-56]
        vmovdqu ymm3, [rdi+5664]
        mulx    rbx, rax, rdx
        add     r10, rax
        vpermq  ymm3, ymm3, 0xd2
        adc     r13, rbx
        mov     qword ptr [rsi-64], r8
        vpsllvq ymm3, ymm3, [rdi+5920]
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        vpaddq  ymm2, ymm2, ymm3
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vpsubq  ymm1, ymm9, ymm6
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        mov     rcx, qword ptr [r14-24]
        vpsubq  ymm1, ymm1, ymm7
        add     rcx, rcx
        mov     r15, qword ptr [r14-16]
        vpaddq  ymm1, ymm1, [rdi+5536]
        add     r15, r15
        mulx    r11, r8, rdx
        vpaddq  ymm3, ymm8, [rdi+5856]
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vpsubq  ymm3, ymm3, [rdi+5600]
        mov     rdx, r15
        mulx    rbx, rax, rcx
        add     r8, rax
        vpsubq  ymm3, ymm3, [rdi+5664]
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14-16]
        vpermq  ymm3, ymm3, 0xd2
        add     r9, rax
        adc     r12, rbx
        vpsllvq ymm3, ymm3, [rdi+5920]
        mov     rdx, qword ptr [r14-24]
        mulx    rbx, rax, rdx
        vpaddq  ymm1, ymm1, ymm3
        add     r10, rax
        adc     r13, rbx
        vpsubq  ymm3, ymm11, ymm7
        mov     qword ptr [rsi+0], r8
        mov     qword ptr [rsi+32], r11
        mov     qword ptr [rsi+8], r9
        vpsubq  ymm3, ymm3, ymm8
        mov     qword ptr [rsi+40], r12
        mov     qword ptr [rsi+16], r10
        vpaddq  ymm3, ymm3, [rdi+5792]
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        vpsubq  ymm3, ymm3, [rdi+5536]
        mov     rcx, qword ptr [r14+8]
        add     rcx, rcx
        vpsubq  ymm3, ymm3, [rdi+5664]
        mov     r15, qword ptr [r14+16]
        add     r15, r15
        mulx    r11, r8, rdx
        vpaddq  ymm3, ymm3, [rdi+5600]
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vpermq  ymm3, ymm3, 0xd2
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     r8, rax
        adc     r11, rbx
        vpaddq  ymm0, ymm6, ymm3
        mulx    rbx, rax, qword ptr [r14+16]
        add     r9, rax
        vpaddq  ymm0, ymm0, [rdi+6048]
        adc     r12, rbx
        mov     rdx, qword ptr [r14+8]
        mulx    rbx, rax, rdx
        vpaddq  ymm1, ymm1, [rdi+6080]
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm2, ymm2, [rdi+6112]
        mov     qword ptr [rsi+64], r8
        mov     qword ptr [rsi+96], r11
        vpsrlq  ymm3, ymm0, 58
        mov     qword ptr [rsi+72], r9
        mov     qword ptr [rsi+104], r12
        vpand   ymm0, ymm0, [rdi+5888]
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vpsrlq  ymm4, ymm1, 58
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        mov     rcx, qword ptr [r14+40]
        vpand   ymm1, ymm1, [rdi+5888]
        add     rcx, rcx
        mov     r15, qword ptr [r14+48]
        vpsrlq  ymm5, ymm2, 58
        add     r15, r15
        mulx    r11, r8, rdx
        vpand   ymm2, ymm2, [rdi+5888]
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vpaddq  ymm1, ymm1, ymm3
        mov     rdx, r15
        mulx    rbx, rax, rcx
        add     r8, rax
        vpaddq  ymm2, ymm2, ymm4
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14+48]
        vpermq  ymm5, ymm5, 0xd2
        add     r9, rax
        adc     r12, rbx
        vpsllvq ymm5, ymm5, [rdi+5920]
        mov     rdx, qword ptr [r14+40]
        mulx    rbx, rax, rdx
        vpaddq  ymm0, ymm0, ymm5
        add     r10, rax
        adc     r13, rbx
        vmovdqu [rdi+288], ymm0
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        vmovdqu [rdi+320], ymm1
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        vmovdqu [rdi+352], ymm2
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14+64]
        vpsllq  ymm3, ymm0, 4
        mov     rcx, qword ptr [r14+72]
        add     rcx, rcx
        vpsllq  ymm4, ymm1, 4
        mov     r15, qword ptr [r14+80]
        add     r15, r15
        mulx    r11, r8, rdx
        vpsllq  ymm5, ymm2, 4
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        vmovdqu [rdi+3392], ymm3
        mov     rdx, r15
        mulx    rbx, rax, rcx
        vmovdqu [rdi+3424], ymm4
        add     r8, rax
        adc     r11, rbx
        vmovdqu [rdi+3456], ymm5
        mulx    rbx, rax, qword ptr [r14+80]
        add     r9, rax
        vpaddq  ymm6, ymm3, ymm4
        adc     r12, rbx
        mov     rdx, qword ptr [r14+72]
        mulx    rbx, rax, rdx
        vmovdqu [rdi+3488], ymm6
        add     r10, rax
        adc     r13, rbx
        vpaddq  ymm6, ymm3, ymm5
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vmovdqu [rdi+3520], ymm6
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vpaddq  ymm6, ymm4, ymm5
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+3552], ymm6
        lea     r14, [rdi+3680]
        lea     r15, [rdi+3488]
        lea     rsi, [rdi+4864]
        vmovdqu ymm6, [rdi+4352]
        mov     rdx, qword ptr [r14-96]
        mulx    r11, r8, qword ptr [r15-96]
        vpsrlq  ymm6, ymm6, 6
        mulx    r12, r9, qword ptr [r15-88]
        mulx    r13, r10, qword ptr [r15-80]
        vmovdqu ymm7, [rdi+4416]
        mov     rdx, qword ptr [r14-88]
        mulx    rbx, rax, qword ptr [r15-96]
        add     r9, rax
        vpsrlq  ymm7, ymm7, 6
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-88]
        vmovdqu ymm8, [rdi+4480]
        add     r10, rax
        adc     r13, rbx
        vpsrlq  ymm8, ymm8, 6
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-80]
        add     r8, rax
        vmovdqu ymm9, [rdi+4544]
        adc     r11, rbx
        mov     rdx, qword ptr [r14-80]
        vpsrlq  ymm9, ymm9, 6
        mulx    rbx, rax, qword ptr [r15-96]
        add     r10, rax
        vmovdqu ymm10, [rdi+4608]
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-88]
        vpsrlq  ymm10, ymm10, 6
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm11, [rdi+4672]
        mulx    rbx, rax, qword ptr [r15-80]
        add     r9, rax
        vpsrlq  ymm11, ymm11, 6
        adc     r12, rbx
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        vpsubq  ymm2, ymm10, ymm6
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        vpsubq  ymm2, ymm2, ymm8
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vpaddq  ymm2, ymm2, ymm7
        mov     rdx, qword ptr [r14-64]
        mulx    r11, r8, qword ptr [r15-64]
        mulx    r12, r9, qword ptr [r15-56]
        vpaddq  ymm2, ymm2, [rdi+4576]
        mulx    r13, r10, qword ptr [r15-48]
        mov     rdx, qword ptr [r14-56]
        vpsubq  ymm2, ymm2, [rdi+4384]
        mulx    rbx, rax, qword ptr [r15-64]
        add     r9, rax
        vpsubq  ymm2, ymm2, [rdi+4448]
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15-56]
        add     r10, rax
        vmovdqu ymm3, [rdi+4512]
        adc     r13, rbx
        add     rdx, rdx
        vpermq  ymm3, ymm3, 0xd2
        mulx    rbx, rax, qword ptr [r15-48]
        add     r8, rax
        vpsllvq ymm3, ymm3, [rdi+5920]
        adc     r11, rbx
        mov     rdx, qword ptr [r14-48]
        mulx    rbx, rax, qword ptr [r15-64]
        vpaddq  ymm2, ymm2, ymm3
        add     r10, rax
        adc     r13, rbx
        vpsubq  ymm1, ymm9, ymm6
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-56]
        vpsubq  ymm1, ymm1, ymm7
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-48]
        vpaddq  ymm1, ymm1, [rdi+4384]
        add     r9, rax
        adc     r12, rbx
        vpaddq  ymm3, ymm8, [rdi+4704]
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vpsubq  ymm3, ymm3, [rdi+4448]
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        vpsubq  ymm3, ymm3, [rdi+4512]
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        vpermq  ymm3, ymm3, 0xd2
        mulx    r11, r8, qword ptr [r15-32]
        mulx    r12, r9, qword ptr [r15-24]
        vpsllvq ymm3, ymm3, [rdi+5920]
        mulx    r13, r10, qword ptr [r15-16]
        mov     rdx, qword ptr [r14-24]
        mulx    rbx, rax, qword ptr [r15-32]
        vpaddq  ymm1, ymm1, ymm3
        add     r9, rax
        adc     r12, rbx
        vpsubq  ymm3, ymm11, ymm7
        mulx    rbx, rax, qword ptr [r15-24]
        add     r10, rax
        vpsubq  ymm3, ymm3, ymm8
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15-16]
        vpaddq  ymm3, ymm3, [rdi+4640]
        add     r8, rax
        adc     r11, rbx
        vpsubq  ymm3, ymm3, [rdi+4384]
        mov     rdx, qword ptr [r14-16]
        mulx    rbx, rax, qword ptr [r15-32]
        vpsubq  ymm3, ymm3, [rdi+4512]
        add     r10, rax
        adc     r13, rbx
        add     rdx, rdx
        vpaddq  ymm3, ymm3, [rdi+4448]
        mulx    rbx, rax, qword ptr [r15-24]
        add     r8, rax
        vpermq  ymm3, ymm3, 0xd2
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15-16]
        vpsllvq ymm3, ymm3, [rdi+5920]
        add     r9, rax
        adc     r12, rbx
        mov     qword ptr [rsi+0], r8
        vpaddq  ymm0, ymm6, ymm3
        mov     qword ptr [rsi+32], r11
        mov     qword ptr [rsi+8], r9
        vpsubq  ymm0, ymm0, [rdi+768]
        mov     qword ptr [rsi+40], r12
        mov     qword ptr [rsi+16], r10
        vpsubq  ymm1, ymm1, [rdi+800]
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        mulx    r11, r8, qword ptr [r15+0]
        vpsubq  ymm2, ymm2, [rdi+832]
        mulx    r12, r9, qword ptr [r15+8]
        mulx    r13, r10, qword ptr [r15+16]
        vpsubq  ymm0, ymm0, [rdi+1920]
        mov     rdx, qword ptr [r14+8]
        mulx    rbx, rax, qword ptr [r15+0]
        vpsubq  ymm1, ymm1, [rdi+1952]
        add     r9, rax
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+8]
        vpsubq  ymm2, ymm2, [rdi+1984]
        add     r10, rax
        adc     r13, rbx
        vmovdqu ymm4, [rdi+2016]
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+16]
        vpsllq  ymm3, ymm4, 3
        add     r8, rax
        adc     r11, rbx
        mov     rdx, qword ptr [r14+16]
        vpsubq  ymm0, ymm0, ymm3
        mulx    rbx, rax, qword ptr [r15+0]
        add     r10, rax
        vpsllq  ymm3, ymm4, 4
        adc     r13, rbx
        add     rdx, rdx
        vpsubq  ymm0, ymm0, ymm3
        mulx    rbx, rax, qword ptr [r15+8]
        add     r8, rax
        adc     r11, rbx
        vmovdqu ymm4, [rdi+2048]
        mulx    rbx, rax, qword ptr [r15+16]
        add     r9, rax
        vpsllq  ymm3, ymm4, 3
        adc     r12, rbx
        mov     qword ptr [rsi+64], r8
        vpsubq  ymm1, ymm1, ymm3
        mov     qword ptr [rsi+96], r11
        mov     qword ptr [rsi+72], r9
        mov     qword ptr [rsi+104], r12
        vpsllq  ymm3, ymm4, 4
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        vpsubq  ymm1, ymm1, ymm3
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        vmovdqu ymm4, [rdi+2080]
        mulx    r11, r8, qword ptr [r15+32]
        mulx    r12, r9, qword ptr [r15+40]
        mulx    r13, r10, qword ptr [r15+48]
        vpsllq  ymm3, ymm4, 3
        mov     rdx, qword ptr [r14+40]
        mulx    rbx, rax, qword ptr [r15+32]
        vpsubq  ymm2, ymm2, ymm3
        add     r9, rax
        adc     r12, rbx
        vpsllq  ymm3, ymm4, 4
        mulx    rbx, rax, qword ptr [r15+40]
        add     r10, rax
        adc     r13, rbx
        vpsubq  ymm2, ymm2, ymm3
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+48]
        vpsubq  ymm0, ymm0, [rdi+288]
        add     r8, rax
        adc     r11, rbx
        vpsubq  ymm1, ymm1, [rdi+320]
        mov     rdx, qword ptr [r14+48]
        mulx    rbx, rax, qword ptr [r15+32]
        add     r10, rax
        vpsubq  ymm2, ymm2, [rdi+352]
        adc     r13, rbx
        add     rdx, rdx
        vpsubq  ymm0, ymm0, [rdi+2592]
        mulx    rbx, rax, qword ptr [r15+40]
        add     r8, rax
        vpsubq  ymm1, ymm1, [rdi+2624]
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r15+48]
        add     r9, rax
        vpsubq  ymm2, ymm2, [rdi+2656]
        adc     r12, rbx
        mov     qword ptr [rsi-128], r8
        vpaddq  ymm0, ymm0, [rdi+6624]
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        vpaddq  ymm1, ymm1, [rdi+6656]
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        vpaddq  ymm2, ymm2, [rdi+6688]
        mov     rdx, qword ptr [r14+64]
        mulx    r11, r8, qword ptr [r15+64]
        vpsrlq  ymm3, ymm0, 58
        mulx    r12, r9, qword ptr [r15+72]
        mulx    r13, r10, qword ptr [r15+80]
        vpand   ymm0, ymm0, [rdi+5888]
        mov     rdx, qword ptr [r14+72]
        mulx    rbx, rax, qword ptr [r15+64]
        add     r9, rax
        vpsrlq  ymm4, ymm1, 58
        adc     r12, rbx
        mulx    rbx, rax, qword ptr [r15+72]
        vpand   ymm1, ymm1, [rdi+5888]
        add     r10, rax
        adc     r13, rbx
        vpsrlq  ymm5, ymm2, 58
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+80]
        add     r8, rax
        vpand   ymm2, ymm2, [rdi+5888]
        adc     r11, rbx
        mov     rdx, qword ptr [r14+80]
        vpaddq  ymm1, ymm1, ymm3
        mulx    rbx, rax, qword ptr [r15+64]
        add     r10, rax
        vpaddq  ymm2, ymm2, ymm4
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, qword ptr [r15+72]
        vpermq  ymm5, ymm5, 0xd2
        add     r8, rax
        adc     r11, rbx
        vpsllvq ymm5, ymm5, [rdi+5920]
        mulx    rbx, rax, qword ptr [r15+80]
        add     r9, rax
        vpaddq  ymm0, ymm0, ymm5
        adc     r12, rbx
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        vmovdqu [rdi+2688], ymm0
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        vmovdqu [rdi+2720], ymm1
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu [rdi+2752], ymm2
        vmovdqu ymm0, [rdi+2688]
        vmovdqu ymm1, [rdi+2720]
        vmovdqu ymm2, [rdi+2752]
        vpand   ymm3, ymm1, [rdi+6720]
        vpand   ymm4, ymm2, [rdi+6720]
        vpermq  ymm5, ymm0, 0xc9
        vpand   ymm5, ymm5, [rdi+6720]
        vpsrlq  ymm0, ymm0, 1
        vpsrlq  ymm1, ymm1, 1
        vpsrlq  ymm2, ymm2, 1
        vpsllq  ymm3, ymm3, 57
        vpsllq  ymm4, ymm4, 57
        vpsllvq ymm5, ymm5, [rdi+6752]
        vpaddq  ymm0, ymm0, ymm3
        vpaddq  ymm1, ymm1, ymm4
        vpaddq  ymm2, ymm2, ymm5
        vmovdqu [rdi], ymm0
        vmovdqu [rdi+32], ymm1
        vmovdqu [rdi+64], ymm2
        vpsllq  ymm3, ymm0, 3
        vpsllq  ymm4, ymm1, 3
        vpsllq  ymm5, ymm2, 3
        vmovdqu [rdi+3008], ymm3
        vmovdqu [rdi+3040], ymm4
        vmovdqu [rdi+3072], ymm5
        vpaddq  ymm6, ymm3, ymm4
        vmovdqu [rdi+3104], ymm6
        vpaddq  ymm6, ymm3, ymm5
        vmovdqu [rdi+3136], ymm6
        vpaddq  ymm6, ymm4, ymm5
        vmovdqu [rdi+3168], ymm6
        lea     r14, [rdi+3104]
        lea     rsi, [rdi+5248]
        mov     rdx, qword ptr [r14-96]
        mov     rcx, qword ptr [r14-88]
        add     rcx, rcx
        mov     r15, qword ptr [r14-80]
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        mov     rdx, r15
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14-80]
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14-88]
        mulx    rbx, rax, rdx
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14-64]
        mov     rcx, qword ptr [r14-56]
        add     rcx, rcx
        mov     r15, qword ptr [r14-48]
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        mov     rdx, r15
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14-48]
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14-56]
        mulx    rbx, rax, rdx
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        mov     rdx, qword ptr [r14-32]
        mov     rcx, qword ptr [r14-24]
        add     rcx, rcx
        mov     r15, qword ptr [r14-16]
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        mov     rdx, r15
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14-16]
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14-24]
        mulx    rbx, rax, rdx
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi+0], r8
        mov     qword ptr [rsi+32], r11
        mov     qword ptr [rsi+8], r9
        mov     qword ptr [rsi+40], r12
        mov     qword ptr [rsi+16], r10
        mov     qword ptr [rsi+48], r13
        mov     rdx, qword ptr [r14+0]
        mov     rcx, qword ptr [r14+8]
        add     rcx, rcx
        mov     r15, qword ptr [r14+16]
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        mov     rdx, r15
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14+16]
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14+8]
        mulx    rbx, rax, rdx
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi+64], r8
        mov     qword ptr [rsi+96], r11
        mov     qword ptr [rsi+72], r9
        mov     qword ptr [rsi+104], r12
        mov     qword ptr [rsi+80], r10
        mov     qword ptr [rsi+112], r13
        add     rsi, 256
        mov     rdx, qword ptr [r14+32]
        mov     rcx, qword ptr [r14+40]
        add     rcx, rcx
        mov     r15, qword ptr [r14+48]
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        mov     rdx, r15
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14+48]
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14+40]
        mulx    rbx, rax, rdx
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi-128], r8
        mov     qword ptr [rsi-96], r11
        mov     qword ptr [rsi-120], r9
        mov     qword ptr [rsi-88], r12
        mov     qword ptr [rsi-112], r10
        mov     qword ptr [rsi-80], r13
        mov     rdx, qword ptr [r14+64]
        mov     rcx, qword ptr [r14+72]
        add     rcx, rcx
        mov     r15, qword ptr [r14+80]
        add     r15, r15
        mulx    r11, r8, rdx
        mulx    r12, r9, rcx
        mulx    r13, r10, r15
        mov     rdx, r15
        mulx    rbx, rax, rcx
        add     r8, rax
        adc     r11, rbx
        mulx    rbx, rax, qword ptr [r14+80]
        add     r9, rax
        adc     r12, rbx
        mov     rdx, qword ptr [r14+72]
        mulx    rbx, rax, rdx
        add     r10, rax
        adc     r13, rbx
        mov     qword ptr [rsi-64], r8
        mov     qword ptr [rsi-32], r11
        mov     qword ptr [rsi-56], r9
        mov     qword ptr [rsi-24], r12
        mov     qword ptr [rsi-48], r10
        mov     qword ptr [rsi-16], r13
        vmovdqu ymm6, [rdi+5120]
        vpsrlq  ymm6, ymm6, 6
        vmovdqu ymm7, [rdi+5184]
        vpsrlq  ymm7, ymm7, 6
        vmovdqu ymm8, [rdi+5248]
        vpsrlq  ymm8, ymm8, 6
        vmovdqu ymm9, [rdi+5312]
        vpsrlq  ymm9, ymm9, 6
        vmovdqu ymm10, [rdi+5376]
        vpsrlq  ymm10, ymm10, 6
        vmovdqu ymm11, [rdi+5440]
        vpsrlq  ymm11, ymm11, 6
        vpsubq  ymm2, ymm10, ymm6
        vpsubq  ymm2, ymm2, ymm8
        vpaddq  ymm2, ymm2, ymm7
        vpaddq  ymm2, ymm2, [rdi+5344]
        vpsubq  ymm2, ymm2, [rdi+5152]
        vpsubq  ymm2, ymm2, [rdi+5216]
        vmovdqu ymm3, [rdi+5280]
        vpermq  ymm3, ymm3, 0xd2
        vpsllvq ymm3, ymm3, [rdi+5920]
        vpaddq  ymm2, ymm2, ymm3
        vpsubq  ymm1, ymm9, ymm6
        vpsubq  ymm1, ymm1, ymm7
        vpaddq  ymm1, ymm1, [rdi+5152]
        vpaddq  ymm3, ymm8, [rdi+5472]
        vpsubq  ymm3, ymm3, [rdi+5216]
        vpsubq  ymm3, ymm3, [rdi+5280]
        vpermq  ymm3, ymm3, 0xd2
        vpsllvq ymm3, ymm3, [rdi+5920]
        vpaddq  ymm1, ymm1, ymm3
        vpsubq  ymm3, ymm11, ymm7
        vpsubq  ymm3, ymm3, ymm8
        vpaddq  ymm3, ymm3, [rdi+5408]
        vpsubq  ymm3, ymm3, [rdi+5152]
        vpsubq  ymm3, ymm3, [rdi+5280]
        vpaddq  ymm3, ymm3, [rdi+5216]
        vpermq  ymm3, ymm3, 0xd2
        vpsllvq ymm3, ymm3, [rdi+5920]
        vpaddq  ymm0, ymm6, ymm3
        vpaddq  ymm0, ymm0, [rdi+6048]
        vpaddq  ymm1, ymm1, [rdi+6080]
        vpaddq  ymm2, ymm2, [rdi+6112]
        vpsrlq  ymm3, ymm0, 58
        vpand   ymm0, ymm0, [rdi+5888]
        vpsrlq  ymm4, ymm1, 58
        vpand   ymm1, ymm1, [rdi+5888]
        vpsrlq  ymm5, ymm2, 58
        vpand   ymm2, ymm2, [rdi+5888]
        vpaddq  ymm1, ymm1, ymm3
        vpaddq  ymm2, ymm2, ymm4
        vpermq  ymm5, ymm5, 0xd2
        vpsllvq ymm5, ymm5, [rdi+5920]
        vpaddq  ymm0, ymm0, ymm5
        vmovdqu [rdi+96], ymm0
        vmovdqu [rdi+128], ymm1
        vmovdqu [rdi+160], ymm2
        vmovdqu ymm6, [rdi+4736]
        vpsrlq  ymm6, ymm6, 6
        vmovdqu ymm7, [rdi+4800]
        vpsrlq  ymm7, ymm7, 6
        vmovdqu ymm8, [rdi+4864]
        vpsrlq  ymm8, ymm8, 6
        vmovdqu ymm9, [rdi+4928]
        vpsrlq  ymm9, ymm9, 6
        vmovdqu ymm10, [rdi+4992]
        vpsrlq  ymm10, ymm10, 6
        vmovdqu ymm11, [rdi+5056]
        vpsrlq  ymm11, ymm11, 6
        vpsubq  ymm2, ymm10, ymm6
        vpsubq  ymm2, ymm2, ymm8
        vpaddq  ymm2, ymm2, ymm7
        vpaddq  ymm2, ymm2, [rdi+4960]
        vpsubq  ymm2, ymm2, [rdi+4768]
        vpsubq  ymm2, ymm2, [rdi+4832]
        vmovdqu ymm3, [rdi+4896]
        vpermq  ymm3, ymm3, 0xd2
        vpsllvq ymm3, ymm3, [rdi+5920]
        vpaddq  ymm2, ymm2, ymm3
        vpsubq  ymm1, ymm9, ymm6
        vpsubq  ymm1, ymm1, ymm7
        vpaddq  ymm1, ymm1, [rdi+4768]
        vpaddq  ymm3, ymm8, [rdi+5088]
        vpsubq  ymm3, ymm3, [rdi+4832]
        vpsubq  ymm3, ymm3, [rdi+4896]
        vpermq  ymm3, ymm3, 0xd2
        vpsllvq ymm3, ymm3, [rdi+5920]
        vpaddq  ymm1, ymm1, ymm3
        vpsubq  ymm3, ymm11, ymm7
        vpsubq  ymm3, ymm3, ymm8
        vpaddq  ymm3, ymm3, [rdi+5024]
        vpsubq  ymm3, ymm3, [rdi+4768]
        vpsubq  ymm3, ymm3, [rdi+4896]
        vpaddq  ymm3, ymm3, [rdi+4832]
        vpermq  ymm3, ymm3, 0xd2
        vpsllvq ymm3, ymm3, [rdi+5920]
        vpaddq  ymm0, ymm6, ymm3
        vmovdqu ymm3, [rdi+96]
        vpsllq  ymm3, ymm3, 1
        vpsubq  ymm0, ymm0, ymm3
        vmovdqu ymm3, [rdi+128]
        vpsllq  ymm3, ymm3, 1
        vpsubq  ymm1, ymm1, ymm3
        vmovdqu ymm3, [rdi+160]
        vpsllq  ymm3, ymm3, 1
        vpsubq  ymm2, ymm2, ymm3
        vpaddq  ymm0, ymm0, [rdi+6336]
        vpaddq  ymm1, ymm1, [rdi+6368]
        vpaddq  ymm2, ymm2, [rdi+6400]
        vpsrlq  ymm3, ymm0, 58
        vpand   ymm0, ymm0, [rdi+5888]
        vpsrlq  ymm4, ymm1, 58
        vpand   ymm1, ymm1, [rdi+5888]
        vpsrlq  ymm5, ymm2, 58
        vpand   ymm2, ymm2, [rdi+5888]
        vpaddq  ymm1, ymm1, ymm3
        vpaddq  ymm2, ymm2, ymm4
        vpermq  ymm5, ymm5, 0xd2
        vpsllvq ymm5, ymm5, [rdi+5920]
        vpaddq  ymm0, ymm0, ymm5
        vmovdqu [rdi+192], ymm0
        vmovdqu [rdi+224], ymm1
        vmovdqu [rdi+256], ymm2
        mov     r14, 58
        lea     r15, [rbp+2032]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_hadd)

// ****************************************************************************
// Local routine: the picked entry (x, y) (V5J slots) to H-form at hb + 576, one
// carry pass.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_hentry)

        .balign 64
Lp521_jscalarmul_hentry:
        CFI_START
        lea     rdi, [rbp+8639]
        and     rdi, -64
        mov     rax, qword ptr [rbp+432]
        mov     qword ptr [rdi+576], rax
        mov     rax, qword ptr [rbp+440]
        mov     qword ptr [rdi+608], rax
        mov     rax, qword ptr [rbp+448]
        mov     qword ptr [rdi+640], rax
        mov     rax, qword ptr [rbp+456]
        mov     qword ptr [rdi+584], rax
        mov     rax, qword ptr [rbp+464]
        mov     qword ptr [rdi+616], rax
        mov     rax, qword ptr [rbp+472]
        mov     qword ptr [rdi+648], rax
        mov     rax, qword ptr [rbp+480]
        mov     qword ptr [rdi+592], rax
        mov     rax, qword ptr [rbp+488]
        mov     qword ptr [rdi+624], rax
        mov     rax, qword ptr [rbp+496]
        mov     qword ptr [rdi+656], rax
        vmovdqu ymm0, [rdi+576]
        vmovdqu ymm1, [rdi+608]
        vmovdqu ymm2, [rdi+640]
        vpsrlq  ymm3, ymm0, 58
        vpand   ymm0, ymm0, [rdi+5888]
        vpsrlq  ymm4, ymm1, 58
        vpand   ymm1, ymm1, [rdi+5888]
        vpsrlq  ymm5, ymm2, 58
        vpand   ymm2, ymm2, [rdi+5888]
        vpaddq  ymm1, ymm1, ymm3
        vpaddq  ymm2, ymm2, ymm4
        vpermq  ymm5, ymm5, 0xd2
        vpsllvq ymm5, ymm5, [rdi+5920]
        vpaddq  ymm0, ymm0, ymm5
        vmovdqu [rdi+576], ymm0
        vmovdqu [rdi+608], ymm1
        vmovdqu [rdi+640], ymm2
        mov     rax, qword ptr [rbp+504]
        mov     qword ptr [rdi+672], rax
        mov     rax, qword ptr [rbp+512]
        mov     qword ptr [rdi+704], rax
        mov     rax, qword ptr [rbp+520]
        mov     qword ptr [rdi+736], rax
        mov     rax, qword ptr [rbp+528]
        mov     qword ptr [rdi+680], rax
        mov     rax, qword ptr [rbp+536]
        mov     qword ptr [rdi+712], rax
        mov     rax, qword ptr [rbp+544]
        mov     qword ptr [rdi+744], rax
        mov     rax, qword ptr [rbp+552]
        mov     qword ptr [rdi+688], rax
        mov     rax, qword ptr [rbp+560]
        mov     qword ptr [rdi+720], rax
        mov     rax, qword ptr [rbp+568]
        mov     qword ptr [rdi+752], rax
        vmovdqu ymm0, [rdi+672]
        vmovdqu ymm1, [rdi+704]
        vmovdqu ymm2, [rdi+736]
        vpsrlq  ymm3, ymm0, 58
        vpand   ymm0, ymm0, [rdi+5888]
        vpsrlq  ymm4, ymm1, 58
        vpand   ymm1, ymm1, [rdi+5888]
        vpsrlq  ymm5, ymm2, 58
        vpand   ymm2, ymm2, [rdi+5888]
        vpaddq  ymm1, ymm1, ymm3
        vpaddq  ymm2, ymm2, ymm4
        vpermq  ymm5, ymm5, 0xd2
        vpsllvq ymm5, ymm5, [rdi+5920]
        vpaddq  ymm0, ymm0, ymm5
        vmovdqu [rdi+672], ymm0
        vmovdqu [rdi+704], ymm1
        vmovdqu [rdi+736], ymm2
        mov     r14, 58
        lea     r15, [rbp+2032]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_hentry)

// ****************************************************************************
// Local routine: field multiplication z = a * x mod p_521 in radix 2^58
// (Toeplitz 3-way split, 54 word products, MULX). Arguments: rdi = z,
// rsi = a, rcx = x; the 40-word scratch at rbp + 1584.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_kmul)

        .balign 64
Lp521_jscalarmul_kmul:
        CFI_START
        mov     r8, [rsi+0x18]
        mov     r9, [rsi+0x20]
        mov     r10, [rsi+0x28]
        mov     r11, [rsi+0x30]
        mov     r12, [rsi+0x38]
        mov     r13, [rsi+0x40]
        lea     rax, [r10+r13]
        add     rax, [rsi+0x10]
        mov     [rbp+0x680], rax
        add     rax, r13
        mov     [rbp+0x668], rax
        add     rax, r10
        mov     [rbp+0x650], rax
        add     rax, [rsi+0x10]
        mov     [rbp+0x638], rax
        lea     rbx, [r9+r12]
        add     rbx, [rsi+0x8]
        mov     [rbp+0x678], rbx
        add     rbx, r12
        mov     [rbp+0x660], rbx
        add     rbx, r9
        mov     [rbp+0x648], rbx
        add     rbx, [rsi+0x8]
        mov     [rbp+0x630], rbx
        lea     rdx, [r8+r11]
        add     rdx, [rsi]
        mov     [rbp+0x670], rdx
        add     rdx, r11
        mov     [rbp+0x658], rdx
        add     rdx, r8
        mov     [rbp+0x640], rdx
        mov     rdx, [rcx+0x18]
        sub     rdx, [rcx+0x30]
        add     rdx, [r15-0x80]
        add     rdx, rdx
        mulx    r9, r8, [rsi+0x30]
        mulx    r11, r10, [rsi+0x38]
        mulx    r13, r12, [rsi+0x40]
        mov     rdx, [rcx+0x20]
        sub     rdx, [rcx+0x38]
        add     rdx, [r15-0x80]
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x28]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rsi+0x30]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rsi+0x38]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rcx+0x28]
        sub     rdx, [rcx+0x40]
        add     rdx, [r15-0x78]
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x20]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rsi+0x28]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rsi+0x30]
        add     r12, rax
        adc     r13, rbx
        mov     [rbp+0x688], r8
        mov     [rbp+0x690], r9
        mov     [rbp+0x698], r10
        mov     [rbp+0x6a0], r11
        mov     [rbp+0x6a8], r12
        mov     [rbp+0x6b0], r13
        mov     rdx, [rcx]
        sub     rdx, [rcx+0x30]
        add     rdx, [r15-0x70]
        mulx    r9, r8, [rsi]
        mulx    r11, r10, [rsi+0x8]
        mulx    r13, r12, [rsi+0x10]
        mov     rdx, [rcx+0x8]
        sub     rdx, [rcx+0x38]
        add     rdx, [r15-0x68]
        mulx    rbx, rax, [rsi]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rsi+0x8]
        add     r12, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x40]
        add     r8, rax
        adc     r9, rbx
        mov     rdx, [rcx+0x10]
        sub     rdx, [rcx+0x40]
        add     rdx, [r15-0x60]
        mulx    rbx, rax, [rsi]
        add     r12, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x38]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rsi+0x40]
        add     r10, rax
        adc     r11, rbx
        mov     [rbp+0x6b8], r8
        mov     [rbp+0x6c0], r9
        mov     [rbp+0x6c8], r10
        mov     [rbp+0x6d0], r11
        mov     [rbp+0x6d8], r12
        mov     [rbp+0x6e0], r13
        mov     rdx, [rcx+0x30]
        add     rdx, [r15-0x58]
        mulx    r9, r8, [rbp+0x640]
        mulx    r11, r10, [rbp+0x648]
        mulx    r13, r12, [rbp+0x650]
        mov     rdx, [rcx+0x38]
        add     rdx, [r15-0x50]
        mulx    rbx, rax, [rbp+0x638]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x640]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x648]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rcx+0x40]
        add     rdx, [r15-0x48]
        mulx    rbx, rax, [rbp+0x630]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x638]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x640]
        add     r12, rax
        adc     r13, rbx
        add     r8, [rbp+0x6b8]
        adc     r9, [rbp+0x6c0]
        add     r8, [rbp+0x688]
        adc     r9, [rbp+0x690]
        add     r10, [rbp+0x6c8]
        adc     r11, [rbp+0x6d0]
        add     r10, [rbp+0x698]
        adc     r11, [rbp+0x6a0]
        add     r12, [rbp+0x6d8]
        adc     r13, [rbp+0x6e0]
        add     r12, [rbp+0x6a8]
        adc     r13, [rbp+0x6b0]
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        shr     r9, 58
        mov     [rdi], rax
        add     r10, r8
        adc     r11, r9
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        shr     r11, 58
        mov     [rdi+0x8], rax
        add     r12, r10
        adc     r13, r11
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        shr     r13, 58
        mov     [rdi+0x10], rax
        mov     [rbp+0x728], r12
        mov     [rbp+0x720], r13
        mov     rdx, [rcx]
        sub     rdx, [rcx+0x18]
        add     rdx, [r15-0x40]
        mulx    r9, r8, [rsi+0x18]
        mulx    r11, r10, [rsi+0x20]
        mulx    r13, r12, [rsi+0x28]
        mov     rdx, [rcx+0x8]
        sub     rdx, [rcx+0x20]
        add     rdx, [r15-0x38]
        mulx    rbx, rax, [rsi+0x10]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rsi+0x18]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rsi+0x20]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rcx+0x10]
        sub     rdx, [rcx+0x28]
        add     rdx, [r15-0x80]
        mulx    rbx, rax, [rsi+0x8]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rsi+0x10]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rsi+0x18]
        add     r12, rax
        adc     r13, rbx
        mov     [rbp+0x6e8], r8
        mov     [rbp+0x6f0], r9
        mov     [rbp+0x6f8], r10
        mov     [rbp+0x700], r11
        mov     [rbp+0x708], r12
        mov     [rbp+0x710], r13
        mov     rdx, [rcx+0x18]
        add     rdx, [r15-0x30]
        mulx    r9, r8, [rbp+0x658]
        mulx    r11, r10, [rbp+0x660]
        mulx    r13, r12, [rbp+0x668]
        mov     rdx, [rcx+0x20]
        add     rdx, [r15-0x28]
        mulx    rbx, rax, [rbp+0x650]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x658]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x660]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rcx+0x28]
        add     rdx, [r15-0x20]
        mulx    rbx, rax, [rbp+0x648]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x650]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x658]
        add     r12, rax
        adc     r13, rbx
        add     r8, [rbp+0x6e8]
        adc     r9, [rbp+0x6f0]
        sub     r8, [rbp+0x688]
        sbb     r9, [rbp+0x690]
        add     r10, [rbp+0x6f8]
        adc     r11, [rbp+0x700]
        sub     r10, [rbp+0x698]
        sbb     r11, [rbp+0x6a0]
        add     r12, [rbp+0x708]
        adc     r13, [rbp+0x710]
        sub     r12, [rbp+0x6a8]
        sbb     r13, [rbp+0x6b0]
        add     r8, [rbp+0x728]
        adc     r9, [rbp+0x720]
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        shr     r9, 58
        mov     [rdi+0x18], rax
        add     r10, r8
        adc     r11, r9
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        shr     r11, 58
        mov     [rdi+0x20], rax
        add     r12, r10
        adc     r13, r11
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        shr     r13, 58
        mov     [rdi+0x28], rax
        mov     [rbp+0x728], r12
        mov     [rbp+0x720], r13
        mov     rdx, [rcx]
        add     rdx, [r15-0x18]
        mulx    r9, r8, [rbp+0x670]
        mulx    r11, r10, [rbp+0x678]
        mulx    r13, r12, [rbp+0x680]
        mov     rdx, [rcx+0x8]
        add     rdx, [r15-0x10]
        mulx    rbx, rax, [rbp+0x668]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x670]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x678]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rcx+0x10]
        add     rdx, [r15-0x8]
        mulx    rbx, rax, [rbp+0x660]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x668]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x670]
        add     r12, rax
        adc     r13, rbx
        sub     r8, [rbp+0x6e8]
        sbb     r9, [rbp+0x6f0]
        sub     r8, [rbp+0x6b8]
        sbb     r9, [rbp+0x6c0]
        sub     r10, [rbp+0x6f8]
        sbb     r11, [rbp+0x700]
        sub     r10, [rbp+0x6c8]
        sbb     r11, [rbp+0x6d0]
        sub     r12, [rbp+0x708]
        sbb     r13, [rbp+0x710]
        sub     r12, [rbp+0x6d8]
        sbb     r13, [rbp+0x6e0]
        add     r8, [rbp+0x728]
        adc     r9, [rbp+0x720]
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        shr     r9, 58
        mov     [rdi+0x30], rax
        add     r10, r8
        adc     r11, r9
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        shr     r11, 58
        mov     [rdi+0x38], rax
        add     r12, r10
        adc     r13, r11
        mov     rax, r12
        shl     rax, 7
        shr     rax, 7
        shrd    r12, r13, 57
        shr     r13, 57
        mov     [rdi+0x40], rax
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        add     [rdi], rax
        add     [rdi+0x8], r12
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_kmul)

// ****************************************************************************
// Local routine: field squaring z = a^2 mod p_521 in radix 2^58 (45 word
// products, MULX). Arguments: rdi = z, rsi = a; scratch at rbp + 1584.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_ksqr)

        .balign 64
Lp521_jscalarmul_ksqr:
        CFI_START
        mov     rdx, [rsi]
        mulx    r9, r8, [rsi]
        add     rdx, rdx
        mulx    r11, r10, [rsi+0x8]
        mulx    r13, r12, [rsi+0x10]
        mov     rdx, [rsi+0x28]
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x28]
        add     r10, rax
        adc     r11, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x20]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rsi+0x30]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rsi+0x38]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x10]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rsi+0x18]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rsi+0x20]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rsi+0x40]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x8]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rsi+0x10]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rsi+0x18]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rsi+0x30]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x18]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rsi+0x20]
        add     r10, rax
        adc     r11, rbx
        mov     rdx, [rsi+0x8]
        mulx    rbx, rax, [rsi+0x8]
        add     r12, rax
        adc     r13, rbx
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        shr     r9, 58
        mov     [rdi], rax
        add     r10, r8
        adc     r11, r9
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        shr     r11, 58
        mov     [rdi+0x8], rax
        add     r12, r10
        adc     r13, r11
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        shr     r13, 58
        mov     [rdi+0x10], rax
        mov     rcx, r12
        mov     [rbp+0x720], r13
        mov     rdx, [rsi]
        add     rdx, rdx
        mulx    r9, r8, [rsi+0x18]
        mulx    r11, r10, [rsi+0x20]
        mulx    r13, r12, [rsi+0x28]
        mov     rdx, [rsi+0x8]
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x10]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rsi+0x18]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rsi+0x20]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rsi+0x38]
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x38]
        add     r12, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x28]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rsi+0x30]
        add     r10, rax
        adc     r11, rbx
        mov     rdx, [rsi+0x40]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x20]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rsi+0x28]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rsi+0x30]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rsi+0x10]
        mulx    rbx, rax, [rsi+0x10]
        add     r10, rax
        adc     r11, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x18]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rsi+0x30]
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x30]
        add     r8, rax
        adc     r9, rbx
        add     r8, rcx
        adc     r9, [rbp+0x720]
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        shr     r9, 58
        mov     [rdi+0x18], rax
        add     r10, r8
        adc     r11, r9
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        shr     r11, 58
        mov     [rdi+0x20], rax
        add     r12, r10
        adc     r13, r11
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        shr     r13, 58
        mov     [rdi+0x28], rax
        mov     rcx, r12
        mov     [rbp+0x720], r13
        mov     rdx, [rsi]
        add     rdx, rdx
        mulx    r9, r8, [rsi+0x30]
        mulx    r11, r10, [rsi+0x38]
        mulx    r13, r12, [rsi+0x40]
        mov     rdx, [rsi+0x8]
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x28]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rsi+0x30]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rsi+0x38]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rsi+0x10]
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x20]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rsi+0x28]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rsi+0x30]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rsi+0x18]
        mulx    rbx, rax, [rsi+0x18]
        add     r8, rax
        adc     r9, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x20]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rsi+0x28]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rsi+0x40]
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x40]
        add     r10, rax
        adc     r11, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x38]
        add     r8, rax
        adc     r9, rbx
        mov     rdx, [rsi+0x20]
        mulx    rbx, rax, [rsi+0x20]
        add     r12, rax
        adc     r13, rbx
        add     r8, rcx
        adc     r9, [rbp+0x720]
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        shr     r9, 58
        mov     [rdi+0x30], rax
        add     r10, r8
        adc     r11, r9
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        shr     r11, 58
        mov     [rdi+0x38], rax
        add     r12, r10
        adc     r13, r11
        mov     rax, r12
        shl     rax, 7
        shr     rax, 7
        shrd    r12, r13, 57
        shr     r13, 57
        mov     [rdi+0x40], rax
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        add     [rdi], rax
        add     [rdi+0x8], r12
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_ksqr)

// ****************************************************************************
// Local routine: z = a + b with one parallel carry step. Arguments:
// rdi = z, rsi = a, rdx = b.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_ladd)

        .balign 64
Lp521_jscalarmul_ladd:
        CFI_START
        mov     r8, [rsi]
        add     r8, [rdx]
        mov     r9, [rsi+0x8]
        add     r9, [rdx+0x8]
        mov     r10, [rsi+0x10]
        add     r10, [rdx+0x10]
        mov     r11, [rsi+0x18]
        add     r11, [rdx+0x18]
        mov     r12, [rsi+0x20]
        add     r12, [rdx+0x20]
        mov     r13, [rsi+0x28]
        add     r13, [rdx+0x28]
        mov     rax, [rsi+0x30]
        add     rax, [rdx+0x30]
        mov     rbx, [rsi+0x38]
        add     rbx, [rdx+0x38]
        mov     rcx, [rsi+0x40]
        add     rcx, [rdx+0x40]
        mov     rdx, rcx
        shr     rdx, 57
        shl     rcx, 7
        shr     rcx, 7
        mov     rsi, rbx
        shr     rsi, 58
        bzhi    rbx, rbx, r14
        add     rcx, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rbx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rdi], r8
        mov     [rdi+0x8], r9
        mov     [rdi+0x10], r10
        mov     [rdi+0x18], r11
        mov     [rdi+0x20], r12
        mov     [rdi+0x28], r13
        mov     [rdi+0x30], rax
        mov     [rdi+0x38], rbx
        mov     [rdi+0x40], rcx
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_ladd)

// ****************************************************************************
// Local routine: z = a - b + 2p (in limb form) with one parallel carry
// step. Arguments: rdi = z, rsi = a, rdx = b.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_lsub)

        .balign 64
Lp521_jscalarmul_lsub:
        CFI_START
        mov     r8, [rsi]
        add     r8, [r15]
        sub     r8, [rdx]
        mov     r9, [rsi+0x8]
        add     r9, [r15]
        sub     r9, [rdx+0x8]
        mov     r10, [rsi+0x10]
        add     r10, [r15]
        sub     r10, [rdx+0x10]
        mov     r11, [rsi+0x18]
        add     r11, [r15]
        sub     r11, [rdx+0x18]
        mov     r12, [rsi+0x20]
        add     r12, [r15]
        sub     r12, [rdx+0x20]
        mov     r13, [rsi+0x28]
        add     r13, [r15]
        sub     r13, [rdx+0x28]
        mov     rax, [rsi+0x30]
        add     rax, [r15]
        sub     rax, [rdx+0x30]
        mov     rbx, [rsi+0x38]
        add     rbx, [r15]
        sub     rbx, [rdx+0x38]
        mov     rcx, [rsi+0x40]
        add     rcx, [r15+0x8]
        sub     rcx, [rdx+0x40]
        mov     rdx, rcx
        shr     rdx, 57
        shl     rcx, 7
        shr     rcx, 7
        mov     rsi, rbx
        shr     rsi, 58
        bzhi    rbx, rbx, r14
        add     rcx, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rbx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rdi], r8
        mov     [rdi+0x8], r9
        mov     [rdi+0x10], r10
        mov     [rdi+0x18], r11
        mov     [rdi+0x20], r12
        mov     [rdi+0x28], r13
        mov     [rdi+0x30], rax
        mov     [rdi+0x38], rbx
        mov     [rdi+0x40], rcx
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_lsub)

// ****************************************************************************
// Local routine: copy 9 words from rsi to rdi.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_copy9)

        .balign 64
Lp521_jscalarmul_copy9:
        CFI_START
        mov     rax, [rsi+0]
        mov     [rdi+0], rax
        mov     rax, [rsi+8]
        mov     [rdi+8], rax
        mov     rax, [rsi+16]
        mov     [rdi+16], rax
        mov     rax, [rsi+24]
        mov     [rdi+24], rax
        mov     rax, [rsi+32]
        mov     [rdi+32], rax
        mov     rax, [rsi+40]
        mov     [rdi+40], rax
        mov     rax, [rsi+48]
        mov     [rdi+48], rax
        mov     rax, [rsi+56]
        mov     [rdi+56], rax
        mov     rax, [rsi+64]
        mov     [rdi+64], rax
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_copy9)

// ****************************************************************************
// Local routine: z = Z * F into rbp + 2632.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_end)

        .balign 64
Lp521_jscalarmul_end:
        CFI_START
        lea     rdi, [rbp+0xa48]
        lea     rsi, [rbp+0x168]
        lea     rcx, [rbp+0x970]
        CFI_CALL(Lp521_jscalarmul_kmul)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_end)

// ****************************************************************************
// Local routine: the chain state of the entry (x, y) at rbp + 432 as
// the Jacobian (4x, 8y, 2) (c = F^2 at rbp + 2488).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_start)

        .balign 64
Lp521_jscalarmul_start:
        CFI_START
        lea     rdi, [rbp+0x240]
        lea     rsi, [rbp+0x1b0]
        lea     rdx, [rbp+0x9b8]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x1b0]
        lea     rdx, [rbp+0x9b8]
        CFI_CALL(Lp521_jscalarmul_ladd)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x240]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        mov     r8, [r15-0x28]
        sub     r8, [rbp+0x2d0]
        sub     r8, [rbp+0x2d0]
        sub     r8, [rbp+0x2d0]
        mov     r9, [r15-0x28]
        sub     r9, [rbp+0x2d8]
        sub     r9, [rbp+0x2d8]
        sub     r9, [rbp+0x2d8]
        mov     r10, [r15-0x28]
        sub     r10, [rbp+0x2e0]
        sub     r10, [rbp+0x2e0]
        sub     r10, [rbp+0x2e0]
        mov     r11, [r15-0x28]
        sub     r11, [rbp+0x2e8]
        sub     r11, [rbp+0x2e8]
        sub     r11, [rbp+0x2e8]
        mov     r12, [r15-0x28]
        sub     r12, [rbp+0x2f0]
        sub     r12, [rbp+0x2f0]
        sub     r12, [rbp+0x2f0]
        mov     r13, [r15-0x28]
        sub     r13, [rbp+0x2f8]
        sub     r13, [rbp+0x2f8]
        sub     r13, [rbp+0x2f8]
        mov     rax, [r15-0x28]
        sub     rax, [rbp+0x300]
        sub     rax, [rbp+0x300]
        sub     rax, [rbp+0x300]
        mov     rcx, [r15-0x28]
        sub     rcx, [rbp+0x308]
        sub     rcx, [rbp+0x308]
        sub     rcx, [rbp+0x308]
        mov     rdi, [r15+0x118]
        sub     rdi, [rbp+0x310]
        sub     rdi, [rbp+0x310]
        sub     rdi, [rbp+0x310]
        mov     rdx, rdi
        shr     rdx, 57
        shl     rdi, 7
        shr     rdi, 7
        mov     rsi, rcx
        shr     rsi, 58
        bzhi    rcx, rcx, r14
        add     rdi, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rcx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rbp+0x240], r8
        mov     [rbp+0x248], r9
        mov     [rbp+0x250], r10
        mov     [rbp+0x258], r11
        mov     [rbp+0x260], r12
        mov     [rbp+0x268], r13
        mov     [rbp+0x270], rax
        mov     [rbp+0x278], rcx
        mov     [rbp+0x280], rdi
        mov     r8, [rbp+0x240]
        shl     r8, 3
        mov     r9, [rbp+0x248]
        shl     r9, 3
        mov     r10, [rbp+0x250]
        shl     r10, 3
        mov     r11, [rbp+0x258]
        shl     r11, 3
        mov     r12, [rbp+0x260]
        shl     r12, 3
        mov     r13, [rbp+0x268]
        shl     r13, 3
        mov     rax, [rbp+0x270]
        shl     rax, 3
        mov     rcx, [rbp+0x278]
        shl     rcx, 3
        mov     rdi, [rbp+0x280]
        shl     rdi, 3
        mov     rdx, rdi
        shr     rdx, 57
        shl     rdi, 7
        shr     rdi, 7
        mov     rsi, rcx
        shr     rsi, 58
        bzhi    rcx, rcx, r14
        add     rdi, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rcx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rbp], r8
        mov     [rbp+0x8], r9
        mov     [rbp+0x10], r10
        mov     [rbp+0x18], r11
        mov     [rbp+0x20], r12
        mov     [rbp+0x28], r13
        mov     [rbp+0x30], rax
        mov     [rbp+0x38], rcx
        mov     [rbp+0x40], rdi
        lea     rdi, [rbp+0x48]
        lea     rsi, [rbp]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x240]
        lea     rsi, [rbp+0x1f8]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        mov     r8, [rbp+0x240]
        shl     r8, 3
        mov     r9, [rbp+0x248]
        shl     r9, 3
        mov     r10, [rbp+0x250]
        shl     r10, 3
        mov     r11, [rbp+0x258]
        shl     r11, 3
        mov     r12, [rbp+0x260]
        shl     r12, 3
        mov     r13, [rbp+0x268]
        shl     r13, 3
        mov     rax, [rbp+0x270]
        shl     rax, 3
        mov     rcx, [rbp+0x278]
        shl     rcx, 3
        mov     rdi, [rbp+0x280]
        shl     rdi, 3
        mov     rdx, rdi
        shr     rdx, 57
        shl     rdi, 7
        shr     rdi, 7
        mov     rsi, rcx
        shr     rsi, 58
        bzhi    rcx, rcx, r14
        add     rdi, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rcx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rbp+0x288], r8
        mov     [rbp+0x290], r9
        mov     [rbp+0x298], r10
        mov     [rbp+0x2a0], r11
        mov     [rbp+0x2a8], r12
        mov     [rbp+0x2b0], r13
        mov     [rbp+0x2b8], rax
        mov     [rbp+0x2c0], rcx
        mov     [rbp+0x2c8], rdi
        mov     r8, [rbp+0x288]
        shl     r8, 3
        mov     r9, [rbp+0x290]
        shl     r9, 3
        mov     r10, [rbp+0x298]
        shl     r10, 3
        mov     r11, [rbp+0x2a0]
        shl     r11, 3
        mov     r12, [rbp+0x2a8]
        shl     r12, 3
        mov     r13, [rbp+0x2b0]
        shl     r13, 3
        mov     rax, [rbp+0x2b8]
        shl     rax, 3
        mov     rcx, [rbp+0x2c0]
        shl     rcx, 3
        mov     rdi, [rbp+0x2c8]
        shl     rdi, 3
        mov     rdx, rdi
        shr     rdx, 57
        shl     rdi, 7
        shr     rdi, 7
        mov     rsi, rcx
        shr     rsi, 58
        bzhi    rcx, rcx, r14
        add     rdi, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rcx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rbp+0xd8], r8
        mov     [rbp+0xe0], r9
        mov     [rbp+0xe8], r10
        mov     [rbp+0xf0], r11
        mov     [rbp+0xf8], r12
        mov     [rbp+0x100], r13
        mov     [rbp+0x108], rax
        mov     [rbp+0x110], rcx
        mov     [rbp+0x118], rdi
        lea     rdi, [rbp+0x240]
        lea     rsi, [rbp+0x1b0]
        lea     rcx, [rbp+0xd8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        imul    r8, [rbp+0x240], 6
        imul    r9, [rbp+0x248], 6
        imul    r10, [rbp+0x250], 6
        imul    r11, [rbp+0x258], 6
        imul    r12, [rbp+0x260], 6
        imul    r13, [rbp+0x268], 6
        imul    rax, [rbp+0x270], 6
        imul    rcx, [rbp+0x278], 6
        imul    rdi, [rbp+0x280], 6
        mov     rdx, rdi
        shr     rdx, 57
        shl     rdi, 7
        shr     rdi, 7
        mov     rsi, rcx
        shr     rsi, 58
        bzhi    rcx, rcx, r14
        add     rdi, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rcx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rbp+0x288], r8
        mov     [rbp+0x290], r9
        mov     [rbp+0x298], r10
        mov     [rbp+0x2a0], r11
        mov     [rbp+0x2a8], r12
        mov     [rbp+0x2b0], r13
        mov     [rbp+0x2b8], rax
        mov     [rbp+0x2c0], rcx
        mov     [rbp+0x2c8], rdi
        mov     r8, [rbp+0x288]
        shl     r8, 2
        add     r8, [r15+0x28]
        sub     r8, [rbp+0x48]
        sub     r8, [rbp+0x48]
        mov     r9, [rbp+0x290]
        shl     r9, 2
        add     r9, [r15+0x28]
        sub     r9, [rbp+0x50]
        sub     r9, [rbp+0x50]
        mov     r10, [rbp+0x298]
        shl     r10, 2
        add     r10, [r15+0x28]
        sub     r10, [rbp+0x58]
        sub     r10, [rbp+0x58]
        mov     r11, [rbp+0x2a0]
        shl     r11, 2
        add     r11, [r15+0x28]
        sub     r11, [rbp+0x60]
        sub     r11, [rbp+0x60]
        mov     r12, [rbp+0x2a8]
        shl     r12, 2
        add     r12, [r15+0x28]
        sub     r12, [rbp+0x68]
        sub     r12, [rbp+0x68]
        mov     r13, [rbp+0x2b0]
        shl     r13, 2
        add     r13, [r15+0x28]
        sub     r13, [rbp+0x70]
        sub     r13, [rbp+0x70]
        mov     rax, [rbp+0x2b8]
        shl     rax, 2
        add     rax, [r15+0x28]
        sub     rax, [rbp+0x78]
        sub     rax, [rbp+0x78]
        mov     rcx, [rbp+0x2c0]
        shl     rcx, 2
        add     rcx, [r15+0x28]
        sub     rcx, [rbp+0x80]
        sub     rcx, [rbp+0x80]
        mov     rdi, [rbp+0x2c8]
        shl     rdi, 2
        add     rdi, [r15+0xa0]
        sub     rdi, [rbp+0x88]
        sub     rdi, [rbp+0x88]
        mov     rdx, rdi
        shr     rdx, 57
        shl     rdi, 7
        shr     rdi, 7
        mov     rsi, rcx
        shr     rsi, 58
        bzhi    rcx, rcx, r14
        add     rdi, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rcx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rbp+0x90], r8
        mov     [rbp+0x98], r9
        mov     [rbp+0xa0], r10
        mov     [rbp+0xa8], r11
        mov     [rbp+0xb0], r12
        mov     [rbp+0xb8], r13
        mov     [rbp+0xc0], rax
        mov     [rbp+0xc8], rcx
        mov     [rbp+0xd0], rdi
        mov     r8, [rbp+0x1f8]
        shl     r8, 3
        mov     r9, [rbp+0x200]
        shl     r9, 3
        mov     r10, [rbp+0x208]
        shl     r10, 3
        mov     r11, [rbp+0x210]
        shl     r11, 3
        mov     r12, [rbp+0x218]
        shl     r12, 3
        mov     r13, [rbp+0x220]
        shl     r13, 3
        mov     rax, [rbp+0x228]
        shl     rax, 3
        mov     rcx, [rbp+0x230]
        shl     rcx, 3
        mov     rdi, [rbp+0x238]
        shl     rdi, 3
        mov     rdx, rdi
        shr     rdx, 57
        shl     rdi, 7
        shr     rdi, 7
        mov     rsi, rcx
        shr     rsi, 58
        bzhi    rcx, rcx, r14
        add     rdi, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rcx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rbp+0x120], r8
        mov     [rbp+0x128], r9
        mov     [rbp+0x130], r10
        mov     [rbp+0x138], r11
        mov     [rbp+0x140], r12
        mov     [rbp+0x148], r13
        mov     [rbp+0x150], rax
        mov     [rbp+0x158], rcx
        mov     [rbp+0x160], rdi
        mov     r8, [rbp+0xd8]
        mov     r9, [rbp+0xe0]
        mov     r10, [rbp+0xe8]
        mov     r11, [rbp+0xf0]
        mov     r12, [rbp+0xf8]
        mov     r13, [rbp+0x100]
        mov     rax, [rbp+0x108]
        mov     rbx, [rbp+0x110]
        mov     rdx, [rbp+0x118]
        mov     rcx, rdx
        shr     rcx, 57
        shl     rdx, 7
        shr     rdx, 7
        mov     rsi, rbx
        shr     rsi, 58
        bzhi    rbx, rbx, r14
        add     rdx, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rbx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rcx
        mov     [rbp+0xd8], r8
        mov     [rbp+0xe0], r9
        mov     [rbp+0xe8], r10
        mov     [rbp+0xf0], r11
        mov     [rbp+0xf8], r12
        mov     [rbp+0x100], r13
        mov     [rbp+0x108], rax
        mov     [rbp+0x110], rbx
        mov     [rbp+0x118], rdx
        mov     rax, [rbp+0xd8]
        mov     rdx, rax
        bzhi    rax, rax, r14
        shr     rdx, 58
        mov     rbx, rax
        mov     rax, [rbp+0xe0]
        add     rax, rdx
        mov     rdx, rax
        bzhi    rax, rax, r14
        shr     rdx, 58
        mov     [rbp+0xe0], rax
        mov     rax, [rbp+0xe8]
        add     rax, rdx
        mov     rdx, rax
        bzhi    rax, rax, r14
        shr     rdx, 58
        mov     [rbp+0xe8], rax
        mov     rax, [rbp+0xf0]
        add     rax, rdx
        mov     rdx, rax
        bzhi    rax, rax, r14
        shr     rdx, 58
        mov     [rbp+0xf0], rax
        mov     rax, [rbp+0xf8]
        add     rax, rdx
        mov     rdx, rax
        bzhi    rax, rax, r14
        shr     rdx, 58
        mov     [rbp+0xf8], rax
        mov     rax, [rbp+0x100]
        add     rax, rdx
        mov     rdx, rax
        bzhi    rax, rax, r14
        shr     rdx, 58
        mov     [rbp+0x100], rax
        mov     rax, [rbp+0x108]
        add     rax, rdx
        mov     rdx, rax
        bzhi    rax, rax, r14
        shr     rdx, 58
        mov     [rbp+0x108], rax
        mov     rax, [rbp+0x110]
        add     rax, rdx
        mov     rdx, rax
        bzhi    rax, rax, r14
        shr     rdx, 58
        mov     [rbp+0x110], rax
        mov     rax, [rbp+0x118]
        add     rax, rdx
        mov     rdx, rax
        shl     rax, 7
        shr     rax, 7
        shr     rdx, 57
        mov     [rbp+0x118], rax
        add     rbx, rdx
        mov     rdx, rbx
        bzhi    rbx, rbx, r14
        shr     rdx, 58
        mov     [rbp+0xd8], rbx
        add     [rbp+0xe0], rdx
        mov     qword ptr [rbp+360], 2
        mov     qword ptr [rbp+368], 0
        mov     qword ptr [rbp+376], 0
        mov     qword ptr [rbp+384], 0
        mov     qword ptr [rbp+392], 0
        mov     qword ptr [rbp+400], 0
        mov     qword ptr [rbp+408], 0
        mov     qword ptr [rbp+416], 0
        mov     qword ptr [rbp+424], 0
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_start)

// ****************************************************************************
// Local routine: the main part of the table (P, 3P, 5P, 7P at the common
// scale F, the inputs of the 14 levels, F and F^2) from the input point
// in radix 2^58 at rbp + 7888, + 7960, + 7024.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_tmain)

        .balign 64
Lp521_jscalarmul_tmain:
        CFI_START
        mov     rax, [rbp+0x1f18]
        shl     rax, 1
        mov     [rbp+0x240], rax
        mov     rax, [rbp+0x1f20]
        shl     rax, 1
        mov     [rbp+0x248], rax
        mov     rax, [rbp+0x1f28]
        shl     rax, 1
        mov     [rbp+0x250], rax
        mov     rax, [rbp+0x1f30]
        shl     rax, 1
        mov     [rbp+0x258], rax
        mov     rax, [rbp+0x1f38]
        shl     rax, 1
        mov     [rbp+0x260], rax
        mov     rax, [rbp+0x1f40]
        shl     rax, 1
        mov     [rbp+0x268], rax
        mov     rax, [rbp+0x1f48]
        shl     rax, 1
        mov     [rbp+0x270], rax
        mov     rax, [rbp+0x1f50]
        shl     rax, 1
        mov     [rbp+0x278], rax
        mov     rax, [rbp+0x1f58]
        shl     rax, 1
        mov     [rbp+0x280], rax
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x1b70]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x1ed0]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x318]
        lea     rsi, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        imul    rax, [rbp+0x2d0], 3
        add     rax, [r15-0x28]
        sub     rax, [rbp+0x318]
        sub     rax, [rbp+0x318]
        sub     rax, [rbp+0x318]
        mov     [rbp+0x288], rax
        imul    rax, [rbp+0x2d8], 3
        add     rax, [r15-0x28]
        sub     rax, [rbp+0x320]
        sub     rax, [rbp+0x320]
        sub     rax, [rbp+0x320]
        mov     [rbp+0x290], rax
        imul    rax, [rbp+0x2e0], 3
        add     rax, [r15-0x28]
        sub     rax, [rbp+0x328]
        sub     rax, [rbp+0x328]
        sub     rax, [rbp+0x328]
        mov     [rbp+0x298], rax
        imul    rax, [rbp+0x2e8], 3
        add     rax, [r15-0x28]
        sub     rax, [rbp+0x330]
        sub     rax, [rbp+0x330]
        sub     rax, [rbp+0x330]
        mov     [rbp+0x2a0], rax
        imul    rax, [rbp+0x2f0], 3
        add     rax, [r15-0x28]
        sub     rax, [rbp+0x338]
        sub     rax, [rbp+0x338]
        sub     rax, [rbp+0x338]
        mov     [rbp+0x2a8], rax
        imul    rax, [rbp+0x2f8], 3
        add     rax, [r15-0x28]
        sub     rax, [rbp+0x340]
        sub     rax, [rbp+0x340]
        sub     rax, [rbp+0x340]
        mov     [rbp+0x2b0], rax
        imul    rax, [rbp+0x300], 3
        add     rax, [r15-0x28]
        sub     rax, [rbp+0x348]
        sub     rax, [rbp+0x348]
        sub     rax, [rbp+0x348]
        mov     [rbp+0x2b8], rax
        imul    rax, [rbp+0x308], 3
        add     rax, [r15-0x28]
        sub     rax, [rbp+0x350]
        sub     rax, [rbp+0x350]
        sub     rax, [rbp+0x350]
        mov     [rbp+0x2c0], rax
        imul    rax, [rbp+0x310], 3
        add     rax, [r15+0x118]
        sub     rax, [rbp+0x358]
        sub     rax, [rbp+0x358]
        sub     rax, [rbp+0x358]
        mov     [rbp+0x2c8], rax
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x240]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x318]
        lea     rsi, [rbp+0x1ed0]
        lea     rcx, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x360]
        lea     rsi, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        mov     r8, [rbp+0x288]
        mov     r9, [rbp+0x290]
        mov     r10, [rbp+0x298]
        mov     r11, [rbp+0x2a0]
        mov     r12, [rbp+0x2a8]
        mov     r13, [rbp+0x2b0]
        mov     rax, [rbp+0x2b8]
        mov     rbx, [rbp+0x2c0]
        mov     rdx, [rbp+0x2c8]
        mov     rcx, rdx
        shr     rcx, 57
        shl     rdx, 7
        shr     rdx, 7
        mov     rsi, rbx
        shr     rsi, 58
        bzhi    rbx, rbx, r14
        add     rdx, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rbx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rcx
        mov     [rbp+0x288], r8
        mov     [rbp+0x290], r9
        mov     [rbp+0x298], r10
        mov     [rbp+0x2a0], r11
        mov     [rbp+0x2a8], r12
        mov     [rbp+0x2b0], r13
        mov     [rbp+0x2b8], rax
        mov     [rbp+0x2c0], rbx
        mov     [rbp+0x2c8], rdx
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        mov     r8, [rbp+0x2d0]
        add     r8, [r15-0x28]
        sub     r8, [rbp+0x318]
        sub     r8, [rbp+0x318]
        sub     r8, [rbp+0x318]
        mov     r9, [rbp+0x2d8]
        add     r9, [r15-0x28]
        sub     r9, [rbp+0x320]
        sub     r9, [rbp+0x320]
        sub     r9, [rbp+0x320]
        mov     r10, [rbp+0x2e0]
        add     r10, [r15-0x28]
        sub     r10, [rbp+0x328]
        sub     r10, [rbp+0x328]
        sub     r10, [rbp+0x328]
        mov     r11, [rbp+0x2e8]
        add     r11, [r15-0x28]
        sub     r11, [rbp+0x330]
        sub     r11, [rbp+0x330]
        sub     r11, [rbp+0x330]
        mov     r12, [rbp+0x2f0]
        add     r12, [r15-0x28]
        sub     r12, [rbp+0x338]
        sub     r12, [rbp+0x338]
        sub     r12, [rbp+0x338]
        mov     r13, [rbp+0x2f8]
        add     r13, [r15-0x28]
        sub     r13, [rbp+0x340]
        sub     r13, [rbp+0x340]
        sub     r13, [rbp+0x340]
        mov     rax, [rbp+0x300]
        add     rax, [r15-0x28]
        sub     rax, [rbp+0x348]
        sub     rax, [rbp+0x348]
        sub     rax, [rbp+0x348]
        mov     rcx, [rbp+0x308]
        add     rcx, [r15-0x28]
        sub     rcx, [rbp+0x350]
        sub     rcx, [rbp+0x350]
        sub     rcx, [rbp+0x350]
        mov     rdi, [rbp+0x310]
        add     rdi, [r15+0x118]
        sub     rdi, [rbp+0x358]
        sub     rdi, [rbp+0x358]
        sub     rdi, [rbp+0x358]
        mov     rdx, rdi
        shr     rdx, 57
        shl     rdi, 7
        shr     rdi, 7
        mov     rsi, rcx
        shr     rsi, 58
        bzhi    rcx, rcx, r14
        add     rdi, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rcx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rbp+0x2d0], r8
        mov     [rbp+0x2d8], r9
        mov     [rbp+0x2e0], r10
        mov     [rbp+0x2e8], r11
        mov     [rbp+0x2f0], r12
        mov     [rbp+0x2f8], r13
        mov     [rbp+0x300], rax
        mov     [rbp+0x308], rcx
        mov     [rbp+0x310], rdi
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x288]
        lea     rcx, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmul_kmul)
        mov     r8, [rbp+0x3a8]
        shl     r8, 1
        mov     rbx, [rbp+0x360]
        lea     r8, [r8+2*rbx]
        mov     r9, [rbp+0x3b0]
        shl     r9, 1
        mov     rbx, [rbp+0x368]
        lea     r9, [r9+2*rbx]
        mov     r10, [rbp+0x3b8]
        shl     r10, 1
        mov     rbx, [rbp+0x370]
        lea     r10, [r10+2*rbx]
        mov     r11, [rbp+0x3c0]
        shl     r11, 1
        mov     rbx, [rbp+0x378]
        lea     r11, [r11+2*rbx]
        mov     r12, [rbp+0x3c8]
        shl     r12, 1
        mov     rbx, [rbp+0x380]
        lea     r12, [r12+2*rbx]
        mov     r13, [rbp+0x3d0]
        shl     r13, 1
        mov     rbx, [rbp+0x388]
        lea     r13, [r13+2*rbx]
        mov     rax, [rbp+0x3d8]
        shl     rax, 1
        mov     rbx, [rbp+0x390]
        lea     rax, [rax+2*rbx]
        mov     rcx, [rbp+0x3e0]
        shl     rcx, 1
        mov     rbx, [rbp+0x398]
        lea     rcx, [rcx+2*rbx]
        mov     rdi, [rbp+0x3e8]
        shl     rdi, 1
        mov     rbx, [rbp+0x3a0]
        lea     rdi, [rdi+2*rbx]
        mov     rdx, rdi
        shr     rdx, 57
        shl     rdi, 7
        shr     rdi, 7
        mov     rsi, rcx
        shr     rsi, 58
        bzhi    rcx, rcx, r14
        add     rdi, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rcx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rbp+0x3a8], r8
        mov     [rbp+0x3b0], r9
        mov     [rbp+0x3b8], r10
        mov     [rbp+0x3c0], r11
        mov     [rbp+0x3c8], r12
        mov     [rbp+0x3d0], r13
        mov     [rbp+0x3d8], rax
        mov     [rbp+0x3e0], rcx
        mov     [rbp+0x3e8], rdi
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x3f0]
        lea     rsi, [rbp+0x2d0]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x240]
        lea     rcx, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmul_kmul)
        mov     rax, [rbp+0x438]
        shl     rax, 1
        mov     [rbp+0x438], rax
        mov     rax, [rbp+0x440]
        shl     rax, 1
        mov     [rbp+0x440], rax
        mov     rax, [rbp+0x448]
        shl     rax, 1
        mov     [rbp+0x448], rax
        mov     rax, [rbp+0x450]
        shl     rax, 1
        mov     [rbp+0x450], rax
        mov     rax, [rbp+0x458]
        shl     rax, 1
        mov     [rbp+0x458], rax
        mov     rax, [rbp+0x460]
        shl     rax, 1
        mov     [rbp+0x460], rax
        mov     rax, [rbp+0x468]
        shl     rax, 1
        mov     [rbp+0x468], rax
        mov     rax, [rbp+0x470]
        shl     rax, 1
        mov     [rbp+0x470], rax
        mov     rax, [rbp+0x478]
        shl     rax, 1
        mov     [rbp+0x478], rax
        mov     rax, [rbp+0x318]
        shl     rax, 2
        mov     [rbp+0x240], rax
        mov     rax, [rbp+0x320]
        shl     rax, 2
        mov     [rbp+0x248], rax
        mov     rax, [rbp+0x328]
        shl     rax, 2
        mov     [rbp+0x250], rax
        mov     rax, [rbp+0x330]
        shl     rax, 2
        mov     [rbp+0x258], rax
        mov     rax, [rbp+0x338]
        shl     rax, 2
        mov     [rbp+0x260], rax
        mov     rax, [rbp+0x340]
        shl     rax, 2
        mov     [rbp+0x268], rax
        mov     rax, [rbp+0x348]
        shl     rax, 2
        mov     [rbp+0x270], rax
        mov     rax, [rbp+0x350]
        shl     rax, 2
        mov     [rbp+0x278], rax
        mov     rax, [rbp+0x358]
        shl     rax, 2
        mov     [rbp+0x280], rax
        mov     r8, [rbp+0x240]
        mov     r9, [rbp+0x248]
        mov     r10, [rbp+0x250]
        mov     r11, [rbp+0x258]
        mov     r12, [rbp+0x260]
        mov     r13, [rbp+0x268]
        mov     rax, [rbp+0x270]
        mov     rbx, [rbp+0x278]
        mov     rdx, [rbp+0x280]
        mov     rcx, rdx
        shr     rcx, 57
        shl     rdx, 7
        shr     rdx, 7
        mov     rsi, rbx
        shr     rsi, 58
        bzhi    rbx, rbx, r14
        add     rdx, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rbx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rcx
        mov     [rbp+0x240], r8
        mov     [rbp+0x248], r9
        mov     [rbp+0x250], r10
        mov     [rbp+0x258], r11
        mov     [rbp+0x260], r12
        mov     [rbp+0x268], r13
        mov     [rbp+0x270], rax
        mov     [rbp+0x278], rbx
        mov     [rbp+0x280], rdx
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x288]
        lea     rcx, [rbp+0x240]
        CFI_CALL(Lp521_jscalarmul_kmul)
        mov     rax, [rbp+0x360]
        shl     rax, 3
        mov     [rbp+0x240], rax
        mov     rax, [rbp+0x368]
        shl     rax, 3
        mov     [rbp+0x248], rax
        mov     rax, [rbp+0x370]
        shl     rax, 3
        mov     [rbp+0x250], rax
        mov     rax, [rbp+0x378]
        shl     rax, 3
        mov     [rbp+0x258], rax
        mov     rax, [rbp+0x380]
        shl     rax, 3
        mov     [rbp+0x260], rax
        mov     rax, [rbp+0x388]
        shl     rax, 3
        mov     [rbp+0x268], rax
        mov     rax, [rbp+0x390]
        shl     rax, 3
        mov     [rbp+0x270], rax
        mov     rax, [rbp+0x398]
        shl     rax, 3
        mov     [rbp+0x278], rax
        mov     rax, [rbp+0x3a0]
        shl     rax, 3
        mov     [rbp+0x280], rax
        mov     r8, [rbp+0x240]
        mov     r9, [rbp+0x248]
        mov     r10, [rbp+0x250]
        mov     r11, [rbp+0x258]
        mov     r12, [rbp+0x260]
        mov     r13, [rbp+0x268]
        mov     rax, [rbp+0x270]
        mov     rbx, [rbp+0x278]
        mov     rdx, [rbp+0x280]
        mov     rcx, rdx
        shr     rcx, 57
        shl     rdx, 7
        shr     rdx, 7
        mov     rsi, rbx
        shr     rsi, 58
        bzhi    rbx, rbx, r14
        add     rdx, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rbx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rcx
        mov     [rbp+0x240], r8
        mov     [rbp+0x248], r9
        mov     [rbp+0x250], r10
        mov     [rbp+0x258], r11
        mov     [rbp+0x260], r12
        mov     [rbp+0x268], r13
        mov     [rbp+0x270], rax
        mov     [rbp+0x278], rbx
        mov     [rbp+0x280], rdx
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x3f0]
        lea     rcx, [rbp+0x240]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x240]
        lea     rsi, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        mov     r8, [rbp+0x240]
        add     r8, [r15+0x78]
        imul    rbx, [rbp+0x3f0], -4
        add     r8, rbx
        sub     r8, [rbp+0x2d0]
        sub     r8, [rbp+0x2d0]
        mov     r9, [rbp+0x248]
        add     r9, [r15+0x78]
        imul    rbx, [rbp+0x3f8], -4
        add     r9, rbx
        sub     r9, [rbp+0x2d8]
        sub     r9, [rbp+0x2d8]
        mov     r10, [rbp+0x250]
        add     r10, [r15+0x78]
        imul    rbx, [rbp+0x400], -4
        add     r10, rbx
        sub     r10, [rbp+0x2e0]
        sub     r10, [rbp+0x2e0]
        mov     r11, [rbp+0x258]
        add     r11, [r15+0x78]
        imul    rbx, [rbp+0x408], -4
        add     r11, rbx
        sub     r11, [rbp+0x2e8]
        sub     r11, [rbp+0x2e8]
        mov     r12, [rbp+0x260]
        add     r12, [r15+0x78]
        imul    rbx, [rbp+0x410], -4
        add     r12, rbx
        sub     r12, [rbp+0x2f0]
        sub     r12, [rbp+0x2f0]
        mov     r13, [rbp+0x268]
        add     r13, [r15+0x78]
        imul    rbx, [rbp+0x418], -4
        add     r13, rbx
        sub     r13, [rbp+0x2f8]
        sub     r13, [rbp+0x2f8]
        mov     rax, [rbp+0x270]
        add     rax, [r15+0x78]
        imul    rbx, [rbp+0x420], -4
        add     rax, rbx
        sub     rax, [rbp+0x300]
        sub     rax, [rbp+0x300]
        mov     rcx, [rbp+0x278]
        add     rcx, [r15+0x78]
        imul    rbx, [rbp+0x428], -4
        add     rcx, rbx
        sub     rcx, [rbp+0x308]
        sub     rcx, [rbp+0x308]
        mov     rdi, [rbp+0x280]
        add     rdi, [r15+0x120]
        imul    rbx, [rbp+0x430], -4
        add     rdi, rbx
        sub     rdi, [rbp+0x310]
        sub     rdi, [rbp+0x310]
        mov     rdx, rdi
        shr     rdx, 57
        shl     rdi, 7
        shr     rdi, 7
        mov     rsi, rcx
        shr     rsi, 58
        bzhi    rcx, rcx, r14
        add     rdi, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rcx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rbp+0x240], r8
        mov     [rbp+0x248], r9
        mov     [rbp+0x250], r10
        mov     [rbp+0x258], r11
        mov     [rbp+0x260], r12
        mov     [rbp+0x268], r13
        mov     [rbp+0x270], rax
        mov     [rbp+0x278], rcx
        mov     [rbp+0x280], rdi
        lea     rdi, [rbp+0x318]
        lea     rsi, [rbp+0x2d0]
        lea     rdx, [rbp+0x240]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x360]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x318]
        CFI_CALL(Lp521_jscalarmul_kmul)
        mov     r8, [rbp+0x360]
        shl     r8, 1
        add     r8, [rbp+0x288]
        mov     r9, [rbp+0x368]
        shl     r9, 1
        add     r9, [rbp+0x290]
        mov     r10, [rbp+0x370]
        shl     r10, 1
        add     r10, [rbp+0x298]
        mov     r11, [rbp+0x378]
        shl     r11, 1
        add     r11, [rbp+0x2a0]
        mov     r12, [rbp+0x380]
        shl     r12, 1
        add     r12, [rbp+0x2a8]
        mov     r13, [rbp+0x388]
        shl     r13, 1
        add     r13, [rbp+0x2b0]
        mov     rax, [rbp+0x390]
        shl     rax, 1
        add     rax, [rbp+0x2b8]
        mov     rcx, [rbp+0x398]
        shl     rcx, 1
        add     rcx, [rbp+0x2c0]
        mov     rdi, [rbp+0x3a0]
        shl     rdi, 1
        add     rdi, [rbp+0x2c8]
        mov     rdx, rdi
        shr     rdx, 57
        shl     rdi, 7
        shr     rdi, 7
        mov     rsi, rcx
        shr     rsi, 58
        bzhi    rcx, rcx, r14
        add     rdi, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rcx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rbp+0x360], r8
        mov     [rbp+0x368], r9
        mov     [rbp+0x370], r10
        mov     [rbp+0x378], r11
        mov     [rbp+0x380], r12
        mov     [rbp+0x388], r13
        mov     [rbp+0x390], rax
        mov     [rbp+0x398], rcx
        mov     [rbp+0x3a0], rdi
        mov     rax, [rbp+0x318]
        mov     rbx, [rbp+0x3f0]
        lea     rax, [rax+4*rbx]
        mov     [rbp+0x480], rax
        mov     rax, [rbp+0x320]
        mov     rbx, [rbp+0x3f8]
        lea     rax, [rax+4*rbx]
        mov     [rbp+0x488], rax
        mov     rax, [rbp+0x328]
        mov     rbx, [rbp+0x400]
        lea     rax, [rax+4*rbx]
        mov     [rbp+0x490], rax
        mov     rax, [rbp+0x330]
        mov     rbx, [rbp+0x408]
        lea     rax, [rax+4*rbx]
        mov     [rbp+0x498], rax
        mov     rax, [rbp+0x338]
        mov     rbx, [rbp+0x410]
        lea     rax, [rax+4*rbx]
        mov     [rbp+0x4a0], rax
        mov     rax, [rbp+0x340]
        mov     rbx, [rbp+0x418]
        lea     rax, [rax+4*rbx]
        mov     [rbp+0x4a8], rax
        mov     rax, [rbp+0x348]
        mov     rbx, [rbp+0x420]
        lea     rax, [rax+4*rbx]
        mov     [rbp+0x4b0], rax
        mov     rax, [rbp+0x350]
        mov     rbx, [rbp+0x428]
        lea     rax, [rax+4*rbx]
        mov     [rbp+0x4b8], rax
        mov     rax, [rbp+0x358]
        mov     rbx, [rbp+0x430]
        lea     rax, [rax+4*rbx]
        mov     [rbp+0x4c0], rax
        lea     rdi, [rbp+0x3f0]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x360]
        CFI_CALL(Lp521_jscalarmul_kmul)
        mov     r8, [rbp+0x480]
        mov     r9, [rbp+0x488]
        mov     r10, [rbp+0x490]
        mov     r11, [rbp+0x498]
        mov     r12, [rbp+0x4a0]
        mov     r13, [rbp+0x4a8]
        mov     rax, [rbp+0x4b0]
        mov     rbx, [rbp+0x4b8]
        mov     rdx, [rbp+0x4c0]
        mov     rcx, rdx
        shr     rcx, 57
        shl     rdx, 7
        shr     rdx, 7
        mov     rsi, rbx
        shr     rsi, 58
        bzhi    rbx, rbx, r14
        add     rdx, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rbx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rcx
        mov     [rbp+0x480], r8
        mov     [rbp+0x488], r9
        mov     [rbp+0x490], r10
        mov     [rbp+0x498], r11
        mov     [rbp+0x4a0], r12
        mov     [rbp+0x4a8], r13
        mov     [rbp+0x4b0], rax
        mov     [rbp+0x4b8], rbx
        mov     [rbp+0x4c0], rdx
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x318]
        lea     rcx, [rbp+0x480]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x3a8]
        lea     rdx, [rbp+0x3f0]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x318]
        lea     rsi, [rbp+0x360]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x3f0]
        lea     rsi, [rbp+0x240]
        lea     rcx, [rbp+0x318]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x240]
        lea     rsi, [rbp+0x318]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x480]
        lea     rsi, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        mov     r8, [rbp+0x480]
        add     r8, [r15+0x28]
        sub     r8, [rbp+0x3f0]
        sub     r8, [rbp+0x3f0]
        mov     r9, [rbp+0x488]
        add     r9, [r15+0x28]
        sub     r9, [rbp+0x3f8]
        sub     r9, [rbp+0x3f8]
        mov     r10, [rbp+0x490]
        add     r10, [r15+0x28]
        sub     r10, [rbp+0x400]
        sub     r10, [rbp+0x400]
        mov     r11, [rbp+0x498]
        add     r11, [r15+0x28]
        sub     r11, [rbp+0x408]
        sub     r11, [rbp+0x408]
        mov     r12, [rbp+0x4a0]
        add     r12, [r15+0x28]
        sub     r12, [rbp+0x410]
        sub     r12, [rbp+0x410]
        mov     r13, [rbp+0x4a8]
        add     r13, [r15+0x28]
        sub     r13, [rbp+0x418]
        sub     r13, [rbp+0x418]
        mov     rax, [rbp+0x4b0]
        add     rax, [r15+0x28]
        sub     rax, [rbp+0x420]
        sub     rax, [rbp+0x420]
        mov     rcx, [rbp+0x4b8]
        add     rcx, [r15+0x28]
        sub     rcx, [rbp+0x428]
        sub     rcx, [rbp+0x428]
        mov     rdi, [rbp+0x4c0]
        add     rdi, [r15+0xa0]
        sub     rdi, [rbp+0x430]
        sub     rdi, [rbp+0x430]
        mov     rdx, rdi
        shr     rdx, 57
        shl     rdi, 7
        shr     rdi, 7
        mov     rsi, rcx
        shr     rsi, 58
        bzhi    rcx, rcx, r14
        add     rdi, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rcx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rbp+0x480], r8
        mov     [rbp+0x488], r9
        mov     [rbp+0x490], r10
        mov     [rbp+0x498], r11
        mov     [rbp+0x4a0], r12
        mov     [rbp+0x4a8], r13
        mov     [rbp+0x4b0], rax
        mov     [rbp+0x4b8], rcx
        mov     [rbp+0x4c0], rdi
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x480]
        lea     rdx, [rbp+0x3f0]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x510]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x4c8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        mov     r8, [rbp+0x510]
        shl     r8, 1
        add     r8, [rbp+0x240]
        mov     r9, [rbp+0x518]
        shl     r9, 1
        add     r9, [rbp+0x248]
        mov     r10, [rbp+0x520]
        shl     r10, 1
        add     r10, [rbp+0x250]
        mov     r11, [rbp+0x528]
        shl     r11, 1
        add     r11, [rbp+0x258]
        mov     r12, [rbp+0x530]
        shl     r12, 1
        add     r12, [rbp+0x260]
        mov     r13, [rbp+0x538]
        shl     r13, 1
        add     r13, [rbp+0x268]
        mov     rax, [rbp+0x540]
        shl     rax, 1
        add     rax, [rbp+0x270]
        mov     rcx, [rbp+0x548]
        shl     rcx, 1
        add     rcx, [rbp+0x278]
        mov     rdi, [rbp+0x550]
        shl     rdi, 1
        add     rdi, [rbp+0x280]
        mov     rdx, rdi
        shr     rdx, 57
        shl     rdi, 7
        shr     rdi, 7
        mov     rsi, rcx
        shr     rsi, 58
        bzhi    rcx, rcx, r14
        add     rdi, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rcx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rbp+0x510], r8
        mov     [rbp+0x518], r9
        mov     [rbp+0x520], r10
        mov     [rbp+0x528], r11
        mov     [rbp+0x530], r12
        mov     [rbp+0x538], r13
        mov     [rbp+0x540], rax
        mov     [rbp+0x548], rcx
        mov     [rbp+0x550], rdi
        lea     rdi, [rbp+0x558]
        lea     rsi, [rbp+0x4c8]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x510]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x4c8]
        lea     rdx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmul_ladd)
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x510]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x558]
        lea     rsi, [rbp+0x480]
        lea     rcx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x4c8]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        mov     r8, [rbp+0x3a8]
        add     r8, [r15+0x28]
        sub     r8, [rbp+0x558]
        sub     r8, [rbp+0x558]
        mov     r9, [rbp+0x3b0]
        add     r9, [r15+0x28]
        sub     r9, [rbp+0x560]
        sub     r9, [rbp+0x560]
        mov     r10, [rbp+0x3b8]
        add     r10, [r15+0x28]
        sub     r10, [rbp+0x568]
        sub     r10, [rbp+0x568]
        mov     r11, [rbp+0x3c0]
        add     r11, [r15+0x28]
        sub     r11, [rbp+0x570]
        sub     r11, [rbp+0x570]
        mov     r12, [rbp+0x3c8]
        add     r12, [r15+0x28]
        sub     r12, [rbp+0x578]
        sub     r12, [rbp+0x578]
        mov     r13, [rbp+0x3d0]
        add     r13, [r15+0x28]
        sub     r13, [rbp+0x580]
        sub     r13, [rbp+0x580]
        mov     rax, [rbp+0x3d8]
        add     rax, [r15+0x28]
        sub     rax, [rbp+0x588]
        sub     rax, [rbp+0x588]
        mov     rcx, [rbp+0x3e0]
        add     rcx, [r15+0x28]
        sub     rcx, [rbp+0x590]
        sub     rcx, [rbp+0x590]
        mov     rdi, [rbp+0x3e8]
        add     rdi, [r15+0xa0]
        sub     rdi, [rbp+0x598]
        sub     rdi, [rbp+0x598]
        mov     rdx, rdi
        shr     rdx, 57
        shl     rdi, 7
        shr     rdi, 7
        mov     rsi, rcx
        shr     rsi, 58
        bzhi    rcx, rcx, r14
        add     rdi, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rcx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rbp+0x3a8], r8
        mov     [rbp+0x3b0], r9
        mov     [rbp+0x3b8], r10
        mov     [rbp+0x3c0], r11
        mov     [rbp+0x3c8], r12
        mov     [rbp+0x3d0], r13
        mov     [rbp+0x3d8], rax
        mov     [rbp+0x3e0], rcx
        mov     [rbp+0x3e8], rdi
        lea     rdi, [rbp+0x5e8]
        lea     rsi, [rbp+0x3a8]
        lea     rdx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x558]
        lea     rsi, [rbp+0x4c8]
        lea     rcx, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        mov     r8, [rbp+0x558]
        shl     r8, 1
        add     r8, [rbp+0x5a0]
        mov     r9, [rbp+0x560]
        shl     r9, 1
        add     r9, [rbp+0x5a8]
        mov     r10, [rbp+0x568]
        shl     r10, 1
        add     r10, [rbp+0x5b0]
        mov     r11, [rbp+0x570]
        shl     r11, 1
        add     r11, [rbp+0x5b8]
        mov     r12, [rbp+0x578]
        shl     r12, 1
        add     r12, [rbp+0x5c0]
        mov     r13, [rbp+0x580]
        shl     r13, 1
        add     r13, [rbp+0x5c8]
        mov     rax, [rbp+0x588]
        shl     rax, 1
        add     rax, [rbp+0x5d0]
        mov     rcx, [rbp+0x590]
        shl     rcx, 1
        add     rcx, [rbp+0x5d8]
        mov     rdi, [rbp+0x598]
        shl     rdi, 1
        add     rdi, [rbp+0x5e0]
        mov     rdx, rdi
        shr     rdx, 57
        shl     rdi, 7
        shr     rdi, 7
        mov     rsi, rcx
        shr     rsi, 58
        bzhi    rcx, rcx, r14
        add     rdi, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rcx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rbp+0x558], r8
        mov     [rbp+0x560], r9
        mov     [rbp+0x568], r10
        mov     [rbp+0x570], r11
        mov     [rbp+0x578], r12
        mov     [rbp+0x580], r13
        mov     [rbp+0x588], rax
        mov     [rbp+0x590], rcx
        mov     [rbp+0x598], rdi
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x5e8]
        lea     rsi, [rbp+0x4c8]
        lea     rcx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x5e8]
        lea     rsi, [rbp+0x5e8]
        lea     rdx, [rbp+0x5a0]
        CFI_CALL(Lp521_jscalarmul_ladd)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x4c8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x4c8]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        mov     r8, [rbp+0x4c8]
        add     r8, [r15+0x28]
        sub     r8, [rbp+0x5a0]
        sub     r8, [rbp+0x5a0]
        mov     r9, [rbp+0x4d0]
        add     r9, [r15+0x28]
        sub     r9, [rbp+0x5a8]
        sub     r9, [rbp+0x5a8]
        mov     r10, [rbp+0x4d8]
        add     r10, [r15+0x28]
        sub     r10, [rbp+0x5b0]
        sub     r10, [rbp+0x5b0]
        mov     r11, [rbp+0x4e0]
        add     r11, [r15+0x28]
        sub     r11, [rbp+0x5b8]
        sub     r11, [rbp+0x5b8]
        mov     r12, [rbp+0x4e8]
        add     r12, [r15+0x28]
        sub     r12, [rbp+0x5c0]
        sub     r12, [rbp+0x5c0]
        mov     r13, [rbp+0x4f0]
        add     r13, [r15+0x28]
        sub     r13, [rbp+0x5c8]
        sub     r13, [rbp+0x5c8]
        mov     rax, [rbp+0x4f8]
        add     rax, [r15+0x28]
        sub     rax, [rbp+0x5d0]
        sub     rax, [rbp+0x5d0]
        mov     rcx, [rbp+0x500]
        add     rcx, [r15+0x28]
        sub     rcx, [rbp+0x5d8]
        sub     rcx, [rbp+0x5d8]
        mov     rdi, [rbp+0x508]
        add     rdi, [r15+0xa0]
        sub     rdi, [rbp+0x5e0]
        sub     rdi, [rbp+0x5e0]
        mov     rdx, rdi
        shr     rdx, 57
        shl     rdi, 7
        shr     rdi, 7
        mov     rsi, rcx
        shr     rsi, 58
        bzhi    rcx, rcx, r14
        add     rdi, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rcx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rbp+0x4c8], r8
        mov     [rbp+0x4d0], r9
        mov     [rbp+0x4d8], r10
        mov     [rbp+0x4e0], r11
        mov     [rbp+0x4e8], r12
        mov     [rbp+0x4f0], r13
        mov     [rbp+0x4f8], rax
        mov     [rbp+0x500], rcx
        mov     [rbp+0x508], rdi
        lea     rdi, [rbp+0x1108]
        lea     rsi, [rbp+0x4c8]
        lea     rdx, [rbp+0x5a0]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x1150]
        lea     rsi, [rbp+0x5e8]
        lea     rcx, [rbp+0x1108]
        CFI_CALL(Lp521_jscalarmul_kmul)
        mov     r8, [rbp+0x1150]
        shl     r8, 1
        add     r8, [rbp+0x3a8]
        mov     r9, [rbp+0x1158]
        shl     r9, 1
        add     r9, [rbp+0x3b0]
        mov     r10, [rbp+0x1160]
        shl     r10, 1
        add     r10, [rbp+0x3b8]
        mov     r11, [rbp+0x1168]
        shl     r11, 1
        add     r11, [rbp+0x3c0]
        mov     r12, [rbp+0x1170]
        shl     r12, 1
        add     r12, [rbp+0x3c8]
        mov     r13, [rbp+0x1178]
        shl     r13, 1
        add     r13, [rbp+0x3d0]
        mov     rax, [rbp+0x1180]
        shl     rax, 1
        add     rax, [rbp+0x3d8]
        mov     rcx, [rbp+0x1188]
        shl     rcx, 1
        add     rcx, [rbp+0x3e0]
        mov     rdi, [rbp+0x1190]
        shl     rdi, 1
        add     rdi, [rbp+0x3e8]
        mov     rdx, rdi
        shr     rdx, 57
        shl     rdi, 7
        shr     rdi, 7
        mov     rsi, rcx
        shr     rsi, 58
        bzhi    rcx, rcx, r14
        add     rdi, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rcx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rbp+0x1150], r8
        mov     [rbp+0x1158], r9
        mov     [rbp+0x1160], r10
        mov     [rbp+0x1168], r11
        mov     [rbp+0x1170], r12
        mov     [rbp+0x1178], r13
        mov     [rbp+0x1180], rax
        mov     [rbp+0x1188], rcx
        mov     [rbp+0x1190], rdi
        lea     rdi, [rbp+0x1198]
        lea     rsi, [rbp+0x1108]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x1108]
        lea     rsi, [rbp+0x5e8]
        lea     rcx, [rbp+0x1150]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1108]
        lea     rsi, [rbp+0x1108]
        lea     rdx, [rbp+0x1198]
        CFI_CALL(Lp521_jscalarmul_ladd)
        lea     rdi, [rbp+0x5e8]
        lea     rsi, [rbp+0x1150]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x1198]
        lea     rsi, [rbp+0x4c8]
        lea     rcx, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x1228]
        lea     rsi, [rbp+0x1108]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        mov     r8, [rbp+0x1228]
        add     r8, [r15+0x28]
        sub     r8, [rbp+0x1198]
        sub     r8, [rbp+0x1198]
        mov     r9, [rbp+0x1230]
        add     r9, [r15+0x28]
        sub     r9, [rbp+0x11a0]
        sub     r9, [rbp+0x11a0]
        mov     r10, [rbp+0x1238]
        add     r10, [r15+0x28]
        sub     r10, [rbp+0x11a8]
        sub     r10, [rbp+0x11a8]
        mov     r11, [rbp+0x1240]
        add     r11, [r15+0x28]
        sub     r11, [rbp+0x11b0]
        sub     r11, [rbp+0x11b0]
        mov     r12, [rbp+0x1248]
        add     r12, [r15+0x28]
        sub     r12, [rbp+0x11b8]
        sub     r12, [rbp+0x11b8]
        mov     r13, [rbp+0x1250]
        add     r13, [r15+0x28]
        sub     r13, [rbp+0x11c0]
        sub     r13, [rbp+0x11c0]
        mov     rax, [rbp+0x1258]
        add     rax, [r15+0x28]
        sub     rax, [rbp+0x11c8]
        sub     rax, [rbp+0x11c8]
        mov     rcx, [rbp+0x1260]
        add     rcx, [r15+0x28]
        sub     rcx, [rbp+0x11d0]
        sub     rcx, [rbp+0x11d0]
        mov     rdi, [rbp+0x1268]
        add     rdi, [r15+0xa0]
        sub     rdi, [rbp+0x11d8]
        sub     rdi, [rbp+0x11d8]
        mov     rdx, rdi
        shr     rdx, 57
        shl     rdi, 7
        shr     rdi, 7
        mov     rsi, rcx
        shr     rsi, 58
        bzhi    rcx, rcx, r14
        add     rdi, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rcx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rbp+0x1228], r8
        mov     [rbp+0x1230], r9
        mov     [rbp+0x1238], r10
        mov     [rbp+0x1240], r11
        mov     [rbp+0x1248], r12
        mov     [rbp+0x1250], r13
        mov     [rbp+0x1258], rax
        mov     [rbp+0x1260], rcx
        mov     [rbp+0x1268], rdi
        lea     rdi, [rbp+0x1348]
        lea     rsi, [rbp+0x1228]
        lea     rdx, [rbp+0x1198]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x1390]
        lea     rsi, [rbp+0x1108]
        lea     rcx, [rbp+0x1348]
        CFI_CALL(Lp521_jscalarmul_kmul)
        mov     r8, [rbp+0x1390]
        shl     r8, 1
        add     r8, [rbp+0x4c8]
        mov     r9, [rbp+0x1398]
        shl     r9, 1
        add     r9, [rbp+0x4d0]
        mov     r10, [rbp+0x13a0]
        shl     r10, 1
        add     r10, [rbp+0x4d8]
        mov     r11, [rbp+0x13a8]
        shl     r11, 1
        add     r11, [rbp+0x4e0]
        mov     r12, [rbp+0x13b0]
        shl     r12, 1
        add     r12, [rbp+0x4e8]
        mov     r13, [rbp+0x13b8]
        shl     r13, 1
        add     r13, [rbp+0x4f0]
        mov     rax, [rbp+0x13c0]
        shl     rax, 1
        add     rax, [rbp+0x4f8]
        mov     rcx, [rbp+0x13c8]
        shl     rcx, 1
        add     rcx, [rbp+0x500]
        mov     rdi, [rbp+0x13d0]
        shl     rdi, 1
        add     rdi, [rbp+0x508]
        mov     rdx, rdi
        shr     rdx, 57
        shl     rdi, 7
        shr     rdi, 7
        mov     rsi, rcx
        shr     rsi, 58
        bzhi    rcx, rcx, r14
        add     rdi, rsi
        mov     rsi, rax
        shr     rsi, 58
        bzhi    rax, rax, r14
        add     rcx, rsi
        mov     rsi, r13
        shr     rsi, 58
        bzhi    r13, r13, r14
        add     rax, rsi
        mov     rsi, r12
        shr     rsi, 58
        bzhi    r12, r12, r14
        add     r13, rsi
        mov     rsi, r11
        shr     rsi, 58
        bzhi    r11, r11, r14
        add     r12, rsi
        mov     rsi, r10
        shr     rsi, 58
        bzhi    r10, r10, r14
        add     r11, rsi
        mov     rsi, r9
        shr     rsi, 58
        bzhi    r9, r9, r14
        add     r10, rsi
        mov     rsi, r8
        shr     rsi, 58
        bzhi    r8, r8, r14
        add     r9, rsi
        add     r8, rdx
        mov     [rbp+0x1390], r8
        mov     [rbp+0x1398], r9
        mov     [rbp+0x13a0], r10
        mov     [rbp+0x13a8], r11
        mov     [rbp+0x13b0], r12
        mov     [rbp+0x13b8], r13
        mov     [rbp+0x13c0], rax
        mov     [rbp+0x13c8], rcx
        mov     [rbp+0x13d0], rdi
        lea     rdi, [rbp+0x1108]
        lea     rsi, [rbp+0x318]
        lea     rcx, [rbp+0x360]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1348]
        lea     rsi, [rbp+0x2d0]
        lea     rcx, [rbp+0x318]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x288]
        lea     rcx, [rbp+0x1108]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x5e8]
        lea     rcx, [rbp+0x1150]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x318]
        lea     rsi, [rbp+0x5a0]
        lea     rcx, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x510]
        lea     rcx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmul_kmul)
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x5a0]
        mov     [rbp+0x3a8], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x5a8]
        mov     [rbp+0x3b0], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x5b0]
        mov     [rbp+0x3b8], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x5b8]
        mov     [rbp+0x3c0], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x5c0]
        mov     [rbp+0x3c8], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x5c8]
        mov     [rbp+0x3d0], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x5d0]
        mov     [rbp+0x3d8], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x5d8]
        mov     [rbp+0x3e0], rax
        mov     rax, [r15+0x38]
        sub     rax, [rbp+0x5e0]
        mov     [rbp+0x3e8], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x1390]
        mov     [rbp+0x558], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x1398]
        mov     [rbp+0x560], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x13a0]
        mov     [rbp+0x568], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x13a8]
        mov     [rbp+0x570], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x13b0]
        mov     [rbp+0x578], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x13b8]
        mov     [rbp+0x580], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x13c0]
        mov     [rbp+0x588], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x13c8]
        mov     [rbp+0x590], rax
        mov     rax, [r15+0x38]
        sub     rax, [rbp+0x13d0]
        mov     [rbp+0x598], rax
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x288]
        lea     rcx, [rbp+0x1150]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x480]
        lea     rdx, [rbp+0x1348]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x5e8]
        lea     rsi, [rbp+0x1228]
        lea     rdx, [rbp+0x318]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x1108]
        lea     rsi, [rbp+0x5a0]
        lea     rcx, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x1108]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1150]
        lea     rsi, [rbp+0x288]
        lea     rcx, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        mov     rax, [rbp+0x5a0]
        shl     rax, 1
        mov     [rbp+0x5e8], rax
        mov     rax, [rbp+0x5a8]
        shl     rax, 1
        mov     [rbp+0x5f0], rax
        mov     rax, [rbp+0x5b0]
        shl     rax, 1
        mov     [rbp+0x5f8], rax
        mov     rax, [rbp+0x5b8]
        shl     rax, 1
        mov     [rbp+0x600], rax
        mov     rax, [rbp+0x5c0]
        shl     rax, 1
        mov     [rbp+0x608], rax
        mov     rax, [rbp+0x5c8]
        shl     rax, 1
        mov     [rbp+0x610], rax
        mov     rax, [rbp+0x5d0]
        shl     rax, 1
        mov     [rbp+0x618], rax
        mov     rax, [rbp+0x5d8]
        shl     rax, 1
        mov     [rbp+0x620], rax
        mov     rax, [rbp+0x5e0]
        shl     rax, 1
        mov     [rbp+0x628], rax
        mov     rax, [rbp+0x1150]
        shl     rax, 1
        mov     [rbp+0x1390], rax
        mov     rax, [rbp+0x1158]
        shl     rax, 1
        mov     [rbp+0x1398], rax
        mov     rax, [rbp+0x1160]
        shl     rax, 1
        mov     [rbp+0x13a0], rax
        mov     rax, [rbp+0x1168]
        shl     rax, 1
        mov     [rbp+0x13a8], rax
        mov     rax, [rbp+0x1170]
        shl     rax, 1
        mov     [rbp+0x13b0], rax
        mov     rax, [rbp+0x1178]
        shl     rax, 1
        mov     [rbp+0x13b8], rax
        mov     rax, [rbp+0x1180]
        shl     rax, 1
        mov     [rbp+0x13c0], rax
        mov     rax, [rbp+0x1188]
        shl     rax, 1
        mov     [rbp+0x13c8], rax
        mov     rax, [rbp+0x1190]
        shl     rax, 1
        mov     [rbp+0x13d0], rax
        lea     rdi, [rbp+0x13d8]
        lea     rsi, [rbp+0x438]
        lea     rcx, [rbp+0x360]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x360]
        lea     rsi, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x1390]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x1390]
        lea     rsi, [rbp+0x5a0]
        lea     rcx, [rbp+0x360]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x1150]
        lea     rcx, [rbp+0x438]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1150]
        lea     rsi, [rbp+0x13d8]
        lea     rcx, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x5e8]
        lea     rsi, [rbp+0x1150]
        lea     rcx, [rbp+0x1b70]
        CFI_CALL(Lp521_jscalarmul_kmul)
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x240]
        mov     [rbp+0x1150], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x248]
        mov     [rbp+0x1158], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x250]
        mov     [rbp+0x1160], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x258]
        mov     [rbp+0x1168], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x260]
        mov     [rbp+0x1170], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x268]
        mov     [rbp+0x1178], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x270]
        mov     [rbp+0x1180], rax
        mov     rax, [r15+0x10]
        sub     rax, [rbp+0x278]
        mov     [rbp+0x1188], rax
        mov     rax, [r15+0x38]
        sub     rax, [rbp+0x280]
        mov     [rbp+0x1190], rax
        lea     rdi, [rbp+0x240]
        lea     rsi, [rbp+0x480]
        lea     rcx, [rbp+0x360]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x480]
        lea     rsi, [rbp+0x1348]
        lea     rcx, [rbp+0x360]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1fa8]
        lea     rsi, [rbp+0x2d0]
        lea     rcx, [rbp+0x1390]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1348]
        lea     rsi, [rbp+0x3f0]
        lea     rcx, [rbp+0x360]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x2038]
        lea     rsi, [rbp+0x1390]
        lea     rcx, [rbp+0x1150]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x360]
        lea     rsi, [rbp+0x318]
        lea     rcx, [rbp+0x438]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x12b8]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x5a0]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x318]
        lea     rsi, [rbp+0x1198]
        lea     rcx, [rbp+0x438]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1738]
        lea     rsi, [rbp+0x4c8]
        lea     rcx, [rbp+0x5a0]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x3f0]
        lea     rsi, [rbp+0x1228]
        lea     rcx, [rbp+0x438]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x19c0]
        lea     rsi, [rbp+0x558]
        lea     rcx, [rbp+0x5a0]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x510]
        lea     rdx, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x510]
        lea     rdx, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmul_ladd)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x1108]
        lea     rcx, [rbp+0x438]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x1108]
        lea     rcx, [rbp+0x4c8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x240]
        lea     rdx, [rbp+0x480]
        CFI_CALL(Lp521_jscalarmul_ladd)
        lea     rdi, [rbp+0x240]
        lea     rsi, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x240]
        lea     rsi, [rbp+0x240]
        lea     rdx, [rbp+0x4c8]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x510]
        lea     rsi, [rbp+0x438]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x510]
        lea     rsi, [rbp+0x510]
        lea     rdx, [rbp+0x4c8]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x480]
        lea     rdx, [rbp+0x240]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x480]
        lea     rdx, [rbp+0x510]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x1df8]
        lea     rsi, [rbp+0x2d0]
        lea     rcx, [rbp+0x4c8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1df8]
        lea     rsi, [rbp+0x1df8]
        lea     rdx, [rbp+0x1fa8]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x1d68]
        lea     rsi, [rbp+0x438]
        lea     rcx, [rbp+0x5a0]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1d68]
        lea     rsi, [rbp+0x1d68]
        lea     rdx, [rbp+0x1fa8]
        CFI_CALL(Lp521_jscalarmul_ladd)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x558]
        lea     rdx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x558]
        lea     rdx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmul_ladd)
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x2d0]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x438]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x3f0]
        lea     rdx, [rbp+0x360]
        CFI_CALL(Lp521_jscalarmul_ladd)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x438]
        lea     rdx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x4c8]
        lea     rdx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x360]
        lea     rdx, [rbp+0x438]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x558]
        lea     rsi, [rbp+0x360]
        lea     rdx, [rbp+0x4c8]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x1e40]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1e40]
        lea     rsi, [rbp+0x1e40]
        lea     rdx, [rbp+0x12b8]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x1978]
        lea     rsi, [rbp+0x2d0]
        lea     rcx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1978]
        lea     rsi, [rbp+0x1978]
        lea     rdx, [rbp+0x12b8]
        CFI_CALL(Lp521_jscalarmul_ladd)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x318]
        lea     rdx, [rbp+0x480]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x318]
        lea     rdx, [rbp+0x1348]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x318]
        lea     rdx, [rbp+0x510]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x558]
        lea     rsi, [rbp+0x318]
        lea     rdx, [rbp+0x240]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x3f0]
        lea     rdx, [rbp+0x480]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x1108]
        lea     rsi, [rbp+0x3f0]
        lea     rdx, [rbp+0x1348]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x1150]
        lea     rsi, [rbp+0x3f0]
        lea     rdx, [rbp+0x510]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x1198]
        lea     rsi, [rbp+0x3f0]
        lea     rdx, [rbp+0x240]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x1228]
        lea     rsi, [rbp+0x360]
        lea     rdx, [rbp+0x480]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x1390]
        lea     rsi, [rbp+0x360]
        lea     rdx, [rbp+0x1348]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x13d8]
        lea     rsi, [rbp+0x4c8]
        lea     rdx, [rbp+0x480]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x1420]
        lea     rsi, [rbp+0x4c8]
        lea     rdx, [rbp+0x1348]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x1468]
        lea     rsi, [rbp+0x438]
        lea     rdx, [rbp+0x480]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x14b0]
        lea     rsi, [rbp+0x438]
        lea     rdx, [rbp+0x1348]
        CFI_CALL(Lp521_jscalarmul_lsub)
        mov     rax, [rbp+0x288]
        mov     [rbp+0x14f8], rax
        mov     rax, [rbp+0x290]
        mov     [rbp+0x1500], rax
        mov     rax, [rbp+0x298]
        mov     [rbp+0x1508], rax
        mov     rax, [rbp+0x2a0]
        mov     [rbp+0x1510], rax
        mov     rax, [rbp+0x2a8]
        mov     [rbp+0x1518], rax
        mov     rax, [rbp+0x2b0]
        mov     [rbp+0x1520], rax
        mov     rax, [rbp+0x2b8]
        mov     [rbp+0x1528], rax
        mov     rax, [rbp+0x2c0]
        mov     [rbp+0x1530], rax
        mov     rax, [rbp+0x2c8]
        mov     [rbp+0x1538], rax
        mov     rax, [rbp+0x14b0]
        mov     [rbp+0x1588], rax
        mov     rax, [rbp+0x14b8]
        mov     [rbp+0x1590], rax
        mov     rax, [rbp+0x14c0]
        mov     [rbp+0x1598], rax
        mov     rax, [rbp+0x14c8]
        mov     [rbp+0x15a0], rax
        mov     rax, [rbp+0x14d0]
        mov     [rbp+0x15a8], rax
        mov     rax, [rbp+0x14d8]
        mov     [rbp+0x15b0], rax
        mov     rax, [rbp+0x14e0]
        mov     [rbp+0x15b8], rax
        mov     rax, [rbp+0x14e8]
        mov     [rbp+0x15c0], rax
        mov     rax, [rbp+0x14f0]
        mov     [rbp+0x15c8], rax
        lea     rdi, [rbp+0x14b0]
        lea     rsi, [rbp+0x14f8]
        lea     rcx, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1618]
        lea     rsi, [rbp+0x1588]
        lea     rcx, [rbp+0x1468]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x16a8]
        lea     rsi, [rbp+0x14b0]
        lea     rcx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x17c8]
        lea     rsi, [rbp+0x1618]
        lea     rcx, [rbp+0x1420]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1810]
        lea     rsi, [rbp+0x16a8]
        lea     rcx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1858]
        lea     rsi, [rbp+0x17c8]
        lea     rcx, [rbp+0x13d8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x18e8]
        lea     rsi, [rbp+0x1810]
        lea     rcx, [rbp+0x5a0]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1a50]
        lea     rsi, [rbp+0x1858]
        lea     rcx, [rbp+0x1390]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1a98]
        lea     rsi, [rbp+0x18e8]
        lea     rcx, [rbp+0x1108]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1ae0]
        lea     rsi, [rbp+0x1a50]
        lea     rcx, [rbp+0x1228]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1b28]
        lea     rsi, [rbp+0x1a98]
        lea     rcx, [rbp+0x1150]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1b70]
        lea     rsi, [rbp+0x1ae0]
        lea     rcx, [rbp+0x1198]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1bb8]
        lea     rsi, [rbp+0x1b28]
        lea     rcx, [rbp+0x1198]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1198]
        lea     rsi, [rbp+0x1b70]
        lea     rcx, [rbp+0x1150]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1150]
        lea     rsi, [rbp+0x1bb8]
        lea     rcx, [rbp+0x1228]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1228]
        lea     rsi, [rbp+0x1198]
        lea     rcx, [rbp+0x1108]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1108]
        lea     rsi, [rbp+0x1150]
        lea     rcx, [rbp+0x1390]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1390]
        lea     rsi, [rbp+0x1228]
        lea     rcx, [rbp+0x5a0]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x1108]
        lea     rcx, [rbp+0x13d8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x13d8]
        lea     rsi, [rbp+0x1390]
        lea     rcx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x558]
        lea     rsi, [rbp+0x5a0]
        lea     rcx, [rbp+0x1420]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1420]
        lea     rsi, [rbp+0x13d8]
        lea     rcx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x558]
        lea     rcx, [rbp+0x1468]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1468]
        lea     rsi, [rbp+0x1420]
        lea     rcx, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x1468]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        mov     rax, [rbp+0x1468]
        mov     [rbp+0x1540], rax
        mov     rax, [rbp+0x1470]
        mov     [rbp+0x1548], rax
        mov     rax, [rbp+0x1478]
        mov     [rbp+0x1550], rax
        mov     rax, [rbp+0x1480]
        mov     [rbp+0x1558], rax
        mov     rax, [rbp+0x1488]
        mov     [rbp+0x1560], rax
        mov     rax, [rbp+0x1490]
        mov     [rbp+0x1568], rax
        mov     rax, [rbp+0x1498]
        mov     [rbp+0x1570], rax
        mov     rax, [rbp+0x14a0]
        mov     [rbp+0x1578], rax
        mov     rax, [rbp+0x14a8]
        mov     [rbp+0x1580], rax
        mov     rax, [rbp+0x3a8]
        mov     [rbp+0x1ff0], rax
        mov     rax, [rbp+0x3b0]
        mov     [rbp+0x1ff8], rax
        mov     rax, [rbp+0x3b8]
        mov     [rbp+0x2000], rax
        mov     rax, [rbp+0x3c0]
        mov     [rbp+0x2008], rax
        mov     rax, [rbp+0x3c8]
        mov     [rbp+0x2010], rax
        mov     rax, [rbp+0x3d0]
        mov     [rbp+0x2018], rax
        mov     rax, [rbp+0x3d8]
        mov     [rbp+0x2020], rax
        mov     rax, [rbp+0x3e0]
        mov     [rbp+0x2028], rax
        mov     rax, [rbp+0x3e8]
        mov     [rbp+0x2030], rax
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x970]
        lea     rsi, [rbp+0x5e8]
        lea     rcx, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x2d0]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x15d0]
        lea     rsi, [rbp+0x1420]
        lea     rcx, [rbp+0x14f8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1660]
        lea     rsi, [rbp+0x14b0]
        lea     rcx, [rbp+0x13d8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x16f0]
        lea     rsi, [rbp+0x16a8]
        lea     rcx, [rbp+0x1390]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1c00]
        lea     rsi, [rbp+0x1810]
        lea     rcx, [rbp+0x1228]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1c90]
        lea     rsi, [rbp+0x18e8]
        lea     rcx, [rbp+0x1198]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1d20]
        lea     rsi, [rbp+0x1a98]
        lea     rcx, [rbp+0x1b70]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1db0]
        lea     rsi, [rbp+0x1b28]
        lea     rcx, [rbp+0x1ae0]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x11e0]
        lea     rsi, [rbp+0x1bb8]
        lea     rcx, [rbp+0x1a50]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1270]
        lea     rsi, [rbp+0x1150]
        lea     rcx, [rbp+0x1858]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x18a0]
        lea     rsi, [rbp+0x1108]
        lea     rcx, [rbp+0x17c8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1930]
        lea     rsi, [rbp+0x5a0]
        lea     rcx, [rbp+0x1618]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1f60]
        lea     rsi, [rbp+0x558]
        lea     rcx, [rbp+0x1588]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1300]
        lea     rsi, [rbp+0x318]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1a08]
        lea     rsi, [rbp+0x3f0]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x10c0]
        lea     rsi, [rbp+0x360]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1780]
        lea     rsi, [rbp+0x4c8]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1e88]
        lea     rsi, [rbp+0x438]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0xe80]
        lea     rsi, [rbp+0x480]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0xec8]
        lea     rsi, [rbp+0x1fa8]
        lea     rcx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0xf10]
        lea     rsi, [rbp+0x1348]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0xf58]
        lea     rsi, [rbp+0x2038]
        lea     rcx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0xfa0]
        lea     rsi, [rbp+0x510]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0xfe8]
        lea     rsi, [rbp+0x1d68]
        lea     rcx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1030]
        lea     rsi, [rbp+0x240]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x1078]
        lea     rsi, [rbp+0x1df8]
        lea     rcx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x9b8]
        lea     rsi, [rbp+0x970]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_tmain)

// ****************************************************************************
// Local routine: one level of the table: from xc, vc, xo, yo, vo, l at
// rbp + 576, ... (6 x 72 bytes) the entries C + O and C - O
// (4 x 72 bytes at rbp + 1008).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_level)

        .balign 64
Lp521_jscalarmul_level:
        CFI_START
        lea     rdi, [rbp+0x510]
        lea     rsi, [rbp+0x288]
        lea     rdx, [rbp+0x360]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x558]
        lea     rsi, [rbp+0x288]
        lea     rdx, [rbp+0x360]
        CFI_CALL(Lp521_jscalarmul_ladd)
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x510]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x510]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x558]
        lea     rsi, [rbp+0x240]
        lea     rdx, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmul_ladd)
        lea     rdi, [rbp+0x3f0]
        lea     rsi, [rbp+0x5a0]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x3f0]
        lea     rsi, [rbp+0x3f0]
        lea     rdx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x480]
        lea     rsi, [rbp+0x510]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x480]
        lea     rsi, [rbp+0x480]
        lea     rdx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x558]
        lea     rsi, [rbp+0x2d0]
        lea     rdx, [rbp+0x3f0]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x5e8]
        lea     rsi, [rbp+0x2d0]
        lea     rdx, [rbp+0x480]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x5a0]
        lea     rcx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x438]
        lea     rdx, [rbp+0x318]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x510]
        lea     rcx, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x4c8]
        lea     rdx, [rbp+0x318]
        CFI_CALL(Lp521_jscalarmul_ladd)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_level)

// ****************************************************************************
// Local routine: the table of P, 3P, ..., 63P at the common scale F
// (entry j at rbp + 3712 + 144 j: x then y), F and F^2: the main part,
// then the 14 levels (inputs copied to the level slots, outputs copied
// to the entries).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_table)

        .balign 64
Lp521_jscalarmul_table:
        CFI_START
        CFI_CALL(Lp521_jscalarmul_tmain)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+4864]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+5944]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3712]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3784]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8104]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+5440]
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        lea     rdi, [rbp+5440]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+5512]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+5296]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+5368]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+4864]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+5944]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3856]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3928]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8248]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+5584]
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        lea     rdi, [rbp+5584]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+5656]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+5152]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+5224]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+4864]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+5944]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+4000]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+4072]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+7528]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+5728]
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        lea     rdi, [rbp+5728]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+5800]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+5008]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+5080]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+4864]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+5944]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+4144]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+4216]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+7672]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+5872]
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        lea     rdi, [rbp+5872]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+5944]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+4864]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+4936]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+6664]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+6592]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3712]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3784]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8104]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+7168]
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        lea     rdi, [rbp+7168]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+7240]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+7024]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+7096]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+6664]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+6592]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3856]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3928]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8248]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+7312]
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        lea     rdi, [rbp+7312]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+7384]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+6880]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+6952]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+6664]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+6592]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+4000]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+4072]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+7528]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+7456]
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        lea     rdi, [rbp+7456]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+7528]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+6736]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+6808]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+6664]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+6592]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+4144]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+4216]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+7672]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+7600]
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        lea     rdi, [rbp+7600]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+7672]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+6592]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+6664]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+4288]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+4792]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3712]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3784]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8104]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+4576]
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        lea     rdi, [rbp+4576]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+4648]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+4432]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+4504]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+4288]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+4792]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3856]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3928]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8248]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+4720]
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        lea     rdi, [rbp+4720]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+4792]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+4288]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+4360]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+6016]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+6520]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3712]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3784]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8104]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+6304]
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        lea     rdi, [rbp+6304]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+6376]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+6160]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+6232]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+6016]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+6520]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3856]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3928]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8248]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+6448]
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        lea     rdi, [rbp+6448]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+6520]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+6016]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+6088]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+7816]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+7744]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3712]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3784]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8104]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+8032]
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        lea     rdi, [rbp+8032]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+8104]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+7888]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+7960]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+7816]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+7744]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3856]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3928]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8248]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+8176]
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        lea     rdi, [rbp+8176]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+8248]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+7744]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmul_copy9)
        lea     rdi, [rbp+7816]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_table)

// ****************************************************************************
// Local routine: the table to dword planes, group by group.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_planes)

        .balign 64
Lp521_jscalarmul_planes:
        CFI_START
        lea     rsi, [rbp+3712]
        CFI_CALL(Lp521_jscalarmul_planeg)
        lea     rsi, [rbp+4864]
        CFI_CALL(Lp521_jscalarmul_planeg)
        lea     rsi, [rbp+6016]
        CFI_CALL(Lp521_jscalarmul_planeg)
        lea     rsi, [rbp+7168]
        CFI_CALL(Lp521_jscalarmul_planeg)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_planes)

// ****************************************************************************
// Local routine: the 8 entries (1152 bytes) of a group at rsi to their 36
// dword planes (plane q = dword q of the 8 entries, at rsi + 32 q), through
// the buffer at rbp + 2560.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_planeg)

        .balign 64
Lp521_jscalarmul_planeg:
        CFI_START
        vmovdqu ymm0, [rsi+0]
        vmovdqu [rbp+2560], ymm0
        vmovdqu ymm0, [rsi+32]
        vmovdqu [rbp+2592], ymm0
        vmovdqu ymm0, [rsi+64]
        vmovdqu [rbp+2624], ymm0
        vmovdqu ymm0, [rsi+96]
        vmovdqu [rbp+2656], ymm0
        vmovdqu ymm0, [rsi+128]
        vmovdqu [rbp+2688], ymm0
        vmovdqu ymm0, [rsi+160]
        vmovdqu [rbp+2720], ymm0
        vmovdqu ymm0, [rsi+192]
        vmovdqu [rbp+2752], ymm0
        vmovdqu ymm0, [rsi+224]
        vmovdqu [rbp+2784], ymm0
        vmovdqu ymm0, [rsi+256]
        vmovdqu [rbp+2816], ymm0
        vmovdqu ymm0, [rsi+288]
        vmovdqu [rbp+2848], ymm0
        vmovdqu ymm0, [rsi+320]
        vmovdqu [rbp+2880], ymm0
        vmovdqu ymm0, [rsi+352]
        vmovdqu [rbp+2912], ymm0
        vmovdqu ymm0, [rsi+384]
        vmovdqu [rbp+2944], ymm0
        vmovdqu ymm0, [rsi+416]
        vmovdqu [rbp+2976], ymm0
        vmovdqu ymm0, [rsi+448]
        vmovdqu [rbp+3008], ymm0
        vmovdqu ymm0, [rsi+480]
        vmovdqu [rbp+3040], ymm0
        vmovdqu ymm0, [rsi+512]
        vmovdqu [rbp+3072], ymm0
        vmovdqu ymm0, [rsi+544]
        vmovdqu [rbp+3104], ymm0
        vmovdqu ymm0, [rsi+576]
        vmovdqu [rbp+3136], ymm0
        vmovdqu ymm0, [rsi+608]
        vmovdqu [rbp+3168], ymm0
        vmovdqu ymm0, [rsi+640]
        vmovdqu [rbp+3200], ymm0
        vmovdqu ymm0, [rsi+672]
        vmovdqu [rbp+3232], ymm0
        vmovdqu ymm0, [rsi+704]
        vmovdqu [rbp+3264], ymm0
        vmovdqu ymm0, [rsi+736]
        vmovdqu [rbp+3296], ymm0
        vmovdqu ymm0, [rsi+768]
        vmovdqu [rbp+3328], ymm0
        vmovdqu ymm0, [rsi+800]
        vmovdqu [rbp+3360], ymm0
        vmovdqu ymm0, [rsi+832]
        vmovdqu [rbp+3392], ymm0
        vmovdqu ymm0, [rsi+864]
        vmovdqu [rbp+3424], ymm0
        vmovdqu ymm0, [rsi+896]
        vmovdqu [rbp+3456], ymm0
        vmovdqu ymm0, [rsi+928]
        vmovdqu [rbp+3488], ymm0
        vmovdqu ymm0, [rsi+960]
        vmovdqu [rbp+3520], ymm0
        vmovdqu ymm0, [rsi+992]
        vmovdqu [rbp+3552], ymm0
        vmovdqu ymm0, [rsi+1024]
        vmovdqu [rbp+3584], ymm0
        vmovdqu ymm0, [rsi+1056]
        vmovdqu [rbp+3616], ymm0
        vmovdqu ymm0, [rsi+1088]
        vmovdqu [rbp+3648], ymm0
        vmovdqu ymm0, [rsi+1120]
        vmovdqu [rbp+3680], ymm0
        vmovdqu ymm0, [rbp+2560]
        vmovdqu ymm1, [rbp+2704]
        vmovdqu ymm2, [rbp+2848]
        vmovdqu ymm3, [rbp+2992]
        vmovdqu ymm4, [rbp+3136]
        vmovdqu ymm5, [rbp+3280]
        vmovdqu ymm6, [rbp+3424]
        vmovdqu ymm7, [rbp+3568]
        vpshufd ymm8, ymm1, 0xb1
        vpshufd ymm9, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm8, 0xaa
        vpblendd ymm1, ymm9, ymm1, 0xaa
        vpshufd ymm8, ymm3, 0xb1
        vpshufd ymm9, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm8, 0xaa
        vpblendd ymm3, ymm9, ymm3, 0xaa
        vpunpcklqdq ymm8, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm9, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm8
        vmovdqa ymm1, ymm9
        vpshufd ymm8, ymm5, 0xb1
        vpshufd ymm9, ymm4, 0xb1
        vpblendd ymm4, ymm4, ymm8, 0xaa
        vpblendd ymm5, ymm9, ymm5, 0xaa
        vpshufd ymm8, ymm7, 0xb1
        vpshufd ymm9, ymm6, 0xb1
        vpblendd ymm6, ymm6, ymm8, 0xaa
        vpblendd ymm7, ymm9, ymm7, 0xaa
        vpunpcklqdq ymm8, ymm4, ymm6
        vpunpckhqdq ymm6, ymm4, ymm6
        vpunpcklqdq ymm9, ymm5, ymm7
        vpunpckhqdq ymm7, ymm5, ymm7
        vmovdqa ymm4, ymm8
        vmovdqa ymm5, ymm9
        vperm2i128 ymm8, ymm0, ymm4, 0x20
        vperm2i128 ymm4, ymm0, ymm4, 0x31
        vmovdqa ymm0, ymm8
        vperm2i128 ymm8, ymm1, ymm5, 0x20
        vperm2i128 ymm5, ymm1, ymm5, 0x31
        vmovdqa ymm1, ymm8
        vperm2i128 ymm8, ymm2, ymm6, 0x20
        vperm2i128 ymm6, ymm2, ymm6, 0x31
        vmovdqa ymm2, ymm8
        vperm2i128 ymm8, ymm3, ymm7, 0x20
        vperm2i128 ymm7, ymm3, ymm7, 0x31
        vmovdqa ymm3, ymm8
        vmovdqu [rsi+0], ymm0
        vmovdqu [rsi+32], ymm1
        vmovdqu [rsi+64], ymm2
        vmovdqu [rsi+96], ymm3
        vmovdqu [rsi+128], ymm4
        vmovdqu [rsi+160], ymm5
        vmovdqu [rsi+192], ymm6
        vmovdqu [rsi+224], ymm7
        vmovdqu ymm0, [rbp+2592]
        vmovdqu ymm1, [rbp+2736]
        vmovdqu ymm2, [rbp+2880]
        vmovdqu ymm3, [rbp+3024]
        vmovdqu ymm4, [rbp+3168]
        vmovdqu ymm5, [rbp+3312]
        vmovdqu ymm6, [rbp+3456]
        vmovdqu ymm7, [rbp+3600]
        vpshufd ymm8, ymm1, 0xb1
        vpshufd ymm9, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm8, 0xaa
        vpblendd ymm1, ymm9, ymm1, 0xaa
        vpshufd ymm8, ymm3, 0xb1
        vpshufd ymm9, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm8, 0xaa
        vpblendd ymm3, ymm9, ymm3, 0xaa
        vpunpcklqdq ymm8, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm9, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm8
        vmovdqa ymm1, ymm9
        vpshufd ymm8, ymm5, 0xb1
        vpshufd ymm9, ymm4, 0xb1
        vpblendd ymm4, ymm4, ymm8, 0xaa
        vpblendd ymm5, ymm9, ymm5, 0xaa
        vpshufd ymm8, ymm7, 0xb1
        vpshufd ymm9, ymm6, 0xb1
        vpblendd ymm6, ymm6, ymm8, 0xaa
        vpblendd ymm7, ymm9, ymm7, 0xaa
        vpunpcklqdq ymm8, ymm4, ymm6
        vpunpckhqdq ymm6, ymm4, ymm6
        vpunpcklqdq ymm9, ymm5, ymm7
        vpunpckhqdq ymm7, ymm5, ymm7
        vmovdqa ymm4, ymm8
        vmovdqa ymm5, ymm9
        vperm2i128 ymm8, ymm0, ymm4, 0x20
        vperm2i128 ymm4, ymm0, ymm4, 0x31
        vmovdqa ymm0, ymm8
        vperm2i128 ymm8, ymm1, ymm5, 0x20
        vperm2i128 ymm5, ymm1, ymm5, 0x31
        vmovdqa ymm1, ymm8
        vperm2i128 ymm8, ymm2, ymm6, 0x20
        vperm2i128 ymm6, ymm2, ymm6, 0x31
        vmovdqa ymm2, ymm8
        vperm2i128 ymm8, ymm3, ymm7, 0x20
        vperm2i128 ymm7, ymm3, ymm7, 0x31
        vmovdqa ymm3, ymm8
        vmovdqu [rsi+256], ymm0
        vmovdqu [rsi+288], ymm1
        vmovdqu [rsi+320], ymm2
        vmovdqu [rsi+352], ymm3
        vmovdqu [rsi+384], ymm4
        vmovdqu [rsi+416], ymm5
        vmovdqu [rsi+448], ymm6
        vmovdqu [rsi+480], ymm7
        vmovdqu ymm0, [rbp+2624]
        vmovdqu ymm1, [rbp+2768]
        vmovdqu ymm2, [rbp+2912]
        vmovdqu ymm3, [rbp+3056]
        vmovdqu ymm4, [rbp+3200]
        vmovdqu ymm5, [rbp+3344]
        vmovdqu ymm6, [rbp+3488]
        vmovdqu ymm7, [rbp+3632]
        vpshufd ymm8, ymm1, 0xb1
        vpshufd ymm9, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm8, 0xaa
        vpblendd ymm1, ymm9, ymm1, 0xaa
        vpshufd ymm8, ymm3, 0xb1
        vpshufd ymm9, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm8, 0xaa
        vpblendd ymm3, ymm9, ymm3, 0xaa
        vpunpcklqdq ymm8, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm9, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm8
        vmovdqa ymm1, ymm9
        vpshufd ymm8, ymm5, 0xb1
        vpshufd ymm9, ymm4, 0xb1
        vpblendd ymm4, ymm4, ymm8, 0xaa
        vpblendd ymm5, ymm9, ymm5, 0xaa
        vpshufd ymm8, ymm7, 0xb1
        vpshufd ymm9, ymm6, 0xb1
        vpblendd ymm6, ymm6, ymm8, 0xaa
        vpblendd ymm7, ymm9, ymm7, 0xaa
        vpunpcklqdq ymm8, ymm4, ymm6
        vpunpckhqdq ymm6, ymm4, ymm6
        vpunpcklqdq ymm9, ymm5, ymm7
        vpunpckhqdq ymm7, ymm5, ymm7
        vmovdqa ymm4, ymm8
        vmovdqa ymm5, ymm9
        vperm2i128 ymm8, ymm0, ymm4, 0x20
        vperm2i128 ymm4, ymm0, ymm4, 0x31
        vmovdqa ymm0, ymm8
        vperm2i128 ymm8, ymm1, ymm5, 0x20
        vperm2i128 ymm5, ymm1, ymm5, 0x31
        vmovdqa ymm1, ymm8
        vperm2i128 ymm8, ymm2, ymm6, 0x20
        vperm2i128 ymm6, ymm2, ymm6, 0x31
        vmovdqa ymm2, ymm8
        vperm2i128 ymm8, ymm3, ymm7, 0x20
        vperm2i128 ymm7, ymm3, ymm7, 0x31
        vmovdqa ymm3, ymm8
        vmovdqu [rsi+512], ymm0
        vmovdqu [rsi+544], ymm1
        vmovdqu [rsi+576], ymm2
        vmovdqu [rsi+608], ymm3
        vmovdqu [rsi+640], ymm4
        vmovdqu [rsi+672], ymm5
        vmovdqu [rsi+704], ymm6
        vmovdqu [rsi+736], ymm7
        vmovdqu ymm0, [rbp+2656]
        vmovdqu ymm1, [rbp+2800]
        vmovdqu ymm2, [rbp+2944]
        vmovdqu ymm3, [rbp+3088]
        vmovdqu ymm4, [rbp+3232]
        vmovdqu ymm5, [rbp+3376]
        vmovdqu ymm6, [rbp+3520]
        vmovdqu ymm7, [rbp+3664]
        vpshufd ymm8, ymm1, 0xb1
        vpshufd ymm9, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm8, 0xaa
        vpblendd ymm1, ymm9, ymm1, 0xaa
        vpshufd ymm8, ymm3, 0xb1
        vpshufd ymm9, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm8, 0xaa
        vpblendd ymm3, ymm9, ymm3, 0xaa
        vpunpcklqdq ymm8, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm9, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm8
        vmovdqa ymm1, ymm9
        vpshufd ymm8, ymm5, 0xb1
        vpshufd ymm9, ymm4, 0xb1
        vpblendd ymm4, ymm4, ymm8, 0xaa
        vpblendd ymm5, ymm9, ymm5, 0xaa
        vpshufd ymm8, ymm7, 0xb1
        vpshufd ymm9, ymm6, 0xb1
        vpblendd ymm6, ymm6, ymm8, 0xaa
        vpblendd ymm7, ymm9, ymm7, 0xaa
        vpunpcklqdq ymm8, ymm4, ymm6
        vpunpckhqdq ymm6, ymm4, ymm6
        vpunpcklqdq ymm9, ymm5, ymm7
        vpunpckhqdq ymm7, ymm5, ymm7
        vmovdqa ymm4, ymm8
        vmovdqa ymm5, ymm9
        vperm2i128 ymm8, ymm0, ymm4, 0x20
        vperm2i128 ymm4, ymm0, ymm4, 0x31
        vmovdqa ymm0, ymm8
        vperm2i128 ymm8, ymm1, ymm5, 0x20
        vperm2i128 ymm5, ymm1, ymm5, 0x31
        vmovdqa ymm1, ymm8
        vperm2i128 ymm8, ymm2, ymm6, 0x20
        vperm2i128 ymm6, ymm2, ymm6, 0x31
        vmovdqa ymm2, ymm8
        vperm2i128 ymm8, ymm3, ymm7, 0x20
        vperm2i128 ymm7, ymm3, ymm7, 0x31
        vmovdqa ymm3, ymm8
        vmovdqu [rsi+768], ymm0
        vmovdqu [rsi+800], ymm1
        vmovdqu [rsi+832], ymm2
        vmovdqu [rsi+864], ymm3
        vmovdqu [rsi+896], ymm4
        vmovdqu [rsi+928], ymm5
        vmovdqu [rsi+960], ymm6
        vmovdqu [rsi+992], ymm7
        vmovdqu xmm0, [rbp+2688]
        vmovdqu xmm1, [rbp+2832]
        vmovdqu xmm2, [rbp+2976]
        vmovdqu xmm3, [rbp+3120]
        vmovdqu xmm4, [rbp+3264]
        vmovdqu xmm5, [rbp+3408]
        vmovdqu xmm6, [rbp+3552]
        vmovdqu xmm7, [rbp+3696]
        vpshufd ymm8, ymm1, 0xb1
        vpshufd ymm9, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm8, 0xaa
        vpblendd ymm1, ymm9, ymm1, 0xaa
        vpshufd ymm8, ymm3, 0xb1
        vpshufd ymm9, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm8, 0xaa
        vpblendd ymm3, ymm9, ymm3, 0xaa
        vpunpcklqdq ymm8, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm9, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm8
        vmovdqa ymm1, ymm9
        vpshufd ymm8, ymm5, 0xb1
        vpshufd ymm9, ymm4, 0xb1
        vpblendd ymm4, ymm4, ymm8, 0xaa
        vpblendd ymm5, ymm9, ymm5, 0xaa
        vpshufd ymm8, ymm7, 0xb1
        vpshufd ymm9, ymm6, 0xb1
        vpblendd ymm6, ymm6, ymm8, 0xaa
        vpblendd ymm7, ymm9, ymm7, 0xaa
        vpunpcklqdq ymm8, ymm4, ymm6
        vpunpckhqdq ymm6, ymm4, ymm6
        vpunpcklqdq ymm9, ymm5, ymm7
        vpunpckhqdq ymm7, ymm5, ymm7
        vmovdqa ymm4, ymm8
        vmovdqa ymm5, ymm9
        vperm2i128 ymm8, ymm0, ymm4, 0x20
        vperm2i128 ymm4, ymm0, ymm4, 0x31
        vmovdqa ymm0, ymm8
        vperm2i128 ymm8, ymm1, ymm5, 0x20
        vperm2i128 ymm5, ymm1, ymm5, 0x31
        vmovdqa ymm1, ymm8
        vperm2i128 ymm8, ymm2, ymm6, 0x20
        vperm2i128 ymm6, ymm2, ymm6, 0x31
        vmovdqa ymm2, ymm8
        vperm2i128 ymm8, ymm3, ymm7, 0x20
        vperm2i128 ymm7, ymm3, ymm7, 0x31
        vmovdqa ymm3, ymm8
        vmovdqu [rsi+1024], ymm0
        vmovdqu [rsi+1056], ymm1
        vmovdqu [rsi+1088], ymm2
        vmovdqu [rsi+1120], ymm3
        vzeroupper
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_planeg)

// ****************************************************************************
// Local routine: the digit bytes (index and sign) from u at rbp + 720.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_digits)

        .balign 64
Lp521_jscalarmul_digits:
        CFI_START
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        mov     r8, [rbp+720]
        mov     r9, [rbp+728]
        mov     r10, [rbp+736]
        mov     r11, [rbp+744]
        mov     r12, [rbp+752]
        mov     r13, [rbp+760]
        mov     rbx, [rbp+768]
        mov     r14, [rbp+776]
        mov     r15, [rbp+784]
        shrd    r8, r9, 1
        shrd    r9, r10, 1
        shrd    r10, r11, 1
        shrd    r11, r12, 1
        shrd    r12, r13, 1
        shrd    r13, rbx, 1
        shrd    rbx, r14, 1
        shrd    r14, r15, 1
        shr     r15, 1
        xor     esi, esi
Lp521_jscalarmul_digits_loop:
        mov     eax, r8d
        and     eax, 63
        mov     ecx, eax
        shr     ecx, 5
        sub     ecx, 1
        mov     edx, ecx
        and     edx, 31
        xor     eax, edx
        and     eax, 31
        mov     [rbp+rsi+8320], al
        mov     [rbp+rsi+8416], cl
        shrd    r8, r9, 6
        shrd    r9, r10, 6
        shrd    r10, r11, 6
        shrd    r11, r12, 6
        shrd    r12, r13, 6
        shrd    r13, rbx, 6
        shrd    rbx, r14, 6
        shrd    r14, r15, 6
        shr     r15, 6
        add     rsi, 1
        cmp     rsi, 87
        jne     Lp521_jscalarmul_digits_loop
        mov     byte ptr [rbp+8407], 0
        mov     byte ptr [rbp+8503], 0
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_digits)

// ****************************************************************************
// Local routine: saturated (rsi, value < 2^521) to tight radix 2^58 (rdi).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_fromsat)

        .balign 64
Lp521_jscalarmul_fromsat:
        CFI_START
        mov     r8, [rsi]
        mov     r9, [rsi+0x8]
        mov     r10, [rsi+0x10]
        mov     r11, [rsi+0x18]
        mov     r12, [rsi+0x20]
        mov     r13, [rsi+0x28]
        mov     rax, [rsi+0x30]
        mov     rbx, [rsi+0x38]
        mov     rdx, [rsi+0x40]
        mov     rcx, r8
        bzhi    rcx, rcx, r14
        mov     [rdi], rcx
        shrd    r8, r9, 58
        bzhi    r8, r8, r14
        mov     [rdi+0x8], r8
        shrd    r9, r10, 52
        bzhi    r9, r9, r14
        mov     [rdi+0x10], r9
        shrd    r10, r11, 46
        bzhi    r10, r10, r14
        mov     [rdi+0x18], r10
        shrd    r11, r12, 40
        bzhi    r11, r11, r14
        mov     [rdi+0x20], r11
        shrd    r12, r13, 34
        bzhi    r12, r12, r14
        mov     [rdi+0x28], r12
        shrd    r13, rax, 28
        bzhi    r13, r13, r14
        mov     [rdi+0x30], r13
        shrd    rax, rbx, 22
        bzhi    rax, rax, r14
        mov     [rdi+0x38], rax
        shrd    rbx, rdx, 16
        mov     [rdi+0x40], rbx
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_fromsat)

// ****************************************************************************
// Local routine: radix 2^58 (rsi, limbs < 2^62) to saturated words (rdi),
// value < 2^521 + 2^60 and congruent mod p_521 (to be reduced).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_tosat)

        .balign 64
Lp521_jscalarmul_tosat:
        CFI_START
        mov     r8, [rsi+0]
        mov     rax, r8
        shr     rax, 58
        bzhi    r8, r8, r14
        mov     r9, [rsi+8]
        add     r9, rax
        mov     rax, r9
        shr     rax, 58
        bzhi    r9, r9, r14
        mov     r10, [rsi+16]
        add     r10, rax
        mov     rax, r10
        shr     rax, 58
        bzhi    r10, r10, r14
        mov     r11, [rsi+24]
        add     r11, rax
        mov     rax, r11
        shr     rax, 58
        bzhi    r11, r11, r14
        mov     r12, [rsi+32]
        add     r12, rax
        mov     rax, r12
        shr     rax, 58
        bzhi    r12, r12, r14
        mov     r13, [rsi+40]
        add     r13, rax
        mov     rax, r13
        shr     rax, 58
        bzhi    r13, r13, r14
        mov     rbx, [rsi+48]
        add     rbx, rax
        mov     rax, rbx
        shr     rax, 58
        bzhi    rbx, rbx, r14
        mov     rcx, [rsi+56]
        add     rcx, rax
        mov     rax, rcx
        shr     rax, 58
        bzhi    rcx, rcx, r14
        mov     rdx, [rsi+64]
        add     rdx, rax
        mov     rax, rdx
        shr     rax, 57
        shl     rdx, 7
        shr     rdx, 7
        add     r8, rax
        mov     rax, r9
        shl     rax, 58
        shr     r9, 6
        mov     rsi, r10
        shl     rsi, 52
        add     r9, rsi
        shr     r10, 12
        mov     rsi, r11
        shl     rsi, 46
        add     r10, rsi
        shr     r11, 18
        mov     rsi, r12
        shl     rsi, 40
        add     r11, rsi
        shr     r12, 24
        mov     rsi, r13
        shl     rsi, 34
        add     r12, rsi
        shr     r13, 30
        mov     rsi, rbx
        shl     rsi, 28
        add     r13, rsi
        shr     rbx, 36
        mov     rsi, rcx
        shl     rsi, 22
        add     rbx, rsi
        shr     rcx, 42
        mov     rsi, rdx
        shl     rsi, 16
        add     rcx, rsi
        shr     rdx, 48
        add     rax, r8
        adc     r9, 0
        adc     r10, 0
        adc     r11, 0
        adc     r12, 0
        adc     r13, 0
        adc     rbx, 0
        adc     rcx, 0
        adc     rdx, 0
        mov     [rdi], rax
        mov     [rdi+8], r9
        mov     [rdi+16], r10
        mov     [rdi+24], r11
        mov     [rdi+32], r12
        mov     [rdi+40], r13
        mov     [rdi+48], rbx
        mov     [rdi+56], rcx
        mov     [rdi+64], rdx
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_tosat)

// ****************************************************************************
// Local routine: the constants of the hybrid kernels at hb + CONST, then the
// start state (V5J slots) to H-form at hb + 0, one carry pass.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_hstart)

        .balign 64
Lp521_jscalarmul_hstart:
        CFI_START
        lea     rdi, [rbp+8639]
        and     rdi, -64
        mov     rax, 0x3ffffffffffffff
        mov     qword ptr [rdi+5888], rax
        mov     rax, 0x3ffffffffffffff
        mov     qword ptr [rdi+5896], rax
        mov     rax, 0x3ffffffffffffff
        mov     qword ptr [rdi+5904], rax
        mov     qword ptr [rdi+5912], 0
        mov     qword ptr [rdi+5920], 1
        mov     qword ptr [rdi+5928], 0
        mov     qword ptr [rdi+5936], 0
        mov     qword ptr [rdi+5944], 0
        mov     rax, 0x7fffffffffffffc
        mov     qword ptr [rdi+5952], rax
        mov     rax, 0x7fffffffffffffe
        mov     qword ptr [rdi+5960], rax
        mov     rax, 0x7fffffffffffffe
        mov     qword ptr [rdi+5968], rax
        mov     qword ptr [rdi+5976], 0
        mov     rax, 0x7fffffffffffffe
        mov     qword ptr [rdi+5984], rax
        mov     rax, 0x7fffffffffffffe
        mov     qword ptr [rdi+5992], rax
        mov     rax, 0x7fffffffffffffe
        mov     qword ptr [rdi+6000], rax
        mov     qword ptr [rdi+6008], 0
        mov     rax, 0x7fffffffffffffe
        mov     qword ptr [rdi+6016], rax
        mov     rax, 0x7fffffffffffffe
        mov     qword ptr [rdi+6024], rax
        mov     rax, 0x7fffffffffffffe
        mov     qword ptr [rdi+6032], rax
        mov     qword ptr [rdi+6040], 0
        mov     rax, 0x13fffffffffffff6
        mov     qword ptr [rdi+6048], rax
        mov     rax, 0x13fffffffffffffb
        mov     qword ptr [rdi+6056], rax
        mov     rax, 0x13fffffffffffffb
        mov     qword ptr [rdi+6064], rax
        mov     qword ptr [rdi+6072], 0
        mov     rax, 0x13fffffffffffffb
        mov     qword ptr [rdi+6080], rax
        mov     rax, 0x13fffffffffffffb
        mov     qword ptr [rdi+6088], rax
        mov     rax, 0x13fffffffffffffb
        mov     qword ptr [rdi+6096], rax
        mov     qword ptr [rdi+6104], 0
        mov     rax, 0x13fffffffffffffb
        mov     qword ptr [rdi+6112], rax
        mov     rax, 0x13fffffffffffffb
        mov     qword ptr [rdi+6120], rax
        mov     rax, 0x13fffffffffffffb
        mov     qword ptr [rdi+6128], rax
        mov     qword ptr [rdi+6136], 0
        mov     rax, 0x3fffffffffffffe
        mov     qword ptr [rdi+6144], rax
        mov     rax, 0x3ffffffffffffff
        mov     qword ptr [rdi+6152], rax
        mov     rax, 0x3ffffffffffffff
        mov     qword ptr [rdi+6160], rax
        mov     qword ptr [rdi+6168], 0
        mov     rax, 0x3ffffffffffffff
        mov     qword ptr [rdi+6176], rax
        mov     rax, 0x3ffffffffffffff
        mov     qword ptr [rdi+6184], rax
        mov     rax, 0x3ffffffffffffff
        mov     qword ptr [rdi+6192], rax
        mov     qword ptr [rdi+6200], 0
        mov     rax, 0x3ffffffffffffff
        mov     qword ptr [rdi+6208], rax
        mov     rax, 0x3ffffffffffffff
        mov     qword ptr [rdi+6216], rax
        mov     rax, 0x3ffffffffffffff
        mov     qword ptr [rdi+6224], rax
        mov     qword ptr [rdi+6232], 0
        mov     rax, 0x23ffffffffffffee
        mov     qword ptr [rdi+6240], rax
        mov     rax, 0x23fffffffffffff7
        mov     qword ptr [rdi+6248], rax
        mov     rax, 0x23fffffffffffff7
        mov     qword ptr [rdi+6256], rax
        mov     qword ptr [rdi+6264], 0
        mov     rax, 0x23fffffffffffff7
        mov     qword ptr [rdi+6272], rax
        mov     rax, 0x23fffffffffffff7
        mov     qword ptr [rdi+6280], rax
        mov     rax, 0x23fffffffffffff7
        mov     qword ptr [rdi+6288], rax
        mov     qword ptr [rdi+6296], 0
        mov     rax, 0x23fffffffffffff7
        mov     qword ptr [rdi+6304], rax
        mov     rax, 0x23fffffffffffff7
        mov     qword ptr [rdi+6312], rax
        mov     rax, 0x23fffffffffffff7
        mov     qword ptr [rdi+6320], rax
        mov     qword ptr [rdi+6328], 0
        mov     rax, 0x1bfffffffffffff2
        mov     qword ptr [rdi+6336], rax
        mov     rax, 0x1bfffffffffffff9
        mov     qword ptr [rdi+6344], rax
        mov     rax, 0x1bfffffffffffff9
        mov     qword ptr [rdi+6352], rax
        mov     qword ptr [rdi+6360], 0
        mov     rax, 0x1bfffffffffffff9
        mov     qword ptr [rdi+6368], rax
        mov     rax, 0x1bfffffffffffff9
        mov     qword ptr [rdi+6376], rax
        mov     rax, 0x1bfffffffffffff9
        mov     qword ptr [rdi+6384], rax
        mov     qword ptr [rdi+6392], 0
        mov     rax, 0x1bfffffffffffff9
        mov     qword ptr [rdi+6400], rax
        mov     rax, 0x1bfffffffffffff9
        mov     qword ptr [rdi+6408], rax
        mov     rax, 0x1bfffffffffffff9
        mov     qword ptr [rdi+6416], rax
        mov     qword ptr [rdi+6424], 0
        mov     rax, 0x43ffffffffffffde
        mov     qword ptr [rdi+6432], rax
        mov     rax, 0x43ffffffffffffef
        mov     qword ptr [rdi+6440], rax
        mov     rax, 0x43ffffffffffffef
        mov     qword ptr [rdi+6448], rax
        mov     qword ptr [rdi+6456], 0
        mov     rax, 0x43ffffffffffffef
        mov     qword ptr [rdi+6464], rax
        mov     rax, 0x43ffffffffffffef
        mov     qword ptr [rdi+6472], rax
        mov     rax, 0x43ffffffffffffef
        mov     qword ptr [rdi+6480], rax
        mov     qword ptr [rdi+6488], 0
        mov     rax, 0x43ffffffffffffef
        mov     qword ptr [rdi+6496], rax
        mov     rax, 0x43ffffffffffffef
        mov     qword ptr [rdi+6504], rax
        mov     rax, 0x43ffffffffffffef
        mov     qword ptr [rdi+6512], rax
        mov     qword ptr [rdi+6520], 0
        mov     rax, 0x77ffffffffffffc4
        mov     qword ptr [rdi+6528], rax
        mov     rax, 0x77ffffffffffffe2
        mov     qword ptr [rdi+6536], rax
        mov     rax, 0x77ffffffffffffe2
        mov     qword ptr [rdi+6544], rax
        mov     qword ptr [rdi+6552], 0
        mov     rax, 0x77ffffffffffffe2
        mov     qword ptr [rdi+6560], rax
        mov     rax, 0x77ffffffffffffe2
        mov     qword ptr [rdi+6568], rax
        mov     rax, 0x77ffffffffffffe2
        mov     qword ptr [rdi+6576], rax
        mov     qword ptr [rdi+6584], 0
        mov     rax, 0x77ffffffffffffe2
        mov     qword ptr [rdi+6592], rax
        mov     rax, 0x77ffffffffffffe2
        mov     qword ptr [rdi+6600], rax
        mov     rax, 0x77ffffffffffffe2
        mov     qword ptr [rdi+6608], rax
        mov     qword ptr [rdi+6616], 0
        mov     rax, 0x83ffffffffffffbe
        mov     qword ptr [rdi+6624], rax
        mov     rax, 0x83ffffffffffffdf
        mov     qword ptr [rdi+6632], rax
        mov     rax, 0x83ffffffffffffdf
        mov     qword ptr [rdi+6640], rax
        mov     qword ptr [rdi+6648], 0
        mov     rax, 0x83ffffffffffffdf
        mov     qword ptr [rdi+6656], rax
        mov     rax, 0x83ffffffffffffdf
        mov     qword ptr [rdi+6664], rax
        mov     rax, 0x83ffffffffffffdf
        mov     qword ptr [rdi+6672], rax
        mov     qword ptr [rdi+6680], 0
        mov     rax, 0x83ffffffffffffdf
        mov     qword ptr [rdi+6688], rax
        mov     rax, 0x83ffffffffffffdf
        mov     qword ptr [rdi+6696], rax
        mov     rax, 0x83ffffffffffffdf
        mov     qword ptr [rdi+6704], rax
        mov     qword ptr [rdi+6712], 0
        mov     qword ptr [rdi+6720], 1
        mov     qword ptr [rdi+6728], 1
        mov     qword ptr [rdi+6736], 1
        mov     qword ptr [rdi+6744], 0
        mov     qword ptr [rdi+6752], 57
        mov     qword ptr [rdi+6760], 57
        mov     qword ptr [rdi+6768], 56
        mov     qword ptr [rdi+6776], 0
        mov     rax, qword ptr [rbp+0]
        mov     qword ptr [rdi], rax
        mov     rax, qword ptr [rbp+8]
        mov     qword ptr [rdi+32], rax
        mov     rax, qword ptr [rbp+16]
        mov     qword ptr [rdi+64], rax
        mov     rax, qword ptr [rbp+24]
        mov     qword ptr [rdi+8], rax
        mov     rax, qword ptr [rbp+32]
        mov     qword ptr [rdi+40], rax
        mov     rax, qword ptr [rbp+40]
        mov     qword ptr [rdi+72], rax
        mov     rax, qword ptr [rbp+48]
        mov     qword ptr [rdi+16], rax
        mov     rax, qword ptr [rbp+56]
        mov     qword ptr [rdi+48], rax
        mov     rax, qword ptr [rbp+64]
        mov     qword ptr [rdi+80], rax
        vmovdqu ymm0, [rdi]
        vmovdqu ymm1, [rdi+32]
        vmovdqu ymm2, [rdi+64]
        vpsrlq  ymm3, ymm0, 58
        vpand   ymm0, ymm0, [rdi+5888]
        vpsrlq  ymm4, ymm1, 58
        vpand   ymm1, ymm1, [rdi+5888]
        vpsrlq  ymm5, ymm2, 58
        vpand   ymm2, ymm2, [rdi+5888]
        vpaddq  ymm1, ymm1, ymm3
        vpaddq  ymm2, ymm2, ymm4
        vpermq  ymm5, ymm5, 0xd2
        vpsllvq ymm5, ymm5, [rdi+5920]
        vpaddq  ymm0, ymm0, ymm5
        vmovdqu [rdi], ymm0
        vmovdqu [rdi+32], ymm1
        vmovdqu [rdi+64], ymm2
        mov     rax, qword ptr [rbp+72]
        mov     qword ptr [rdi+96], rax
        mov     rax, qword ptr [rbp+80]
        mov     qword ptr [rdi+128], rax
        mov     rax, qword ptr [rbp+88]
        mov     qword ptr [rdi+160], rax
        mov     rax, qword ptr [rbp+96]
        mov     qword ptr [rdi+104], rax
        mov     rax, qword ptr [rbp+104]
        mov     qword ptr [rdi+136], rax
        mov     rax, qword ptr [rbp+112]
        mov     qword ptr [rdi+168], rax
        mov     rax, qword ptr [rbp+120]
        mov     qword ptr [rdi+112], rax
        mov     rax, qword ptr [rbp+128]
        mov     qword ptr [rdi+144], rax
        mov     rax, qword ptr [rbp+136]
        mov     qword ptr [rdi+176], rax
        vmovdqu ymm0, [rdi+96]
        vmovdqu ymm1, [rdi+128]
        vmovdqu ymm2, [rdi+160]
        vpsrlq  ymm3, ymm0, 58
        vpand   ymm0, ymm0, [rdi+5888]
        vpsrlq  ymm4, ymm1, 58
        vpand   ymm1, ymm1, [rdi+5888]
        vpsrlq  ymm5, ymm2, 58
        vpand   ymm2, ymm2, [rdi+5888]
        vpaddq  ymm1, ymm1, ymm3
        vpaddq  ymm2, ymm2, ymm4
        vpermq  ymm5, ymm5, 0xd2
        vpsllvq ymm5, ymm5, [rdi+5920]
        vpaddq  ymm0, ymm0, ymm5
        vmovdqu [rdi+96], ymm0
        vmovdqu [rdi+128], ymm1
        vmovdqu [rdi+160], ymm2
        mov     rax, qword ptr [rbp+144]
        mov     qword ptr [rdi+192], rax
        mov     rax, qword ptr [rbp+152]
        mov     qword ptr [rdi+224], rax
        mov     rax, qword ptr [rbp+160]
        mov     qword ptr [rdi+256], rax
        mov     rax, qword ptr [rbp+168]
        mov     qword ptr [rdi+200], rax
        mov     rax, qword ptr [rbp+176]
        mov     qword ptr [rdi+232], rax
        mov     rax, qword ptr [rbp+184]
        mov     qword ptr [rdi+264], rax
        mov     rax, qword ptr [rbp+192]
        mov     qword ptr [rdi+208], rax
        mov     rax, qword ptr [rbp+200]
        mov     qword ptr [rdi+240], rax
        mov     rax, qword ptr [rbp+208]
        mov     qword ptr [rdi+272], rax
        vmovdqu ymm0, [rdi+192]
        vmovdqu ymm1, [rdi+224]
        vmovdqu ymm2, [rdi+256]
        vpsrlq  ymm3, ymm0, 58
        vpand   ymm0, ymm0, [rdi+5888]
        vpsrlq  ymm4, ymm1, 58
        vpand   ymm1, ymm1, [rdi+5888]
        vpsrlq  ymm5, ymm2, 58
        vpand   ymm2, ymm2, [rdi+5888]
        vpaddq  ymm1, ymm1, ymm3
        vpaddq  ymm2, ymm2, ymm4
        vpermq  ymm5, ymm5, 0xd2
        vpsllvq ymm5, ymm5, [rdi+5920]
        vpaddq  ymm0, ymm0, ymm5
        vmovdqu [rdi+192], ymm0
        vmovdqu [rdi+224], ymm1
        vmovdqu [rdi+256], ymm2
        mov     rax, qword ptr [rbp+216]
        mov     qword ptr [rdi+288], rax
        mov     rax, qword ptr [rbp+224]
        mov     qword ptr [rdi+320], rax
        mov     rax, qword ptr [rbp+232]
        mov     qword ptr [rdi+352], rax
        mov     rax, qword ptr [rbp+240]
        mov     qword ptr [rdi+296], rax
        mov     rax, qword ptr [rbp+248]
        mov     qword ptr [rdi+328], rax
        mov     rax, qword ptr [rbp+256]
        mov     qword ptr [rdi+360], rax
        mov     rax, qword ptr [rbp+264]
        mov     qword ptr [rdi+304], rax
        mov     rax, qword ptr [rbp+272]
        mov     qword ptr [rdi+336], rax
        mov     rax, qword ptr [rbp+280]
        mov     qword ptr [rdi+368], rax
        vmovdqu ymm0, [rdi+288]
        vmovdqu ymm1, [rdi+320]
        vmovdqu ymm2, [rdi+352]
        vpsrlq  ymm3, ymm0, 58
        vpand   ymm0, ymm0, [rdi+5888]
        vpsrlq  ymm4, ymm1, 58
        vpand   ymm1, ymm1, [rdi+5888]
        vpsrlq  ymm5, ymm2, 58
        vpand   ymm2, ymm2, [rdi+5888]
        vpaddq  ymm1, ymm1, ymm3
        vpaddq  ymm2, ymm2, ymm4
        vpermq  ymm5, ymm5, 0xd2
        vpsllvq ymm5, ymm5, [rdi+5920]
        vpaddq  ymm0, ymm0, ymm5
        vmovdqu [rdi+288], ymm0
        vmovdqu [rdi+320], ymm1
        vmovdqu [rdi+352], ymm2
        mov     rax, qword ptr [rbp+288]
        mov     qword ptr [rdi+384], rax
        mov     rax, qword ptr [rbp+296]
        mov     qword ptr [rdi+416], rax
        mov     rax, qword ptr [rbp+304]
        mov     qword ptr [rdi+448], rax
        mov     rax, qword ptr [rbp+312]
        mov     qword ptr [rdi+392], rax
        mov     rax, qword ptr [rbp+320]
        mov     qword ptr [rdi+424], rax
        mov     rax, qword ptr [rbp+328]
        mov     qword ptr [rdi+456], rax
        mov     rax, qword ptr [rbp+336]
        mov     qword ptr [rdi+400], rax
        mov     rax, qword ptr [rbp+344]
        mov     qword ptr [rdi+432], rax
        mov     rax, qword ptr [rbp+352]
        mov     qword ptr [rdi+464], rax
        vmovdqu ymm0, [rdi+384]
        vmovdqu ymm1, [rdi+416]
        vmovdqu ymm2, [rdi+448]
        vpsrlq  ymm3, ymm0, 58
        vpand   ymm0, ymm0, [rdi+5888]
        vpsrlq  ymm4, ymm1, 58
        vpand   ymm1, ymm1, [rdi+5888]
        vpsrlq  ymm5, ymm2, 58
        vpand   ymm2, ymm2, [rdi+5888]
        vpaddq  ymm1, ymm1, ymm3
        vpaddq  ymm2, ymm2, ymm4
        vpermq  ymm5, ymm5, 0xd2
        vpsllvq ymm5, ymm5, [rdi+5920]
        vpaddq  ymm0, ymm0, ymm5
        vmovdqu [rdi+384], ymm0
        vmovdqu [rdi+416], ymm1
        vmovdqu [rdi+448], ymm2
        mov     rax, qword ptr [rbp+360]
        mov     qword ptr [rdi+480], rax
        mov     rax, qword ptr [rbp+368]
        mov     qword ptr [rdi+512], rax
        mov     rax, qword ptr [rbp+376]
        mov     qword ptr [rdi+544], rax
        mov     rax, qword ptr [rbp+384]
        mov     qword ptr [rdi+488], rax
        mov     rax, qword ptr [rbp+392]
        mov     qword ptr [rdi+520], rax
        mov     rax, qword ptr [rbp+400]
        mov     qword ptr [rdi+552], rax
        mov     rax, qword ptr [rbp+408]
        mov     qword ptr [rdi+496], rax
        mov     rax, qword ptr [rbp+416]
        mov     qword ptr [rdi+528], rax
        mov     rax, qword ptr [rbp+424]
        mov     qword ptr [rdi+560], rax
        vmovdqu ymm0, [rdi+480]
        vmovdqu ymm1, [rdi+512]
        vmovdqu ymm2, [rdi+544]
        vpsrlq  ymm3, ymm0, 58
        vpand   ymm0, ymm0, [rdi+5888]
        vpsrlq  ymm4, ymm1, 58
        vpand   ymm1, ymm1, [rdi+5888]
        vpsrlq  ymm5, ymm2, 58
        vpand   ymm2, ymm2, [rdi+5888]
        vpaddq  ymm1, ymm1, ymm3
        vpaddq  ymm2, ymm2, ymm4
        vpermq  ymm5, ymm5, 0xd2
        vpsllvq ymm5, ymm5, [rdi+5920]
        vpaddq  ymm0, ymm0, ymm5
        vmovdqu [rdi+480], ymm0
        vmovdqu [rdi+512], ymm1
        vmovdqu [rdi+544], ymm2
        mov     r14, 58
        lea     r15, [rbp+2032]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_hstart)

// ****************************************************************************
// Local routine: Y, Z and X3 in H-form back to V5J slots (plain copies).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_hstout)

        .balign 64
Lp521_jscalarmul_hstout:
        CFI_START
        lea     rdi, [rbp+8639]
        and     rdi, -64
        mov     rax, qword ptr [rdi+384]
        mov     qword ptr [rbp+288], rax
        mov     rax, qword ptr [rdi+416]
        mov     qword ptr [rbp+296], rax
        mov     rax, qword ptr [rdi+448]
        mov     qword ptr [rbp+304], rax
        mov     rax, qword ptr [rdi+392]
        mov     qword ptr [rbp+312], rax
        mov     rax, qword ptr [rdi+424]
        mov     qword ptr [rbp+320], rax
        mov     rax, qword ptr [rdi+456]
        mov     qword ptr [rbp+328], rax
        mov     rax, qword ptr [rdi+400]
        mov     qword ptr [rbp+336], rax
        mov     rax, qword ptr [rdi+432]
        mov     qword ptr [rbp+344], rax
        mov     rax, qword ptr [rdi+464]
        mov     qword ptr [rbp+352], rax
        mov     rax, qword ptr [rdi+480]
        mov     qword ptr [rbp+360], rax
        mov     rax, qword ptr [rdi+512]
        mov     qword ptr [rbp+368], rax
        mov     rax, qword ptr [rdi+544]
        mov     qword ptr [rbp+376], rax
        mov     rax, qword ptr [rdi+488]
        mov     qword ptr [rbp+384], rax
        mov     rax, qword ptr [rdi+520]
        mov     qword ptr [rbp+392], rax
        mov     rax, qword ptr [rdi+552]
        mov     qword ptr [rbp+400], rax
        mov     rax, qword ptr [rdi+496]
        mov     qword ptr [rbp+408], rax
        mov     rax, qword ptr [rdi+528]
        mov     qword ptr [rbp+416], rax
        mov     rax, qword ptr [rdi+560]
        mov     qword ptr [rbp+424], rax
        mov     rax, qword ptr [rdi+768]
        mov     qword ptr [rbp+1512], rax
        mov     rax, qword ptr [rdi+800]
        mov     qword ptr [rbp+1520], rax
        mov     rax, qword ptr [rdi+832]
        mov     qword ptr [rbp+1528], rax
        mov     rax, qword ptr [rdi+776]
        mov     qword ptr [rbp+1536], rax
        mov     rax, qword ptr [rdi+808]
        mov     qword ptr [rbp+1544], rax
        mov     rax, qword ptr [rdi+840]
        mov     qword ptr [rbp+1552], rax
        mov     rax, qword ptr [rdi+784]
        mov     qword ptr [rbp+1560], rax
        mov     rax, qword ptr [rdi+816]
        mov     qword ptr [rbp+1568], rax
        mov     rax, qword ptr [rdi+848]
        mov     qword ptr [rbp+1576], rax
        vzeroupper
        mov     r14, 58
        lea     r15, [rbp+2032]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_hstout)

// ****************************************************************************
// Local copy of bignum_mod_n521_9_alt
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_mod_n521_9)

        .balign 64
Lp521_jscalarmul_mod_n521_9:
        CFI_START
        mov     rcx, [rsi+64]
        mov     rax, ~0x1FF
        or      rax, rcx
        mov     [rdi+64], rax
        shr     rcx, 9
        add     rcx, 1
        mov     rax, 0x449048e16ec79bf7
        mul     rcx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, 0xc44a36477663b851
        mul     rcx
        xor     r10, r10
        add     r9, rax
        adc     r10, rdx
        mov     rax, 0x8033feb708f65a2f
        mul     rcx
        xor     r11, r11
        add     r10, rax
        adc     r11, rdx
        mov     rax, 0xae79787c40d06994
        mul     rcx
        imul    rcx, 5
        add     r11, rax
        adc     rcx, rdx
        sbb     rdx, rdx
        neg     rdx
        xor     eax, eax
        add     r8, [rsi]
        mov     [rdi], r8
        adc     r9, [rsi+8]
        mov     [rdi+8], r9
        adc     r10, [rsi+16]
        mov     [rdi+16], r10
        adc     r11, [rsi+24]
        mov     [rdi+24], r11
        adc     rcx, [rsi+32]
        mov     [rdi+32], rcx
        adc     rdx, [rsi+40]
        mov     [rdi+40], rdx
        mov     rdx, [rsi+48]
        adc     rdx, rax
        mov     [rdi+48], rdx
        mov     rdx, [rsi+56]
        adc     rdx, rax
        mov     [rdi+56], rdx
        mov     rcx, [rdi+64]
        adc     rcx, rax
        cmc
        sbb     rdx, rdx
        mov     r8, 0x449048e16ec79bf7
        and     r8, rdx
        mov     r9, 0xc44a36477663b851
        and     r9, rdx
        mov     r10, 0x8033feb708f65a2f
        and     r10, rdx
        mov     r11, 0xae79787c40d06994
        and     r11, rdx
        and     rdx, 5
        sub     [rdi], r8
        sbb     [rdi+8], r9
        sbb     [rdi+16], r10
        sbb     [rdi+24], r11
        sbb     [rdi+32], rdx
        sbb     [rdi+40], rax
        sbb     [rdi+48], rax
        sbb     [rdi+56], rax
        sbb     ecx, eax
        and     ecx, 0x1FF
        mov     [rdi+64], rcx
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_mod_n521_9)

// ****************************************************************************
// Local copy of bignum_mod_p521_9
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_mod_p521_9)

        .balign 64
Lp521_jscalarmul_mod_p521_9:
        CFI_START
        CFI_PUSH(rbx)
        mov     rax, [rsi+64]
        mov     edx, 0x1FF
        and     rdx, rax
        shr     rax, 9
        stc
        adc     rax, [rsi]
        mov     rcx, [rsi+8]
        adc     rcx, 0
        mov     r8, [rsi+16]
        adc     r8, 0
        mov     r9, [rsi+24]
        adc     r9, 0
        mov     r10, [rsi+32]
        adc     r10, 0
        mov     r11, [rsi+40]
        adc     r11, 0
        mov     rbx, [rsi+48]
        adc     rbx, 0
        mov     rsi, [rsi+56]
        adc     rsi, 0
        adc     rdx, 0
        cmp     rdx, 512
        sbb     rax, 0
        mov     [rdi], rax
        sbb     rcx, 0
        mov     [rdi+8], rcx
        sbb     r8, 0
        mov     [rdi+16], r8
        sbb     r9, 0
        mov     [rdi+24], r9
        sbb     r10, 0
        mov     [rdi+32], r10
        sbb     r11, 0
        mov     [rdi+40], r11
        sbb     rbx, 0
        mov     [rdi+48], rbx
        sbb     rsi, 0
        mov     [rdi+56], rsi
        sbb     rdx, 0
        and     rdx, 0x1FF
        mov     [rdi+64], rdx
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_mod_p521_9)

// ****************************************************************************
// Local copy of bignum_optneg_p521
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_optneg)

        .balign 64
Lp521_jscalarmul_optneg:
        CFI_START
        mov     rcx, [rdx]
        mov     rax, rcx
        mov     r8, [rdx+8]
        or      rax, r8
        mov     r9, [rdx+16]
        or      rax, r9
        mov     r10, [rdx+24]
        or      rax, r10
        mov     r11, [rdx+32]
        or      rax, r11
        or      rax, [rdx+40]
        or      rax, [rdx+48]
        or      rax, [rdx+56]
        or      rax, [rdx+64]
        neg     rax
        sbb     rax, rax
        test    rsi, rsi
        cmovz   rax, rsi
        xor     rcx, rax
        mov     [rdi], rcx
        xor     r8, rax
        mov     [rdi+8], r8
        xor     r9, rax
        mov     [rdi+16], r9
        xor     r10, rax
        mov     [rdi+24], r10
        xor     r11, rax
        mov     [rdi+32], r11
        mov     rcx, [rdx+40]
        xor     rcx, rax
        mov     [rdi+40], rcx
        mov     r8, [rdx+48]
        xor     r8, rax
        mov     [rdi+48], r8
        mov     r9, [rdx+56]
        xor     r9, rax
        mov     [rdi+56], r9
        mov     r10, [rdx+64]
        and     rax, 0x1FF
        xor     r10, rax
        mov     [rdi+64], r10
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_optneg)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
