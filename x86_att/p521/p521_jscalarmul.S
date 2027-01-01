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

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p521_jscalarmul)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p521_jscalarmul)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p521_jscalarmul)
        .text
        .balign 64

// The stack frame (offsets from %rbp = %rsp after the allocation)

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
// hb    = (%rbp + 8576 + 63) AND -64, the 64-byte aligned H-area (6784 bytes)
// frame 15424 bytes

S2N_BN_SYMBOL(p521_jscalarmul):
        CFI_START
        _CET_ENDBR

// The Windows version literally calls the standard ABI version, saving the
// callee-saved registers %xmm6-xmm15. This simplifies the proofs since
// subroutine offsets are fixed.

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        CFI_DEC_RSP(168)
        CFI_STACKSAVEU(%xmm6,0)
        CFI_STACKSAVEU(%xmm7,16)
        CFI_STACKSAVEU(%xmm8,32)
        CFI_STACKSAVEU(%xmm9,48)
        CFI_STACKSAVEU(%xmm10,64)
        CFI_STACKSAVEU(%xmm11,80)
        CFI_STACKSAVEU(%xmm12,96)
        CFI_STACKSAVEU(%xmm13,112)
        CFI_STACKSAVEU(%xmm14,128)
        CFI_STACKSAVEU(%xmm15,144)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        movq    %r8, %rdx
        CFI_CALL(Lp521_jscalarmul_standard)
        CFI_STACKLOADU(%xmm6,0)
        CFI_STACKLOADU(%xmm7,16)
        CFI_STACKLOADU(%xmm8,32)
        CFI_STACKLOADU(%xmm9,48)
        CFI_STACKLOADU(%xmm10,64)
        CFI_STACKLOADU(%xmm11,80)
        CFI_STACKLOADU(%xmm12,96)
        CFI_STACKLOADU(%xmm13,112)
        CFI_STACKLOADU(%xmm14,128)
        CFI_STACKLOADU(%xmm15,144)
        CFI_INC_RSP(168)
        CFI_POP(%rsi)
        CFI_POP(%rdi)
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

        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(15424)
        movq    %rsp, %rbp
        movq    $58, %r14
        leaq    2032(%rbp), %r15

// The constants of the field routines (addressed as [%r15 - 128 + 8 i])

        movq    $0x13fffffffffffffb, %rax
        movq    %rax, 1904(%rbp)
        movq    $0x11fffffffffffffb, %rax
        movq    %rax, 1912(%rbp)
        movq    $0x2400000000000004, %rax
        movq    %rax, 1920(%rbp)
        movq    $0x27fffffffffffff7, %rax
        movq    %rax, 1928(%rbp)
        movq    $0x25fffffffffffff6, %rax
        movq    %rax, 1936(%rbp)
        movq    $0x3fffffffffffffb, %rax
        movq    %rax, 1944(%rbp)
        movq    $0x3ffffffffffffff, %rax
        movq    %rax, 1952(%rbp)
        movq    $0x1ffffffffffffff, %rax
        movq    %rax, 1960(%rbp)
        movq    $0x1000000000000009, %rax
        movq    %rax, 1968(%rbp)
        movq    $0x13fffffffffffffc, %rax
        movq    %rax, 1976(%rbp)
        movq    $0x17fffffffffffff6, %rax
        movq    %rax, 1984(%rbp)
        movq    $0x17fffffffffffffa, %rax
        movq    %rax, 1992(%rbp)
        movq    $0x13fffffffffffffa, %rax
        movq    %rax, 2000(%rbp)
        movq    $0x27ffffffffffffff, %rax
        movq    %rax, 2008(%rbp)
        movq    $0x2bfffffffffffff6, %rax
        movq    %rax, 2016(%rbp)
        movq    $0x27fffffffffffff5, %rax
        movq    %rax, 2024(%rbp)
        movq    $0x23fffffffffffff7, %rax
        movq    %rax, 2032(%rbp)
        movq    $0x11fffffffffffff7, %rax
        movq    %rax, 2040(%rbp)
        movq    $0x7fffffffffffffe, %rax
        movq    %rax, 2048(%rbp)
        movq    $0x5fffffffffffffe, %rax
        movq    %rax, 2056(%rbp)
        movq    $0x1000000000000001, %rax
        movq    %rax, 2064(%rbp)
        movq    $0xffffffffffffffc, %rax
        movq    %rax, 2072(%rbp)
        movq    $0xdfffffffffffffc, %rax
        movq    %rax, 2080(%rbp)
        movq    $0x3fffffffffffffe, %rax
        movq    %rax, 2088(%rbp)
        movq    $0x800000000000003, %rax
        movq    %rax, 2096(%rbp)
        movq    $0xbfffffffffffffc, %rax
        movq    %rax, 2104(%rbp)
        movq    $0xbfffffffffffffd, %rax
        movq    %rax, 2112(%rbp)
        movq    $0x7fffffffffffffd, %rax
        movq    %rax, 2120(%rbp)
        movq    $0x13ffffffffffffff, %rax
        movq    %rax, 2128(%rbp)
        movq    $0xffffffffffffffb, %rax
        movq    %rax, 2136(%rbp)
        movq    $0x2ffffffffffffffe, %rax
        movq    %rax, 2144(%rbp)
        movq    $0x2ffffffffffffff4, %rax
        movq    %rax, 2152(%rbp)
        movq    $0x23fffffffffffff4, %rax
        movq    %rax, 2160(%rbp)
        movq    $0x1bfffffffffffff7, %rax
        movq    %rax, 2168(%rbp)
        movq    $0x1bfffffffffffff9, %rax
        movq    %rax, 2176(%rbp)
        movq    $0xffffffffffffff9, %rax
        movq    %rax, 2184(%rbp)
        movq    $0x7fffffffffffffc, %rax
        movq    %rax, 2192(%rbp)
        movq    $0x1ffffffffffffffe, %rax
        movq    %rax, 2200(%rbp)
        movq    $0x1ffffffffffffff8, %rax
        movq    %rax, 2208(%rbp)
        movq    $0x17fffffffffffff8, %rax
        movq    %rax, 2216(%rbp)
        movq    $0xbfffffffffffffb, %rax
        movq    %rax, 2224(%rbp)
        movq    $0xffffffffffffff8, %rax
        movq    %rax, 2232(%rbp)
        movq    $0x33fffffffffffff3, %rax
        movq    %rax, 2240(%rbp)
        movq    $0x19fffffffffffff3, %rax
        movq    %rax, 2248(%rbp)
        movq    $0x800000000000000, %rax
        movq    %rax, 2256(%rbp)
        movq    $0x400000000000001, %rax
        movq    %rax, 2264(%rbp)
        movq    $0xbffffffffffffff, %rax
        movq    %rax, 2272(%rbp)
        movq    $0xc7ffffffffffffce, %rax
        movq    %rax, 2280(%rbp)
        movq    $0x63ffffffffffffce, %rax
        movq    %rax, 2288(%rbp)
        movq    $0xdfffffffffffffc8, %rax
        movq    %rax, 2296(%rbp)
        movq    $0x6fffffffffffffc8, %rax
        movq    %rax, 2304(%rbp)
        movq    $0xbfffffffffffffa, %rax
        movq    %rax, 2312(%rbp)
        movq    $0x17fffffffffffff4, %rax
        movq    %rax, 2320(%rbp)

// Save the result and point pointers; k = scalar mod n_521

        movq    %rdi, 8528(%rbp)
        movq    %rdx, 8536(%rbp)
        leaq    576(%rbp), %rdi
        CFI_CALL(Lp521_jscalarmul_mod_n521_9)

// n_521 - k, the flag of k even (all ones) and u = (k or n_521 - k) + 2^522

        movq    $0xbb6fb71e91386409, %rax
        subq    576(%rbp), %rax
        movq    %rax, 648(%rbp)
        movq    $0x3bb5c9b8899c47ae, %rax
        sbbq    584(%rbp), %rax
        movq    %rax, 656(%rbp)
        movq    $0x7fcc0148f709a5d0, %rax
        sbbq    592(%rbp), %rax
        movq    %rax, 664(%rbp)
        movq    $0x51868783bf2f966b, %rax
        sbbq    600(%rbp), %rax
        movq    %rax, 672(%rbp)
        movq    $0xfffffffffffffffa, %rax
        sbbq    608(%rbp), %rax
        movq    %rax, 680(%rbp)
        movq    $0xffffffffffffffff, %rax
        sbbq    616(%rbp), %rax
        movq    %rax, 688(%rbp)
        movq    $0xffffffffffffffff, %rax
        sbbq    624(%rbp), %rax
        movq    %rax, 696(%rbp)
        movq    $0xffffffffffffffff, %rax
        sbbq    632(%rbp), %rax
        movq    %rax, 704(%rbp)
        movq    $0x1ff, %rax
        sbbq    640(%rbp), %rax
        movq    %rax, 712(%rbp)
        movq    576(%rbp), %rcx
        andq    $1, %rcx
        subq    $1, %rcx
        movq    %rcx, 8512(%rbp)
        movq    576(%rbp), %rax
        testq   %rcx, %rcx
        cmovnzq 648(%rbp), %rax
        movq    %rax, 720(%rbp)
        movq    584(%rbp), %rax
        testq   %rcx, %rcx
        cmovnzq 656(%rbp), %rax
        movq    %rax, 728(%rbp)
        movq    592(%rbp), %rax
        testq   %rcx, %rcx
        cmovnzq 664(%rbp), %rax
        movq    %rax, 736(%rbp)
        movq    600(%rbp), %rax
        testq   %rcx, %rcx
        cmovnzq 672(%rbp), %rax
        movq    %rax, 744(%rbp)
        movq    608(%rbp), %rax
        testq   %rcx, %rcx
        cmovnzq 680(%rbp), %rax
        movq    %rax, 752(%rbp)
        movq    616(%rbp), %rax
        testq   %rcx, %rcx
        cmovnzq 688(%rbp), %rax
        movq    %rax, 760(%rbp)
        movq    624(%rbp), %rax
        testq   %rcx, %rcx
        cmovnzq 696(%rbp), %rax
        movq    %rax, 768(%rbp)
        movq    632(%rbp), %rax
        testq   %rcx, %rcx
        cmovnzq 704(%rbp), %rax
        movq    %rax, 776(%rbp)
        movq    640(%rbp), %rax
        testq   %rcx, %rcx
        cmovnzq 712(%rbp), %rax
        orq     $0x400, %rax
        movq    %rax, 784(%rbp)
        CFI_CALL(Lp521_jscalarmul_digits)

// The input point mod p_521, in radix 2^58

        leaq    864(%rbp), %rdi
        movq    8536(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_mod_p521_9)
        leaq    7888(%rbp), %rdi
        leaq    864(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_fromsat)
        leaq    936(%rbp), %rdi
        movq    8536(%rbp), %rsi
        addq    $72, %rsi
        CFI_CALL(Lp521_jscalarmul_mod_p521_9)
        leaq    7960(%rbp), %rdi
        leaq    936(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_fromsat)
        leaq    1008(%rbp), %rdi
        movq    8536(%rbp), %rsi
        addq    $144, %rsi
        CFI_CALL(Lp521_jscalarmul_mod_p521_9)
        leaq    7024(%rbp), %rdi
        leaq    1008(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_fromsat)

// The table, its planes; the start from the top digit 86

        CFI_CALL(Lp521_jscalarmul_table)
        CFI_CALL(Lp521_jscalarmul_planes)
        movq    $86,  8520(%rbp)
        leaq    8400(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_sel)
        CFI_CALL(Lp521_jscalarmul_pick)
        CFI_CALL(Lp521_jscalarmul_start)
        CFI_CALL(Lp521_jscalarmul_hstart)
        movq    $85,  8520(%rbp)
        CFI_CALL(Lp521_jscalarmul_windows)

// The other batches of 8 digits

        leaq    8392(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_sel)
        movq    $79,  8520(%rbp)
        CFI_CALL(Lp521_jscalarmul_windows)
        leaq    8384(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_sel)
        movq    $71,  8520(%rbp)
        CFI_CALL(Lp521_jscalarmul_windows)
        leaq    8376(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_sel)
        movq    $63,  8520(%rbp)
        CFI_CALL(Lp521_jscalarmul_windows)
        leaq    8368(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_sel)
        movq    $55,  8520(%rbp)
        CFI_CALL(Lp521_jscalarmul_windows)
        leaq    8360(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_sel)
        movq    $47,  8520(%rbp)
        CFI_CALL(Lp521_jscalarmul_windows)
        leaq    8352(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_sel)
        movq    $39,  8520(%rbp)
        CFI_CALL(Lp521_jscalarmul_windows)
        leaq    8344(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_sel)
        movq    $31,  8520(%rbp)
        CFI_CALL(Lp521_jscalarmul_windows)
        leaq    8336(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_sel)
        movq    $23,  8520(%rbp)
        CFI_CALL(Lp521_jscalarmul_windows)
        leaq    8328(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_sel)
        movq    $15,  8520(%rbp)
        CFI_CALL(Lp521_jscalarmul_windows)
        leaq    8320(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_sel)
        movq    $7,  8520(%rbp)
        CFI_CALL(Lp521_jscalarmul_windows)

// The result: (X3, Y, Z * F) to saturated form mod p_521, y negated if k even

        CFI_CALL(Lp521_jscalarmul_hstout)
        CFI_CALL(Lp521_jscalarmul_end)
        movq    8528(%rbp), %rdi
        leaq    1512(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_tosat)
        movq    8528(%rbp), %rdi
        movq    %rdi, %rsi
        CFI_CALL(Lp521_jscalarmul_mod_p521_9)
        movq    8528(%rbp), %rdi
        addq    $72, %rdi
        leaq    288(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_tosat)
        movq    8528(%rbp), %rdi
        addq    $72, %rdi
        movq    %rdi, %rsi
        CFI_CALL(Lp521_jscalarmul_mod_p521_9)
        movq    8528(%rbp), %rdi
        addq    $144, %rdi
        leaq    2632(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_tosat)
        movq    8528(%rbp), %rdi
        addq    $144, %rdi
        movq    %rdi, %rsi
        CFI_CALL(Lp521_jscalarmul_mod_p521_9)
        movq    8528(%rbp), %rdi
        addq    $72, %rdi
        movq    8512(%rbp), %rsi
        movq    %rdi, %rdx
        CFI_CALL(Lp521_jscalarmul_optneg)

// Restore stack and registers and return

        CFI_INC_RSP(15424)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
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
// Local routine: the windows of digits [%rbp + 8520] down to the next multiple
// of 8 (the digit counter ends one below it).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_windows)

        .balign 64
Lp521_jscalarmul_windows:
        CFI_START
Lp521_jscalarmul_windows_loop:
        CFI_CALL(Lp521_jscalarmul_window)
        subq    $1,  8520(%rbp)
        movq    8520(%rbp), %rax
        notq    %rax
        testq   $7, %rax
        jnz     Lp521_jscalarmul_windows_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_windows)

// ****************************************************************************
// Local routine: the entry of the digit [%rbp + 8520]: its looked-up entry
// copied to %rbp + 432, y negated as 2p - y if the digit is negative.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_pick)

        .balign 64
Lp521_jscalarmul_pick:
        CFI_START
        movq    8520(%rbp), %r8
        movq    %r8, %rax
        andq    $7, %rax
        imulq   $144, %rax, %rax
        leaq    2560(%rbp,%rax,1), %rsi
        leaq    432(%rbp), %rdi
        vmovdqu 0(%rsi), %ymm0
        vmovdqu 32(%rsi), %ymm1
        vmovdqu 64(%rsi), %ymm2
        vmovdqu 96(%rsi), %ymm3
        vmovdqu 128(%rsi), %xmm4
        vmovdqu %ymm0, 0(%rdi)
        vmovdqu %ymm1, 32(%rdi)
        vmovdqu %ymm2, 64(%rdi)
        vmovdqu %ymm3, 96(%rdi)
        vmovdqu %xmm4, 128(%rdi)
        vzeroupper
        movsx    8416(%rbp,%r8,1), %rcx
        movq    72(%rdi), %rax
        movq    $0x7fffffffffffffe, %rdx
        subq    %rax, %rdx
        testq   %rcx, %rcx
        cmovnzq %rdx, %rax
        movq    %rax, 72(%rdi)
        movq    80(%rdi), %rax
        movq    $0x7fffffffffffffe, %rdx
        subq    %rax, %rdx
        testq   %rcx, %rcx
        cmovnzq %rdx, %rax
        movq    %rax, 80(%rdi)
        movq    88(%rdi), %rax
        movq    $0x7fffffffffffffe, %rdx
        subq    %rax, %rdx
        testq   %rcx, %rcx
        cmovnzq %rdx, %rax
        movq    %rax, 88(%rdi)
        movq    96(%rdi), %rax
        movq    $0x7fffffffffffffe, %rdx
        subq    %rax, %rdx
        testq   %rcx, %rcx
        cmovnzq %rdx, %rax
        movq    %rax, 96(%rdi)
        movq    104(%rdi), %rax
        movq    $0x7fffffffffffffe, %rdx
        subq    %rax, %rdx
        testq   %rcx, %rcx
        cmovnzq %rdx, %rax
        movq    %rax, 104(%rdi)
        movq    112(%rdi), %rax
        movq    $0x7fffffffffffffe, %rdx
        subq    %rax, %rdx
        testq   %rcx, %rcx
        cmovnzq %rdx, %rax
        movq    %rax, 112(%rdi)
        movq    120(%rdi), %rax
        movq    $0x7fffffffffffffe, %rdx
        subq    %rax, %rdx
        testq   %rcx, %rcx
        cmovnzq %rdx, %rax
        movq    %rax, 120(%rdi)
        movq    128(%rdi), %rax
        movq    $0x7fffffffffffffe, %rdx
        subq    %rax, %rdx
        testq   %rcx, %rcx
        cmovnzq %rdx, %rax
        movq    %rax, 128(%rdi)
        movq    136(%rdi), %rax
        movq    $0x3fffffffffffffe, %rdx
        subq    %rax, %rdx
        testq   %rcx, %rcx
        cmovnzq %rdx, %rax
        movq    %rax, 136(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_pick)

// ****************************************************************************
// Local routine: 8 constant-time table lookups: the entries selected by the
// 8 index bytes at %rsi, to %rbp + 2560 + 144 l. For each dword position q and
// group g, vpermd selects dword q of the entries (i AND 7) of the plane, and
// the mask of the lanes with i >> 3 = g keeps those of group g.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_sel)

        .balign 64
Lp521_jscalarmul_sel:
        CFI_START
        vpmovzxbd (%rsi), %ymm8
        vpsrld  $3, %ymm8, %ymm9
        movl    $1, %eax
        vmovd   %eax, %xmm14
        vpbroadcastd %xmm14, %ymm14
        vpsubd  %ymm14, %ymm9, %ymm10
        vpsrad  $31, %ymm10, %ymm10
        vpxor   %ymm14, %ymm9, %ymm11
        vpsubd  %ymm14, %ymm11, %ymm11
        vpsrad  $31, %ymm11, %ymm11
        vpaddd  %ymm14, %ymm14, %ymm15
        vpxor   %ymm15, %ymm9, %ymm12
        vpsubd  %ymm14, %ymm12, %ymm12
        vpsrad  $31, %ymm12, %ymm12
        vpaddd  %ymm14, %ymm15, %ymm15
        vpxor   %ymm15, %ymm9, %ymm13
        vpsubd  %ymm14, %ymm13, %ymm13
        vpsrad  $31, %ymm13, %ymm13
        vpermd  3712(%rbp), %ymm8, %ymm0
        vpand   %ymm10, %ymm0, %ymm0
        vpermd  4864(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm0, %ymm0
        vpermd  6016(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm0, %ymm0
        vpermd  7168(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm0, %ymm0
        vpermd  3744(%rbp), %ymm8, %ymm1
        vpand   %ymm10, %ymm1, %ymm1
        vpermd  4896(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm1, %ymm1
        vpermd  6048(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm1, %ymm1
        vpermd  7200(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm1, %ymm1
        vpermd  3776(%rbp), %ymm8, %ymm2
        vpand   %ymm10, %ymm2, %ymm2
        vpermd  4928(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm2, %ymm2
        vpermd  6080(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm2, %ymm2
        vpermd  7232(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm2, %ymm2
        vpermd  3808(%rbp), %ymm8, %ymm3
        vpand   %ymm10, %ymm3, %ymm3
        vpermd  4960(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm3, %ymm3
        vpermd  6112(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm3, %ymm3
        vpermd  7264(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm3, %ymm3
        vpermd  3840(%rbp), %ymm8, %ymm4
        vpand   %ymm10, %ymm4, %ymm4
        vpermd  4992(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm4, %ymm4
        vpermd  6144(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm4, %ymm4
        vpermd  7296(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm4, %ymm4
        vpermd  3872(%rbp), %ymm8, %ymm5
        vpand   %ymm10, %ymm5, %ymm5
        vpermd  5024(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm5, %ymm5
        vpermd  6176(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm5, %ymm5
        vpermd  7328(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm5, %ymm5
        vpermd  3904(%rbp), %ymm8, %ymm6
        vpand   %ymm10, %ymm6, %ymm6
        vpermd  5056(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm6, %ymm6
        vpermd  6208(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm6, %ymm6
        vpermd  7360(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm6, %ymm6
        vpermd  3936(%rbp), %ymm8, %ymm7
        vpand   %ymm10, %ymm7, %ymm7
        vpermd  5088(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm7, %ymm7
        vpermd  6240(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm7, %ymm7
        vpermd  7392(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm7, %ymm7
        vpshufd $0xb1, %ymm1, %ymm9
        vpshufd $0xb1, %ymm0, %ymm14
        vpblendd $0xaa, %ymm9, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm14, %ymm1
        vpshufd $0xb1, %ymm3, %ymm9
        vpshufd $0xb1, %ymm2, %ymm14
        vpblendd $0xaa, %ymm9, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm14, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm9
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm14
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm9, %ymm0
        vmovdqa %ymm14, %ymm1
        vpshufd $0xb1, %ymm5, %ymm9
        vpshufd $0xb1, %ymm4, %ymm14
        vpblendd $0xaa, %ymm9, %ymm4, %ymm4
        vpblendd $0xaa, %ymm5, %ymm14, %ymm5
        vpshufd $0xb1, %ymm7, %ymm9
        vpshufd $0xb1, %ymm6, %ymm14
        vpblendd $0xaa, %ymm9, %ymm6, %ymm6
        vpblendd $0xaa, %ymm7, %ymm14, %ymm7
        vpunpcklqdq %ymm6, %ymm4, %ymm9
        vpunpckhqdq %ymm6, %ymm4, %ymm6
        vpunpcklqdq %ymm7, %ymm5, %ymm14
        vpunpckhqdq %ymm7, %ymm5, %ymm7
        vmovdqa %ymm9, %ymm4
        vmovdqa %ymm14, %ymm5
        vperm2i128 $0x20, %ymm4, %ymm0, %ymm9
        vperm2i128 $0x31, %ymm4, %ymm0, %ymm4
        vmovdqa %ymm9, %ymm0
        vperm2i128 $0x20, %ymm5, %ymm1, %ymm9
        vperm2i128 $0x31, %ymm5, %ymm1, %ymm5
        vmovdqa %ymm9, %ymm1
        vperm2i128 $0x20, %ymm6, %ymm2, %ymm9
        vperm2i128 $0x31, %ymm6, %ymm2, %ymm6
        vmovdqa %ymm9, %ymm2
        vperm2i128 $0x20, %ymm7, %ymm3, %ymm9
        vperm2i128 $0x31, %ymm7, %ymm3, %ymm7
        vmovdqa %ymm9, %ymm3
        vmovdqu %ymm0, 2560(%rbp)
        vmovdqu %ymm1, 2704(%rbp)
        vmovdqu %ymm2, 2848(%rbp)
        vmovdqu %ymm3, 2992(%rbp)
        vmovdqu %ymm4, 3136(%rbp)
        vmovdqu %ymm5, 3280(%rbp)
        vmovdqu %ymm6, 3424(%rbp)
        vmovdqu %ymm7, 3568(%rbp)
        vpermd  3968(%rbp), %ymm8, %ymm0
        vpand   %ymm10, %ymm0, %ymm0
        vpermd  5120(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm0, %ymm0
        vpermd  6272(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm0, %ymm0
        vpermd  7424(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm0, %ymm0
        vpermd  4000(%rbp), %ymm8, %ymm1
        vpand   %ymm10, %ymm1, %ymm1
        vpermd  5152(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm1, %ymm1
        vpermd  6304(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm1, %ymm1
        vpermd  7456(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm1, %ymm1
        vpermd  4032(%rbp), %ymm8, %ymm2
        vpand   %ymm10, %ymm2, %ymm2
        vpermd  5184(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm2, %ymm2
        vpermd  6336(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm2, %ymm2
        vpermd  7488(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm2, %ymm2
        vpermd  4064(%rbp), %ymm8, %ymm3
        vpand   %ymm10, %ymm3, %ymm3
        vpermd  5216(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm3, %ymm3
        vpermd  6368(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm3, %ymm3
        vpermd  7520(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm3, %ymm3
        vpermd  4096(%rbp), %ymm8, %ymm4
        vpand   %ymm10, %ymm4, %ymm4
        vpermd  5248(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm4, %ymm4
        vpermd  6400(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm4, %ymm4
        vpermd  7552(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm4, %ymm4
        vpermd  4128(%rbp), %ymm8, %ymm5
        vpand   %ymm10, %ymm5, %ymm5
        vpermd  5280(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm5, %ymm5
        vpermd  6432(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm5, %ymm5
        vpermd  7584(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm5, %ymm5
        vpermd  4160(%rbp), %ymm8, %ymm6
        vpand   %ymm10, %ymm6, %ymm6
        vpermd  5312(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm6, %ymm6
        vpermd  6464(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm6, %ymm6
        vpermd  7616(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm6, %ymm6
        vpermd  4192(%rbp), %ymm8, %ymm7
        vpand   %ymm10, %ymm7, %ymm7
        vpermd  5344(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm7, %ymm7
        vpermd  6496(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm7, %ymm7
        vpermd  7648(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm7, %ymm7
        vpshufd $0xb1, %ymm1, %ymm9
        vpshufd $0xb1, %ymm0, %ymm14
        vpblendd $0xaa, %ymm9, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm14, %ymm1
        vpshufd $0xb1, %ymm3, %ymm9
        vpshufd $0xb1, %ymm2, %ymm14
        vpblendd $0xaa, %ymm9, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm14, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm9
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm14
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm9, %ymm0
        vmovdqa %ymm14, %ymm1
        vpshufd $0xb1, %ymm5, %ymm9
        vpshufd $0xb1, %ymm4, %ymm14
        vpblendd $0xaa, %ymm9, %ymm4, %ymm4
        vpblendd $0xaa, %ymm5, %ymm14, %ymm5
        vpshufd $0xb1, %ymm7, %ymm9
        vpshufd $0xb1, %ymm6, %ymm14
        vpblendd $0xaa, %ymm9, %ymm6, %ymm6
        vpblendd $0xaa, %ymm7, %ymm14, %ymm7
        vpunpcklqdq %ymm6, %ymm4, %ymm9
        vpunpckhqdq %ymm6, %ymm4, %ymm6
        vpunpcklqdq %ymm7, %ymm5, %ymm14
        vpunpckhqdq %ymm7, %ymm5, %ymm7
        vmovdqa %ymm9, %ymm4
        vmovdqa %ymm14, %ymm5
        vperm2i128 $0x20, %ymm4, %ymm0, %ymm9
        vperm2i128 $0x31, %ymm4, %ymm0, %ymm4
        vmovdqa %ymm9, %ymm0
        vperm2i128 $0x20, %ymm5, %ymm1, %ymm9
        vperm2i128 $0x31, %ymm5, %ymm1, %ymm5
        vmovdqa %ymm9, %ymm1
        vperm2i128 $0x20, %ymm6, %ymm2, %ymm9
        vperm2i128 $0x31, %ymm6, %ymm2, %ymm6
        vmovdqa %ymm9, %ymm2
        vperm2i128 $0x20, %ymm7, %ymm3, %ymm9
        vperm2i128 $0x31, %ymm7, %ymm3, %ymm7
        vmovdqa %ymm9, %ymm3
        vmovdqu %ymm0, 2592(%rbp)
        vmovdqu %ymm1, 2736(%rbp)
        vmovdqu %ymm2, 2880(%rbp)
        vmovdqu %ymm3, 3024(%rbp)
        vmovdqu %ymm4, 3168(%rbp)
        vmovdqu %ymm5, 3312(%rbp)
        vmovdqu %ymm6, 3456(%rbp)
        vmovdqu %ymm7, 3600(%rbp)
        vpermd  4224(%rbp), %ymm8, %ymm0
        vpand   %ymm10, %ymm0, %ymm0
        vpermd  5376(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm0, %ymm0
        vpermd  6528(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm0, %ymm0
        vpermd  7680(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm0, %ymm0
        vpermd  4256(%rbp), %ymm8, %ymm1
        vpand   %ymm10, %ymm1, %ymm1
        vpermd  5408(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm1, %ymm1
        vpermd  6560(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm1, %ymm1
        vpermd  7712(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm1, %ymm1
        vpermd  4288(%rbp), %ymm8, %ymm2
        vpand   %ymm10, %ymm2, %ymm2
        vpermd  5440(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm2, %ymm2
        vpermd  6592(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm2, %ymm2
        vpermd  7744(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm2, %ymm2
        vpermd  4320(%rbp), %ymm8, %ymm3
        vpand   %ymm10, %ymm3, %ymm3
        vpermd  5472(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm3, %ymm3
        vpermd  6624(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm3, %ymm3
        vpermd  7776(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm3, %ymm3
        vpermd  4352(%rbp), %ymm8, %ymm4
        vpand   %ymm10, %ymm4, %ymm4
        vpermd  5504(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm4, %ymm4
        vpermd  6656(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm4, %ymm4
        vpermd  7808(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm4, %ymm4
        vpermd  4384(%rbp), %ymm8, %ymm5
        vpand   %ymm10, %ymm5, %ymm5
        vpermd  5536(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm5, %ymm5
        vpermd  6688(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm5, %ymm5
        vpermd  7840(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm5, %ymm5
        vpermd  4416(%rbp), %ymm8, %ymm6
        vpand   %ymm10, %ymm6, %ymm6
        vpermd  5568(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm6, %ymm6
        vpermd  6720(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm6, %ymm6
        vpermd  7872(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm6, %ymm6
        vpermd  4448(%rbp), %ymm8, %ymm7
        vpand   %ymm10, %ymm7, %ymm7
        vpermd  5600(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm7, %ymm7
        vpermd  6752(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm7, %ymm7
        vpermd  7904(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm7, %ymm7
        vpshufd $0xb1, %ymm1, %ymm9
        vpshufd $0xb1, %ymm0, %ymm14
        vpblendd $0xaa, %ymm9, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm14, %ymm1
        vpshufd $0xb1, %ymm3, %ymm9
        vpshufd $0xb1, %ymm2, %ymm14
        vpblendd $0xaa, %ymm9, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm14, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm9
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm14
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm9, %ymm0
        vmovdqa %ymm14, %ymm1
        vpshufd $0xb1, %ymm5, %ymm9
        vpshufd $0xb1, %ymm4, %ymm14
        vpblendd $0xaa, %ymm9, %ymm4, %ymm4
        vpblendd $0xaa, %ymm5, %ymm14, %ymm5
        vpshufd $0xb1, %ymm7, %ymm9
        vpshufd $0xb1, %ymm6, %ymm14
        vpblendd $0xaa, %ymm9, %ymm6, %ymm6
        vpblendd $0xaa, %ymm7, %ymm14, %ymm7
        vpunpcklqdq %ymm6, %ymm4, %ymm9
        vpunpckhqdq %ymm6, %ymm4, %ymm6
        vpunpcklqdq %ymm7, %ymm5, %ymm14
        vpunpckhqdq %ymm7, %ymm5, %ymm7
        vmovdqa %ymm9, %ymm4
        vmovdqa %ymm14, %ymm5
        vperm2i128 $0x20, %ymm4, %ymm0, %ymm9
        vperm2i128 $0x31, %ymm4, %ymm0, %ymm4
        vmovdqa %ymm9, %ymm0
        vperm2i128 $0x20, %ymm5, %ymm1, %ymm9
        vperm2i128 $0x31, %ymm5, %ymm1, %ymm5
        vmovdqa %ymm9, %ymm1
        vperm2i128 $0x20, %ymm6, %ymm2, %ymm9
        vperm2i128 $0x31, %ymm6, %ymm2, %ymm6
        vmovdqa %ymm9, %ymm2
        vperm2i128 $0x20, %ymm7, %ymm3, %ymm9
        vperm2i128 $0x31, %ymm7, %ymm3, %ymm7
        vmovdqa %ymm9, %ymm3
        vmovdqu %ymm0, 2624(%rbp)
        vmovdqu %ymm1, 2768(%rbp)
        vmovdqu %ymm2, 2912(%rbp)
        vmovdqu %ymm3, 3056(%rbp)
        vmovdqu %ymm4, 3200(%rbp)
        vmovdqu %ymm5, 3344(%rbp)
        vmovdqu %ymm6, 3488(%rbp)
        vmovdqu %ymm7, 3632(%rbp)
        vpermd  4480(%rbp), %ymm8, %ymm0
        vpand   %ymm10, %ymm0, %ymm0
        vpermd  5632(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm0, %ymm0
        vpermd  6784(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm0, %ymm0
        vpermd  7936(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm0, %ymm0
        vpermd  4512(%rbp), %ymm8, %ymm1
        vpand   %ymm10, %ymm1, %ymm1
        vpermd  5664(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm1, %ymm1
        vpermd  6816(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm1, %ymm1
        vpermd  7968(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm1, %ymm1
        vpermd  4544(%rbp), %ymm8, %ymm2
        vpand   %ymm10, %ymm2, %ymm2
        vpermd  5696(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm2, %ymm2
        vpermd  6848(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm2, %ymm2
        vpermd  8000(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm2, %ymm2
        vpermd  4576(%rbp), %ymm8, %ymm3
        vpand   %ymm10, %ymm3, %ymm3
        vpermd  5728(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm3, %ymm3
        vpermd  6880(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm3, %ymm3
        vpermd  8032(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm3, %ymm3
        vpermd  4608(%rbp), %ymm8, %ymm4
        vpand   %ymm10, %ymm4, %ymm4
        vpermd  5760(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm4, %ymm4
        vpermd  6912(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm4, %ymm4
        vpermd  8064(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm4, %ymm4
        vpermd  4640(%rbp), %ymm8, %ymm5
        vpand   %ymm10, %ymm5, %ymm5
        vpermd  5792(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm5, %ymm5
        vpermd  6944(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm5, %ymm5
        vpermd  8096(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm5, %ymm5
        vpermd  4672(%rbp), %ymm8, %ymm6
        vpand   %ymm10, %ymm6, %ymm6
        vpermd  5824(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm6, %ymm6
        vpermd  6976(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm6, %ymm6
        vpermd  8128(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm6, %ymm6
        vpermd  4704(%rbp), %ymm8, %ymm7
        vpand   %ymm10, %ymm7, %ymm7
        vpermd  5856(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm7, %ymm7
        vpermd  7008(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm7, %ymm7
        vpermd  8160(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm7, %ymm7
        vpshufd $0xb1, %ymm1, %ymm9
        vpshufd $0xb1, %ymm0, %ymm14
        vpblendd $0xaa, %ymm9, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm14, %ymm1
        vpshufd $0xb1, %ymm3, %ymm9
        vpshufd $0xb1, %ymm2, %ymm14
        vpblendd $0xaa, %ymm9, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm14, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm9
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm14
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm9, %ymm0
        vmovdqa %ymm14, %ymm1
        vpshufd $0xb1, %ymm5, %ymm9
        vpshufd $0xb1, %ymm4, %ymm14
        vpblendd $0xaa, %ymm9, %ymm4, %ymm4
        vpblendd $0xaa, %ymm5, %ymm14, %ymm5
        vpshufd $0xb1, %ymm7, %ymm9
        vpshufd $0xb1, %ymm6, %ymm14
        vpblendd $0xaa, %ymm9, %ymm6, %ymm6
        vpblendd $0xaa, %ymm7, %ymm14, %ymm7
        vpunpcklqdq %ymm6, %ymm4, %ymm9
        vpunpckhqdq %ymm6, %ymm4, %ymm6
        vpunpcklqdq %ymm7, %ymm5, %ymm14
        vpunpckhqdq %ymm7, %ymm5, %ymm7
        vmovdqa %ymm9, %ymm4
        vmovdqa %ymm14, %ymm5
        vperm2i128 $0x20, %ymm4, %ymm0, %ymm9
        vperm2i128 $0x31, %ymm4, %ymm0, %ymm4
        vmovdqa %ymm9, %ymm0
        vperm2i128 $0x20, %ymm5, %ymm1, %ymm9
        vperm2i128 $0x31, %ymm5, %ymm1, %ymm5
        vmovdqa %ymm9, %ymm1
        vperm2i128 $0x20, %ymm6, %ymm2, %ymm9
        vperm2i128 $0x31, %ymm6, %ymm2, %ymm6
        vmovdqa %ymm9, %ymm2
        vperm2i128 $0x20, %ymm7, %ymm3, %ymm9
        vperm2i128 $0x31, %ymm7, %ymm3, %ymm7
        vmovdqa %ymm9, %ymm3
        vmovdqu %ymm0, 2656(%rbp)
        vmovdqu %ymm1, 2800(%rbp)
        vmovdqu %ymm2, 2944(%rbp)
        vmovdqu %ymm3, 3088(%rbp)
        vmovdqu %ymm4, 3232(%rbp)
        vmovdqu %ymm5, 3376(%rbp)
        vmovdqu %ymm6, 3520(%rbp)
        vmovdqu %ymm7, 3664(%rbp)
        vpermd  4736(%rbp), %ymm8, %ymm0
        vpand   %ymm10, %ymm0, %ymm0
        vpermd  5888(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm0, %ymm0
        vpermd  7040(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm0, %ymm0
        vpermd  8192(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm0, %ymm0
        vpermd  4768(%rbp), %ymm8, %ymm1
        vpand   %ymm10, %ymm1, %ymm1
        vpermd  5920(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm1, %ymm1
        vpermd  7072(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm1, %ymm1
        vpermd  8224(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm1, %ymm1
        vpermd  4800(%rbp), %ymm8, %ymm2
        vpand   %ymm10, %ymm2, %ymm2
        vpermd  5952(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm2, %ymm2
        vpermd  7104(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm2, %ymm2
        vpermd  8256(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm2, %ymm2
        vpermd  4832(%rbp), %ymm8, %ymm3
        vpand   %ymm10, %ymm3, %ymm3
        vpermd  5984(%rbp), %ymm8, %ymm15
        vpand   %ymm11, %ymm15, %ymm15
        vpor    %ymm15, %ymm3, %ymm3
        vpermd  7136(%rbp), %ymm8, %ymm15
        vpand   %ymm12, %ymm15, %ymm15
        vpor    %ymm15, %ymm3, %ymm3
        vpermd  8288(%rbp), %ymm8, %ymm15
        vpand   %ymm13, %ymm15, %ymm15
        vpor    %ymm15, %ymm3, %ymm3
        vpxor   %ymm4, %ymm4, %ymm4
        vpxor   %ymm5, %ymm5, %ymm5
        vpxor   %ymm6, %ymm6, %ymm6
        vpxor   %ymm7, %ymm7, %ymm7
        vpshufd $0xb1, %ymm1, %ymm9
        vpshufd $0xb1, %ymm0, %ymm14
        vpblendd $0xaa, %ymm9, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm14, %ymm1
        vpshufd $0xb1, %ymm3, %ymm9
        vpshufd $0xb1, %ymm2, %ymm14
        vpblendd $0xaa, %ymm9, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm14, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm9
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm14
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm9, %ymm0
        vmovdqa %ymm14, %ymm1
        vpshufd $0xb1, %ymm5, %ymm9
        vpshufd $0xb1, %ymm4, %ymm14
        vpblendd $0xaa, %ymm9, %ymm4, %ymm4
        vpblendd $0xaa, %ymm5, %ymm14, %ymm5
        vpshufd $0xb1, %ymm7, %ymm9
        vpshufd $0xb1, %ymm6, %ymm14
        vpblendd $0xaa, %ymm9, %ymm6, %ymm6
        vpblendd $0xaa, %ymm7, %ymm14, %ymm7
        vpunpcklqdq %ymm6, %ymm4, %ymm9
        vpunpckhqdq %ymm6, %ymm4, %ymm6
        vpunpcklqdq %ymm7, %ymm5, %ymm14
        vpunpckhqdq %ymm7, %ymm5, %ymm7
        vmovdqa %ymm9, %ymm4
        vmovdqa %ymm14, %ymm5
        vperm2i128 $0x20, %ymm4, %ymm0, %ymm9
        vperm2i128 $0x31, %ymm4, %ymm0, %ymm4
        vmovdqa %ymm9, %ymm0
        vperm2i128 $0x20, %ymm5, %ymm1, %ymm9
        vperm2i128 $0x31, %ymm5, %ymm1, %ymm5
        vmovdqa %ymm9, %ymm1
        vperm2i128 $0x20, %ymm6, %ymm2, %ymm9
        vperm2i128 $0x31, %ymm6, %ymm2, %ymm6
        vmovdqa %ymm9, %ymm2
        vperm2i128 $0x20, %ymm7, %ymm3, %ymm9
        vperm2i128 $0x31, %ymm7, %ymm3, %ymm7
        vmovdqa %ymm9, %ymm3
        vmovdqu %xmm0, 2688(%rbp)
        vmovdqu %xmm1, 2832(%rbp)
        vmovdqu %xmm2, 2976(%rbp)
        vmovdqu %xmm3, 3120(%rbp)
        vmovdqu %xmm4, 3264(%rbp)
        vmovdqu %xmm5, 3408(%rbp)
        vmovdqu %xmm6, 3552(%rbp)
        vmovdqu %xmm7, 3696(%rbp)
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
        leaq    8639(%rbp), %rdi
        andq    $-64, %rdi
        vmovdqu 192(%rdi), %ymm3
        vpsllq  $3, %ymm3, %ymm3
        vmovdqu 224(%rdi), %ymm4
        vpsllq  $3, %ymm4, %ymm4
        vmovdqu 256(%rdi), %ymm5
        vpsllq  $3, %ymm5, %ymm5
        vmovdqu %ymm3, 2816(%rdi)
        vmovdqu %ymm4, 2848(%rdi)
        vmovdqu %ymm5, 2880(%rdi)
        vpaddq  %ymm4, %ymm3, %ymm6
        vmovdqu %ymm6, 2912(%rdi)
        vpaddq  %ymm5, %ymm3, %ymm6
        vmovdqu %ymm6, 2944(%rdi)
        vpaddq  %ymm5, %ymm4, %ymm6
        vmovdqu %ymm6, 2976(%rdi)
        leaq    2912(%rdi), %r14
        leaq    4480(%rdi), %rsi
        vmovdqu 288(%rdi), %ymm0
        movq     -96(%r14), %rdx
        vmovdqu 320(%rdi), %ymm1
        movq     -88(%r14), %rcx
        vmovdqu 352(%rdi), %ymm2
        addq    %rcx, %rcx
        vpsllq  $1, %ymm0, %ymm0
        movq     -80(%r14), %r15
        vpsllq  $1, %ymm1, %ymm1
        addq    %r15, %r15
        vpsllq  $1, %ymm2, %ymm2
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpaddq  (%rdi), %ymm0, %ymm0
        mulxq   %r15, %r10, %r13
        vpaddq  32(%rdi), %ymm1, %ymm1
        movq    %r15, %rdx
        vpaddq  64(%rdi), %ymm2, %ymm2
        mulxq   %rcx, %rax, %rbx
        vpsubq  192(%rdi), %ymm0, %ymm0
        addq    %rax, %r8
        vpsubq  224(%rdi), %ymm1, %ymm1
        adcq    %rbx, %r11
        vpsubq  256(%rdi), %ymm2, %ymm2
        mulxq    -80(%r14), %rax, %rbx
        addq    %rax, %r9
        vpaddq  5952(%rdi), %ymm0, %ymm0
        adcq    %rbx, %r12
        vpaddq  5984(%rdi), %ymm1, %ymm1
        movq     -88(%r14), %rdx
        vpaddq  6016(%rdi), %ymm2, %ymm2
        mulxq   %rdx, %rax, %rbx
        vpsrlq  $58, %ymm0, %ymm3
        addq    %rax, %r10
        vpand   5888(%rdi), %ymm0, %ymm0
        adcq    %rbx, %r13
        vpsrlq  $58, %ymm1, %ymm4
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vpand   5888(%rdi), %ymm1, %ymm1
        movq    %r9,  -120(%rsi)
        vpsrlq  $58, %ymm2, %ymm5
        movq    %r12,  -88(%rsi)
        vpand   5888(%rdi), %ymm2, %ymm2
        movq    %r10,  -112(%rsi)
        vpaddq  %ymm3, %ymm1, %ymm1
        movq    %r13,  -80(%rsi)
        vpaddq  %ymm4, %ymm2, %ymm2
        movq     -64(%r14), %rdx
        vpermq  $0xd2, %ymm5, %ymm5
        movq     -56(%r14), %rcx
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        addq    %rcx, %rcx
        movq     -48(%r14), %r15
        vpaddq  %ymm5, %ymm0, %ymm0
        addq    %r15, %r15
        vmovdqu %ymm0, 864(%rdi)
        mulxq   %rdx, %r8, %r11
        vmovdqu %ymm1, 896(%rdi)
        mulxq   %rcx, %r9, %r12
        vmovdqu %ymm2, 928(%rdi)
        mulxq   %r15, %r10, %r13
        vpsllq  $3, %ymm0, %ymm3
        movq    %r15, %rdx
        vpsllq  $3, %ymm1, %ymm4
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        vpsllq  $3, %ymm2, %ymm5
        adcq    %rbx, %r11
        vmovdqu %ymm3, 3008(%rdi)
        mulxq    -48(%r14), %rax, %rbx
        vmovdqu %ymm4, 3040(%rdi)
        addq    %rax, %r9
        vmovdqu %ymm5, 3072(%rdi)
        adcq    %rbx, %r12
        vpaddq  %ymm4, %ymm3, %ymm6
        movq     -56(%r14), %rdx
        vmovdqu %ymm6, 3104(%rdi)
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        vpaddq  %ymm5, %ymm3, %ymm6
        adcq    %rbx, %r13
        vmovdqu %ymm6, 3136(%rdi)
        movq    %r8,  -64(%rsi)
        vpaddq  %ymm5, %ymm4, %ymm6
        movq    %r11,  -32(%rsi)
        vmovdqu %ymm6, 3168(%rdi)
        movq    %r9,  -56(%rsi)
        vmovdqu 288(%rdi), %ymm0
        movq    %r12,  -24(%rsi)
        vmovdqu 320(%rdi), %ymm1
        movq    %r10,  -48(%rsi)
        vmovdqu 352(%rdi), %ymm2
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        vpsllq  $1, %ymm0, %ymm0
        movq     -24(%r14), %rcx
        vpsllq  $1, %ymm1, %ymm1
        addq    %rcx, %rcx
        vpsllq  $1, %ymm2, %ymm2
        movq     -16(%r14), %r15
        vpaddq  192(%rdi), %ymm0, %ymm0
        addq    %r15, %r15
        vpaddq  224(%rdi), %ymm1, %ymm1
        mulxq   %rdx, %r8, %r11
        vpaddq  256(%rdi), %ymm2, %ymm2
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vpsubq  (%rdi), %ymm0, %ymm0
        movq    %r15, %rdx
        vpsubq  32(%rdi), %ymm1, %ymm1
        mulxq   %rcx, %rax, %rbx
        vpsubq  64(%rdi), %ymm2, %ymm2
        addq    %rax, %r8
        vpaddq  5952(%rdi), %ymm0, %ymm0
        adcq    %rbx, %r11
        vpaddq  5984(%rdi), %ymm1, %ymm1
        mulxq    -16(%r14), %rax, %rbx
        vpaddq  6016(%rdi), %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsrlq  $58, %ymm0, %ymm3
        movq     -24(%r14), %rdx
        vpand   5888(%rdi), %ymm0, %ymm0
        mulxq   %rdx, %rax, %rbx
        vpsrlq  $58, %ymm1, %ymm4
        addq    %rax, %r10
        vpand   5888(%rdi), %ymm1, %ymm1
        adcq    %rbx, %r13
        vpsrlq  $58, %ymm2, %ymm5
        movq    %r8,  0(%rsi)
        vpand   5888(%rdi), %ymm2, %ymm2
        movq    %r11,  32(%rsi)
        movq    %r9,  8(%rsi)
        vpaddq  %ymm3, %ymm1, %ymm1
        movq    %r12,  40(%rsi)
        vpaddq  %ymm4, %ymm2, %ymm2
        movq    %r10,  16(%rsi)
        vpermq  $0xd2, %ymm5, %ymm5
        movq    %r13,  48(%rsi)
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        movq     0(%r14), %rdx
        vpaddq  %ymm5, %ymm0, %ymm0
        movq     8(%r14), %rcx
        vmovdqu %ymm0, 960(%rdi)
        addq    %rcx, %rcx
        vmovdqu %ymm1, 992(%rdi)
        movq     16(%r14), %r15
        addq    %r15, %r15
        vmovdqu %ymm2, 1024(%rdi)
        mulxq   %rdx, %r8, %r11
        vpsllq  $4, %ymm0, %ymm3
        mulxq   %rcx, %r9, %r12
        vpsllq  $4, %ymm1, %ymm4
        mulxq   %r15, %r10, %r13
        vpsllq  $4, %ymm2, %ymm5
        movq    %r15, %rdx
        vmovdqu %ymm3, 3200(%rdi)
        mulxq   %rcx, %rax, %rbx
        vmovdqu %ymm4, 3232(%rdi)
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu %ymm5, 3264(%rdi)
        mulxq    16(%r14), %rax, %rbx
        vpaddq  %ymm4, %ymm3, %ymm6
        addq    %rax, %r9
        vmovdqu %ymm6, 3296(%rdi)
        adcq    %rbx, %r12
        vpaddq  %ymm5, %ymm3, %ymm6
        movq     8(%r14), %rdx
        vmovdqu %ymm6, 3328(%rdi)
        mulxq   %rdx, %rax, %rbx
        vpaddq  %ymm5, %ymm4, %ymm6
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqu %ymm6, 3360(%rdi)
        movq    %r8,  64(%rsi)
        vmovdqu 384(%rdi), %ymm3
        movq    %r11,  96(%rsi)
        vpsllq  $4, %ymm3, %ymm3
        movq    %r9,  72(%rsi)
        vmovdqu 416(%rdi), %ymm4
        movq    %r12,  104(%rsi)
        vpsllq  $4, %ymm4, %ymm4
        movq    %r10,  80(%rsi)
        vmovdqu 448(%rdi), %ymm5
        movq    %r13,  112(%rsi)
        vpsllq  $4, %ymm5, %ymm5
        addq    $256, %rsi
        movq     32(%r14), %rdx
        vmovdqu %ymm3, 3392(%rdi)
        movq     40(%r14), %rcx
        vmovdqu %ymm4, 3424(%rdi)
        addq    %rcx, %rcx
        vmovdqu %ymm5, 3456(%rdi)
        movq     48(%r14), %r15
        vpaddq  %ymm4, %ymm3, %ymm6
        addq    %r15, %r15
        vmovdqu %ymm6, 3488(%rdi)
        mulxq   %rdx, %r8, %r11
        vpaddq  %ymm5, %ymm3, %ymm6
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vmovdqu %ymm6, 3520(%rdi)
        movq    %r15, %rdx
        vpaddq  %ymm5, %ymm4, %ymm6
        mulxq   %rcx, %rax, %rbx
        vmovdqu %ymm6, 3552(%rdi)
        addq    %rax, %r8
        vmovdqu 96(%rdi), %ymm0
        adcq    %rbx, %r11
        vmovdqu 128(%rdi), %ymm1
        mulxq    48(%r14), %rax, %rbx
        vmovdqu 160(%rdi), %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsubq  192(%rdi), %ymm0, %ymm0
        movq     40(%r14), %rdx
        vpsubq  224(%rdi), %ymm1, %ymm1
        mulxq   %rdx, %rax, %rbx
        vpsubq  256(%rdi), %ymm2, %ymm2
        addq    %rax, %r10
        vpaddq  5952(%rdi), %ymm0, %ymm0
        adcq    %rbx, %r13
        vpaddq  5984(%rdi), %ymm1, %ymm1
        movq    %r8,  -128(%rsi)
        vpaddq  6016(%rdi), %ymm2, %ymm2
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        vpsrlq  $58, %ymm0, %ymm3
        movq    %r12,  -88(%rsi)
        vpand   5888(%rdi), %ymm0, %ymm0
        movq    %r10,  -112(%rsi)
        vpsrlq  $58, %ymm1, %ymm4
        movq    %r13,  -80(%rsi)
        vpand   5888(%rdi), %ymm1, %ymm1
        movq     64(%r14), %rdx
        vpsrlq  $58, %ymm2, %ymm5
        movq     72(%r14), %rcx
        vpand   5888(%rdi), %ymm2, %ymm2
        addq    %rcx, %rcx
        vpaddq  %ymm3, %ymm1, %ymm1
        movq     80(%r14), %r15
        addq    %r15, %r15
        vpaddq  %ymm4, %ymm2, %ymm2
        mulxq   %rdx, %r8, %r11
        vpermq  $0xd2, %ymm5, %ymm5
        mulxq   %rcx, %r9, %r12
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        mulxq   %r15, %r10, %r13
        vpaddq  %ymm5, %ymm0, %ymm0
        movq    %r15, %rdx
        vmovdqu %ymm0, 1056(%rdi)
        mulxq   %rcx, %rax, %rbx
        vmovdqu %ymm1, 1088(%rdi)
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu %ymm2, 1120(%rdi)
        mulxq    80(%r14), %rax, %rbx
        vpsllq  $3, %ymm0, %ymm3
        addq    %rax, %r9
        vpsllq  $3, %ymm1, %ymm4
        adcq    %rbx, %r12
        vpsllq  $3, %ymm2, %ymm5
        movq     72(%r14), %rdx
        vmovdqu %ymm3, 3584(%rdi)
        mulxq   %rdx, %rax, %rbx
        vmovdqu %ymm4, 3616(%rdi)
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqu %ymm5, 3648(%rdi)
        movq    %r8,  -64(%rsi)
        vpaddq  %ymm4, %ymm3, %ymm6
        movq    %r11,  -32(%rsi)
        vmovdqu %ymm6, 3680(%rdi)
        movq    %r9,  -56(%rsi)
        vpaddq  %ymm5, %ymm3, %ymm6
        movq    %r12,  -24(%rsi)
        vmovdqu %ymm6, 3712(%rdi)
        movq    %r10,  -48(%rsi)
        vpaddq  %ymm5, %ymm4, %ymm6
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm6, 3744(%rdi)
        leaq    3104(%rdi), %r14
        leaq    3296(%rdi), %r15
        leaq    4864(%rdi), %rsi
        vmovdqu 4352(%rdi), %ymm6
        movq     -96(%r14), %rdx
        mulxq    -96(%r15), %r8, %r11
        mulxq    -88(%r15), %r9, %r12
        vpsrlq  $6, %ymm6, %ymm6
        mulxq    -80(%r15), %r10, %r13
        movq     -88(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        vmovdqu 4416(%rdi), %ymm7
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsrlq  $6, %ymm7, %ymm7
        mulxq    -88(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqu 4480(%rdi), %ymm8
        addq    %rdx, %rdx
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsrlq  $6, %ymm8, %ymm8
        adcq    %rbx, %r11
        movq     -80(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        vmovdqu 4544(%rdi), %ymm9
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsrlq  $6, %ymm9, %ymm9
        addq    %rdx, %rdx
        mulxq    -88(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu 4608(%rdi), %ymm10
        adcq    %rbx, %r11
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsrlq  $6, %ymm10, %ymm10
        adcq    %rbx, %r12
        movq    %r8,  -128(%rsi)
        vmovdqu 4672(%rdi), %ymm11
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        vpsrlq  $6, %ymm11, %ymm11
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        movq     -64(%r14), %rdx
        vpsubq  %ymm6, %ymm10, %ymm2
        mulxq    -64(%r15), %r8, %r11
        mulxq    -56(%r15), %r9, %r12
        mulxq    -48(%r15), %r10, %r13
        vpsubq  %ymm8, %ymm2, %ymm2
        movq     -56(%r14), %rdx
        mulxq    -64(%r15), %rax, %rbx
        vpaddq  %ymm7, %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        mulxq    -56(%r15), %rax, %rbx
        vpaddq  4576(%rdi), %ymm2, %ymm2
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsubq  4384(%rdi), %ymm2, %ymm2
        mulxq    -48(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsubq  4448(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r11
        movq     -48(%r14), %rdx
        mulxq    -64(%r15), %rax, %rbx
        vmovdqu 4512(%rdi), %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq    -56(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        mulxq    -48(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  %ymm3, %ymm2, %ymm2
        adcq    %rbx, %r12
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vpsubq  %ymm6, %ymm9, %ymm1
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vpsubq  %ymm7, %ymm1, %ymm1
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        mulxq    -32(%r15), %r8, %r11
        vpaddq  4384(%rdi), %ymm1, %ymm1
        mulxq    -24(%r15), %r9, %r12
        mulxq    -16(%r15), %r10, %r13
        vpaddq  4704(%rdi), %ymm8, %ymm3
        movq     -24(%r14), %rdx
        mulxq    -32(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsubq  4448(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r12
        mulxq    -24(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsubq  4512(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq    -16(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        movq     -16(%r14), %rdx
        mulxq    -32(%r15), %rax, %rbx
        addq    %rax, %r10
        vpaddq  %ymm3, %ymm1, %ymm1
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    -24(%r15), %rax, %rbx
        vpsubq  %ymm7, %ymm11, %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsubq  %ymm8, %ymm3, %ymm3
        mulxq    -16(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  4640(%rdi), %ymm3, %ymm3
        movq    %r8,  0(%rsi)
        movq    %r11,  32(%rsi)
        movq    %r9,  8(%rsi)
        vpsubq  4384(%rdi), %ymm3, %ymm3
        movq    %r12,  40(%rsi)
        movq    %r10,  16(%rsi)
        vpsubq  4512(%rdi), %ymm3, %ymm3
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        mulxq    0(%r15), %r8, %r11
        vpaddq  4448(%rdi), %ymm3, %ymm3
        mulxq    8(%r15), %r9, %r12
        mulxq    16(%r15), %r10, %r13
        movq     8(%r14), %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq    0(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        mulxq    8(%r15), %rax, %rbx
        addq    %rax, %r10
        vpaddq  %ymm3, %ymm6, %ymm0
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    16(%r15), %rax, %rbx
        vpaddq  6048(%rdi), %ymm0, %ymm0
        addq    %rax, %r8
        adcq    %rbx, %r11
        movq     16(%r14), %rdx
        vpaddq  6080(%rdi), %ymm1, %ymm1
        mulxq    0(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  6112(%rdi), %ymm2, %ymm2
        addq    %rdx, %rdx
        mulxq    8(%r15), %rax, %rbx
        vpsrlq  $58, %ymm0, %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    16(%r15), %rax, %rbx
        vpand   5888(%rdi), %ymm0, %ymm0
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq    %r8,  64(%rsi)
        vpsrlq  $58, %ymm1, %ymm4
        movq    %r11,  96(%rsi)
        movq    %r9,  72(%rsi)
        vpand   5888(%rdi), %ymm1, %ymm1
        movq    %r12,  104(%rsi)
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vpsrlq  $58, %ymm2, %ymm5
        addq    $256, %rsi
        movq     32(%r14), %rdx
        mulxq    32(%r15), %r8, %r11
        vpand   5888(%rdi), %ymm2, %ymm2
        mulxq    40(%r15), %r9, %r12
        mulxq    48(%r15), %r10, %r13
        movq     40(%r14), %rdx
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq    32(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  %ymm4, %ymm2, %ymm2
        adcq    %rbx, %r12
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r10
        vpermq  $0xd2, %ymm5, %ymm5
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    48(%r15), %rax, %rbx
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  %ymm5, %ymm0, %ymm0
        movq     48(%r14), %rdx
        mulxq    32(%r15), %rax, %rbx
        addq    %rax, %r10
        vmovdqu %ymm0, 1152(%rdi)
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    40(%r15), %rax, %rbx
        vmovdqu %ymm1, 1184(%rdi)
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    48(%r15), %rax, %rbx
        vmovdqu %ymm2, 1216(%rdi)
        addq    %rax, %r9
        adcq    %rbx, %r12
        vmovdqu 480(%rdi), %ymm3
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        vpsllq  $3, %ymm3, %ymm3
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vmovdqu 512(%rdi), %ymm4
        movq     64(%r14), %rdx
        mulxq    64(%r15), %r8, %r11
        mulxq    72(%r15), %r9, %r12
        vpsllq  $3, %ymm4, %ymm4
        mulxq    80(%r15), %r10, %r13
        movq     72(%r14), %rdx
        vmovdqu 544(%rdi), %ymm5
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsllq  $3, %ymm5, %ymm5
        mulxq    72(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqu %ymm3, 3776(%rdi)
        addq    %rdx, %rdx
        mulxq    80(%r15), %rax, %rbx
        vmovdqu %ymm4, 3808(%rdi)
        addq    %rax, %r8
        adcq    %rbx, %r11
        movq     80(%r14), %rdx
        vmovdqu %ymm5, 3840(%rdi)
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  %ymm4, %ymm3, %ymm6
        addq    %rdx, %rdx
        mulxq    72(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu %ymm6, 3872(%rdi)
        adcq    %rbx, %r11
        mulxq    80(%r15), %rax, %rbx
        vpaddq  %ymm5, %ymm3, %ymm6
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq    %r8,  -64(%rsi)
        vmovdqu %ymm6, 3904(%rdi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vpaddq  %ymm5, %ymm4, %ymm6
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm6, 3936(%rdi)
        leaq    3872(%rdi), %r14
        leaq    3488(%rdi), %r15
        leaq    5248(%rdi), %rsi
        vmovdqu 4736(%rdi), %ymm6
        movq     -96(%r14), %rdx
        mulxq    -96(%r15), %r8, %r11
        vpsrlq  $6, %ymm6, %ymm6
        mulxq    -88(%r15), %r9, %r12
        mulxq    -80(%r15), %r10, %r13
        vmovdqu 4800(%rdi), %ymm7
        movq     -88(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsrlq  $6, %ymm7, %ymm7
        adcq    %rbx, %r12
        mulxq    -88(%r15), %rax, %rbx
        vmovdqu 4864(%rdi), %ymm8
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsrlq  $6, %ymm8, %ymm8
        addq    %rdx, %rdx
        mulxq    -80(%r15), %rax, %rbx
        vmovdqu 4928(%rdi), %ymm9
        addq    %rax, %r8
        adcq    %rbx, %r11
        movq     -80(%r14), %rdx
        vpsrlq  $6, %ymm9, %ymm9
        mulxq    -96(%r15), %rax, %rbx
        addq    %rax, %r10
        vmovdqu 4992(%rdi), %ymm10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsrlq  $6, %ymm10, %ymm10
        mulxq    -88(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu 5056(%rdi), %ymm11
        adcq    %rbx, %r11
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsrlq  $6, %ymm11, %ymm11
        adcq    %rbx, %r12
        movq    %r8,  -128(%rsi)
        vpsubq  %ymm6, %ymm10, %ymm2
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        vpsubq  %ymm8, %ymm2, %ymm2
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        vpaddq  %ymm7, %ymm2, %ymm2
        movq    %r13,  -80(%rsi)
        movq     -64(%r14), %rdx
        mulxq    -64(%r15), %r8, %r11
        vpaddq  4960(%rdi), %ymm2, %ymm2
        mulxq    -56(%r15), %r9, %r12
        mulxq    -48(%r15), %r10, %r13
        vpsubq  4768(%rdi), %ymm2, %ymm2
        movq     -56(%r14), %rdx
        mulxq    -64(%r15), %rax, %rbx
        vpsubq  4832(%rdi), %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        vmovdqu 4896(%rdi), %ymm3
        mulxq    -56(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpermq  $0xd2, %ymm3, %ymm3
        addq    %rdx, %rdx
        mulxq    -48(%r15), %rax, %rbx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  %ymm3, %ymm2, %ymm2
        movq     -48(%r14), %rdx
        mulxq    -64(%r15), %rax, %rbx
        vpsubq  %ymm6, %ymm9, %ymm1
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsubq  %ymm7, %ymm1, %ymm1
        mulxq    -56(%r15), %rax, %rbx
        addq    %rax, %r8
        vpaddq  4768(%rdi), %ymm1, %ymm1
        adcq    %rbx, %r11
        mulxq    -48(%r15), %rax, %rbx
        vpaddq  5088(%rdi), %ymm8, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsubq  4832(%rdi), %ymm3, %ymm3
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        vpsubq  4896(%rdi), %ymm3, %ymm3
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vpermq  $0xd2, %ymm3, %ymm3
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        mulxq    -32(%r15), %r8, %r11
        mulxq    -24(%r15), %r9, %r12
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq    -16(%r15), %r10, %r13
        movq     -24(%r14), %rdx
        mulxq    -32(%r15), %rax, %rbx
        vpsubq  %ymm7, %ymm11, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsubq  %ymm8, %ymm3, %ymm3
        mulxq    -24(%r15), %rax, %rbx
        addq    %rax, %r10
        vpaddq  5024(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsubq  4768(%rdi), %ymm3, %ymm3
        mulxq    -16(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsubq  4896(%rdi), %ymm3, %ymm3
        movq     -16(%r14), %rdx
        mulxq    -32(%r15), %rax, %rbx
        vpaddq  4832(%rdi), %ymm3, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpermq  $0xd2, %ymm3, %ymm3
        addq    %rdx, %rdx
        mulxq    -24(%r15), %rax, %rbx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    -16(%r15), %rax, %rbx
        vpaddq  %ymm3, %ymm6, %ymm0
        addq    %rax, %r9
        adcq    %rbx, %r12
        vmovdqu 96(%rdi), %ymm3
        movq    %r8,  0(%rsi)
        movq    %r11,  32(%rsi)
        vpsllq  $1, %ymm3, %ymm3
        movq    %r9,  8(%rsi)
        movq    %r12,  40(%rsi)
        vpaddq  %ymm3, %ymm0, %ymm0
        movq    %r10,  16(%rsi)
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        vmovdqu 128(%rdi), %ymm3
        mulxq    0(%r15), %r8, %r11
        mulxq    8(%r15), %r9, %r12
        vpsllq  $1, %ymm3, %ymm3
        mulxq    16(%r15), %r10, %r13
        movq     8(%r14), %rdx
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq    0(%r15), %rax, %rbx
        addq    %rax, %r9
        vmovdqu 160(%rdi), %ymm3
        adcq    %rbx, %r12
        mulxq    8(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsllq  $1, %ymm3, %ymm3
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpaddq  %ymm3, %ymm2, %ymm2
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu 1152(%rdi), %ymm3
        adcq    %rbx, %r11
        movq     16(%r14), %rdx
        vpsllq  $1, %ymm3, %ymm3
        mulxq    0(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  %ymm3, %ymm0, %ymm0
        addq    %rdx, %rdx
        mulxq    8(%r15), %rax, %rbx
        vmovdqu 1184(%rdi), %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsllq  $1, %ymm3, %ymm3
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  %ymm3, %ymm1, %ymm1
        adcq    %rbx, %r12
        movq    %r8,  64(%rsi)
        movq    %r11,  96(%rsi)
        vmovdqu 1216(%rdi), %ymm3
        movq    %r9,  72(%rsi)
        movq    %r12,  104(%rsi)
        vpsllq  $1, %ymm3, %ymm3
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vpaddq  %ymm3, %ymm2, %ymm2
        addq    $256, %rsi
        movq     32(%r14), %rdx
        vpaddq  6048(%rdi), %ymm0, %ymm0
        mulxq    32(%r15), %r8, %r11
        mulxq    40(%r15), %r9, %r12
        mulxq    48(%r15), %r10, %r13
        vpaddq  6080(%rdi), %ymm1, %ymm1
        movq     40(%r14), %rdx
        mulxq    32(%r15), %rax, %rbx
        vpaddq  6112(%rdi), %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsrlq  $58, %ymm0, %ymm3
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r10
        vpand   5888(%rdi), %ymm0, %ymm0
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    48(%r15), %rax, %rbx
        vpsrlq  $58, %ymm1, %ymm4
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpand   5888(%rdi), %ymm1, %ymm1
        movq     48(%r14), %rdx
        mulxq    32(%r15), %rax, %rbx
        vpsrlq  $58, %ymm2, %ymm5
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpand   5888(%rdi), %ymm2, %ymm2
        addq    %rdx, %rdx
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r8
        vpaddq  %ymm3, %ymm1, %ymm1
        adcq    %rbx, %r11
        mulxq    48(%r15), %rax, %rbx
        vpaddq  %ymm4, %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpermq  $0xd2, %ymm5, %ymm5
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        vpaddq  %ymm5, %ymm0, %ymm0
        movq    %r13,  -80(%rsi)
        movq     64(%r14), %rdx
        vmovdqu %ymm0, 384(%rdi)
        mulxq    64(%r15), %r8, %r11
        mulxq    72(%r15), %r9, %r12
        vmovdqu %ymm1, 416(%rdi)
        mulxq    80(%r15), %r10, %r13
        movq     72(%r14), %rdx
        vmovdqu %ymm2, 448(%rdi)
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsllq  $3, %ymm0, %ymm3
        mulxq    72(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsllq  $3, %ymm1, %ymm4
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsllq  $3, %ymm2, %ymm5
        mulxq    80(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu %ymm3, 3968(%rdi)
        adcq    %rbx, %r11
        movq     80(%r14), %rdx
        mulxq    64(%r15), %rax, %rbx
        vmovdqu %ymm4, 4000(%rdi)
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqu %ymm5, 4032(%rdi)
        addq    %rdx, %rdx
        mulxq    72(%r15), %rax, %rbx
        vpaddq  %ymm4, %ymm3, %ymm6
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu %ymm6, 4064(%rdi)
        mulxq    80(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  %ymm5, %ymm3, %ymm6
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vmovdqu %ymm6, 4096(%rdi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vpaddq  %ymm5, %ymm4, %ymm6
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm6, 4128(%rdi)
        leaq    4064(%rdi), %r14
        leaq    5632(%rdi), %rsi
        vmovdqu 384(%rdi), %ymm0
        movq     -96(%r14), %rdx
        movq     -88(%r14), %rcx
        vmovdqu 416(%rdi), %ymm1
        addq    %rcx, %rcx
        vmovdqu 448(%rdi), %ymm2
        movq     -80(%r14), %r15
        addq    %r15, %r15
        vpaddq  (%rdi), %ymm0, %ymm0
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpaddq  32(%rdi), %ymm1, %ymm1
        mulxq   %r15, %r10, %r13
        vpaddq  64(%rdi), %ymm2, %ymm2
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vpaddq  6144(%rdi), %ymm0, %ymm0
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  6176(%rdi), %ymm1, %ymm1
        mulxq    -80(%r14), %rax, %rbx
        vpaddq  6208(%rdi), %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsrlq  $58, %ymm0, %ymm3
        movq     -88(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpand   5888(%rdi), %ymm0, %ymm0
        addq    %rax, %r10
        vpsrlq  $58, %ymm1, %ymm4
        adcq    %rbx, %r13
        movq    %r8,  -128(%rsi)
        vpand   5888(%rdi), %ymm1, %ymm1
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        vpsrlq  $58, %ymm2, %ymm5
        movq    %r12,  -88(%rsi)
        vpand   5888(%rdi), %ymm2, %ymm2
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vpaddq  %ymm3, %ymm1, %ymm1
        movq     -64(%r14), %rdx
        movq     -56(%r14), %rcx
        vpaddq  %ymm4, %ymm2, %ymm2
        addq    %rcx, %rcx
        vpermq  $0xd2, %ymm5, %ymm5
        movq     -48(%r14), %r15
        addq    %r15, %r15
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpaddq  %ymm5, %ymm0, %ymm0
        mulxq   %r15, %r10, %r13
        vmovdqu %ymm0, 1248(%rdi)
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vmovdqu %ymm1, 1280(%rdi)
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu %ymm2, 1312(%rdi)
        mulxq    -48(%r14), %rax, %rbx
        vpsllq  $3, %ymm0, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsllq  $3, %ymm1, %ymm4
        movq     -56(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpsllq  $3, %ymm2, %ymm5
        addq    %rax, %r10
        vmovdqu %ymm3, 4160(%rdi)
        adcq    %rbx, %r13
        movq    %r8,  -64(%rsi)
        vmovdqu %ymm4, 4192(%rdi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        vmovdqu %ymm5, 4224(%rdi)
        movq    %r12,  -24(%rsi)
        vpaddq  %ymm4, %ymm3, %ymm6
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm6, 4256(%rdi)
        movq     -32(%r14), %rdx
        movq     -24(%r14), %rcx
        vpaddq  %ymm5, %ymm3, %ymm6
        addq    %rcx, %rcx
        vmovdqu %ymm6, 4288(%rdi)
        movq     -16(%r14), %r15
        addq    %r15, %r15
        vpaddq  %ymm5, %ymm4, %ymm6
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vmovdqu %ymm6, 4320(%rdi)
        mulxq   %r15, %r10, %r13
        vmovdqu 5120(%rdi), %ymm6
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vpsrlq  $6, %ymm6, %ymm6
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 5184(%rdi), %ymm7
        mulxq    -16(%r14), %rax, %rbx
        vpsrlq  $6, %ymm7, %ymm7
        addq    %rax, %r9
        adcq    %rbx, %r12
        vmovdqu 5248(%rdi), %ymm8
        movq     -24(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpsrlq  $6, %ymm8, %ymm8
        addq    %rax, %r10
        vmovdqu 5312(%rdi), %ymm9
        adcq    %rbx, %r13
        movq    %r8,  0(%rsi)
        vpsrlq  $6, %ymm9, %ymm9
        movq    %r11,  32(%rsi)
        movq    %r9,  8(%rsi)
        vmovdqu 5376(%rdi), %ymm10
        movq    %r12,  40(%rsi)
        vpsrlq  $6, %ymm10, %ymm10
        movq    %r10,  16(%rsi)
        movq    %r13,  48(%rsi)
        vmovdqu 5440(%rdi), %ymm11
        movq     0(%r14), %rdx
        movq     8(%r14), %rcx
        vpsrlq  $6, %ymm11, %ymm11
        addq    %rcx, %rcx
        vpsubq  %ymm6, %ymm10, %ymm2
        movq     16(%r14), %r15
        addq    %r15, %r15
        vpsubq  %ymm8, %ymm2, %ymm2
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpaddq  %ymm7, %ymm2, %ymm2
        mulxq   %r15, %r10, %r13
        vpaddq  5344(%rdi), %ymm2, %ymm2
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vpsubq  5152(%rdi), %ymm2, %ymm2
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsubq  5216(%rdi), %ymm2, %ymm2
        mulxq    16(%r14), %rax, %rbx
        vmovdqu 5280(%rdi), %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpermq  $0xd2, %ymm3, %ymm3
        movq     8(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %rax, %r10
        vpaddq  %ymm3, %ymm2, %ymm2
        adcq    %rbx, %r13
        movq    %r8,  64(%rsi)
        vpsubq  %ymm6, %ymm9, %ymm1
        movq    %r11,  96(%rsi)
        movq    %r9,  72(%rsi)
        vpsubq  %ymm7, %ymm1, %ymm1
        movq    %r12,  104(%rsi)
        vpaddq  5152(%rdi), %ymm1, %ymm1
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vpaddq  5472(%rdi), %ymm8, %ymm3
        addq    $256, %rsi
        movq     32(%r14), %rdx
        vpsubq  5216(%rdi), %ymm3, %ymm3
        movq     40(%r14), %rcx
        vpsubq  5280(%rdi), %ymm3, %ymm3
        addq    %rcx, %rcx
        movq     48(%r14), %r15
        vpermq  $0xd2, %ymm3, %ymm3
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        mulxq   %rcx, %r9, %r12
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        vpsubq  %ymm7, %ymm11, %ymm3
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        vpsubq  %ymm8, %ymm3, %ymm3
        adcq    %rbx, %r11
        vpaddq  5408(%rdi), %ymm3, %ymm3
        mulxq    48(%r14), %rax, %rbx
        addq    %rax, %r9
        vpsubq  5152(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r12
        movq     40(%r14), %rdx
        vpsubq  5280(%rdi), %ymm3, %ymm3
        mulxq   %rdx, %rax, %rbx
        vpaddq  5216(%rdi), %ymm3, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpermq  $0xd2, %ymm3, %ymm3
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        movq    %r9,  -120(%rsi)
        vpaddq  %ymm3, %ymm6, %ymm0
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        vpaddq  6048(%rdi), %ymm0, %ymm0
        movq    %r13,  -80(%rsi)
        movq     64(%r14), %rdx
        vpaddq  6080(%rdi), %ymm1, %ymm1
        movq     72(%r14), %rcx
        vpaddq  6112(%rdi), %ymm2, %ymm2
        addq    %rcx, %rcx
        movq     80(%r14), %r15
        vpsrlq  $58, %ymm0, %ymm3
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        vpand   5888(%rdi), %ymm0, %ymm0
        mulxq   %rcx, %r9, %r12
        vpsrlq  $58, %ymm1, %ymm4
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        vpand   5888(%rdi), %ymm1, %ymm1
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        vpsrlq  $58, %ymm2, %ymm5
        adcq    %rbx, %r11
        vpand   5888(%rdi), %ymm2, %ymm2
        mulxq    80(%r14), %rax, %rbx
        addq    %rax, %r9
        vpaddq  %ymm3, %ymm1, %ymm1
        adcq    %rbx, %r12
        movq     72(%r14), %rdx
        vpaddq  %ymm4, %ymm2, %ymm2
        mulxq   %rdx, %rax, %rbx
        vpermq  $0xd2, %ymm5, %ymm5
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vpaddq  %ymm5, %ymm0, %ymm0
        movq    %r9,  -56(%rsi)
        vmovdqu %ymm0, 480(%rdi)
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vmovdqu %ymm1, 512(%rdi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm2, 544(%rdi)
        leaq    4256(%rdi), %r14
        leaq    4480(%rdi), %rsi
        movq     -96(%r14), %rdx
        vmovdqu 5504(%rdi), %ymm6
        movq     -88(%r14), %rcx
        addq    %rcx, %rcx
        movq     -80(%r14), %r15
        vpsrlq  $6, %ymm6, %ymm6
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vmovdqu 5568(%rdi), %ymm7
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        vpsrlq  $6, %ymm7, %ymm7
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 5632(%rdi), %ymm8
        mulxq    -80(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsrlq  $6, %ymm8, %ymm8
        movq     -88(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vmovdqu 5696(%rdi), %ymm9
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  -128(%rsi)
        vpsrlq  $6, %ymm9, %ymm9
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        vmovdqu 5760(%rdi), %ymm10
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vpsrlq  $6, %ymm10, %ymm10
        movq     -64(%r14), %rdx
        movq     -56(%r14), %rcx
        addq    %rcx, %rcx
        vmovdqu 5824(%rdi), %ymm11
        movq     -48(%r14), %r15
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        vpsrlq  $6, %ymm11, %ymm11
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vpsubq  %ymm6, %ymm10, %ymm2
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        vpsubq  %ymm8, %ymm2, %ymm2
        adcq    %rbx, %r11
        mulxq    -48(%r14), %rax, %rbx
        addq    %rax, %r9
        vpaddq  %ymm7, %ymm2, %ymm2
        adcq    %rbx, %r12
        movq     -56(%r14), %rdx
        vpaddq  5728(%rdi), %ymm2, %ymm2
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsubq  5536(%rdi), %ymm2, %ymm2
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        vpsubq  5600(%rdi), %ymm2, %ymm2
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vmovdqu 5664(%rdi), %ymm3
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        movq     -24(%r14), %rcx
        vpermq  $0xd2, %ymm3, %ymm3
        addq    %rcx, %rcx
        movq     -16(%r14), %r15
        addq    %r15, %r15
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vpaddq  %ymm3, %ymm2, %ymm2
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vpsubq  %ymm6, %ymm9, %ymm1
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    -16(%r14), %rax, %rbx
        vpsubq  %ymm7, %ymm1, %ymm1
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     -24(%r14), %rdx
        vpaddq  5536(%rdi), %ymm1, %ymm1
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        vpaddq  5856(%rdi), %ymm8, %ymm3
        adcq    %rbx, %r13
        movq    %r8,  0(%rsi)
        movq    %r11,  32(%rsi)
        vpsubq  5600(%rdi), %ymm3, %ymm3
        movq    %r9,  8(%rsi)
        movq    %r12,  40(%rsi)
        movq    %r10,  16(%rsi)
        vpsubq  5664(%rdi), %ymm3, %ymm3
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        movq     8(%r14), %rcx
        addq    %rcx, %rcx
        movq     16(%r14), %r15
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        vpsubq  %ymm7, %ymm11, %ymm3
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsubq  %ymm8, %ymm3, %ymm3
        mulxq    16(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  5792(%rdi), %ymm3, %ymm3
        movq     8(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpsubq  5536(%rdi), %ymm3, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  64(%rsi)
        vpsubq  5664(%rdi), %ymm3, %ymm3
        movq    %r11,  96(%rsi)
        movq    %r9,  72(%rsi)
        movq    %r12,  104(%rsi)
        vpaddq  5600(%rdi), %ymm3, %ymm3
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vpermq  $0xd2, %ymm3, %ymm3
        addq    $256, %rsi
        movq     32(%r14), %rdx
        movq     40(%r14), %rcx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %rcx, %rcx
        movq     48(%r14), %r15
        addq    %r15, %r15
        vpaddq  %ymm3, %ymm6, %ymm0
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vpaddq  6048(%rdi), %ymm0, %ymm0
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vpaddq  6080(%rdi), %ymm1, %ymm1
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    48(%r14), %rax, %rbx
        vpaddq  6112(%rdi), %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     40(%r14), %rdx
        vpsrlq  $58, %ymm0, %ymm3
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        vpand   5888(%rdi), %ymm0, %ymm0
        adcq    %rbx, %r13
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vpsrlq  $58, %ymm1, %ymm4
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        vpand   5888(%rdi), %ymm1, %ymm1
        movq    %r13,  -80(%rsi)
        movq     64(%r14), %rdx
        vpsrlq  $58, %ymm2, %ymm5
        movq     72(%r14), %rcx
        addq    %rcx, %rcx
        movq     80(%r14), %r15
        vpand   5888(%rdi), %ymm2, %ymm2
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        vpaddq  %ymm4, %ymm2, %ymm2
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpermq  $0xd2, %ymm5, %ymm5
        mulxq    80(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        movq     72(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpaddq  %ymm5, %ymm0, %ymm0
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  -64(%rsi)
        vmovdqu %ymm0, 288(%rdi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vmovdqu %ymm1, 320(%rdi)
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm2, 352(%rdi)
        vmovdqu 4352(%rdi), %ymm6
        vpsrlq  $6, %ymm6, %ymm6
        vmovdqu 4416(%rdi), %ymm7
        vpsrlq  $6, %ymm7, %ymm7
        vmovdqu 4480(%rdi), %ymm8
        vpsrlq  $6, %ymm8, %ymm8
        vmovdqu 4544(%rdi), %ymm9
        vpsrlq  $6, %ymm9, %ymm9
        vmovdqu 4608(%rdi), %ymm10
        vpsrlq  $6, %ymm10, %ymm10
        vmovdqu 4672(%rdi), %ymm11
        vpsrlq  $6, %ymm11, %ymm11
        vpsubq  %ymm6, %ymm10, %ymm2
        vpsubq  %ymm8, %ymm2, %ymm2
        vpaddq  %ymm7, %ymm2, %ymm2
        vpaddq  4576(%rdi), %ymm2, %ymm2
        vpsubq  4384(%rdi), %ymm2, %ymm2
        vpsubq  4448(%rdi), %ymm2, %ymm2
        vmovdqu 4512(%rdi), %ymm3
        vpermq  $0xd2, %ymm3, %ymm3
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        vpaddq  %ymm3, %ymm2, %ymm2
        vpsubq  %ymm6, %ymm9, %ymm1
        vpsubq  %ymm7, %ymm1, %ymm1
        vpaddq  4384(%rdi), %ymm1, %ymm1
        vpaddq  4704(%rdi), %ymm8, %ymm3
        vpsubq  4448(%rdi), %ymm3, %ymm3
        vpsubq  4512(%rdi), %ymm3, %ymm3
        vpermq  $0xd2, %ymm3, %ymm3
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        vpaddq  %ymm3, %ymm1, %ymm1
        vpsubq  %ymm7, %ymm11, %ymm3
        vpsubq  %ymm8, %ymm3, %ymm3
        vpaddq  4640(%rdi), %ymm3, %ymm3
        vpsubq  4384(%rdi), %ymm3, %ymm3
        vpsubq  4512(%rdi), %ymm3, %ymm3
        vpaddq  4448(%rdi), %ymm3, %ymm3
        vpermq  $0xd2, %ymm3, %ymm3
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        vpaddq  %ymm3, %ymm6, %ymm0
        vmovdqu 1152(%rdi), %ymm3
        vpsllq  $1, %ymm3, %ymm3
        vpsubq  %ymm3, %ymm0, %ymm0
        vmovdqu 1184(%rdi), %ymm3
        vpsllq  $1, %ymm3, %ymm3
        vpsubq  %ymm3, %ymm1, %ymm1
        vmovdqu 1216(%rdi), %ymm3
        vpsllq  $1, %ymm3, %ymm3
        vpsubq  %ymm3, %ymm2, %ymm2
        vpsubq  96(%rdi), %ymm0, %ymm0
        vpsubq  128(%rdi), %ymm1, %ymm1
        vpsubq  160(%rdi), %ymm2, %ymm2
        vpsubq  288(%rdi), %ymm0, %ymm0
        vpsubq  320(%rdi), %ymm1, %ymm1
        vpsubq  352(%rdi), %ymm2, %ymm2
        vpaddq  6240(%rdi), %ymm0, %ymm0
        vpaddq  6272(%rdi), %ymm1, %ymm1
        vpaddq  6304(%rdi), %ymm2, %ymm2
        vpsrlq  $58, %ymm0, %ymm3
        vpand   5888(%rdi), %ymm0, %ymm0
        vpsrlq  $58, %ymm1, %ymm4
        vpand   5888(%rdi), %ymm1, %ymm1
        vpsrlq  $58, %ymm2, %ymm5
        vpand   5888(%rdi), %ymm2, %ymm2
        vpaddq  %ymm3, %ymm1, %ymm1
        vpaddq  %ymm4, %ymm2, %ymm2
        vpermq  $0xd2, %ymm5, %ymm5
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        vpaddq  %ymm5, %ymm0, %ymm0
        vmovdqu %ymm0, (%rdi)
        vmovdqu %ymm1, 32(%rdi)
        vmovdqu %ymm2, 64(%rdi)
        vpsllq  $3, %ymm0, %ymm3
        vpsllq  $3, %ymm1, %ymm4
        vpsllq  $3, %ymm2, %ymm5
        vmovdqu %ymm3, 2816(%rdi)
        vmovdqu %ymm4, 2848(%rdi)
        vmovdqu %ymm5, 2880(%rdi)
        vpaddq  %ymm4, %ymm3, %ymm6
        vmovdqu %ymm6, 2912(%rdi)
        vpaddq  %ymm5, %ymm3, %ymm6
        vmovdqu %ymm6, 2944(%rdi)
        vpaddq  %ymm5, %ymm4, %ymm6
        vmovdqu %ymm6, 2976(%rdi)
        leaq    2912(%rdi), %r14
        leaq    4864(%rdi), %rsi
        movq     -96(%r14), %rdx
        movq     -88(%r14), %rcx
        addq    %rcx, %rcx
        vmovdqu 288(%rdi), %ymm0
        movq     -80(%r14), %r15
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vmovdqu 320(%rdi), %ymm1
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 352(%rdi), %ymm2
        mulxq    -80(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     -88(%r14), %rdx
        vpsllq  $3, %ymm0, %ymm0
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  -128(%rsi)
        vpsllq  $3, %ymm1, %ymm1
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vpsllq  $3, %ymm2, %ymm2
        movq     -64(%r14), %rdx
        movq     -56(%r14), %rcx
        addq    %rcx, %rcx
        movq     -48(%r14), %r15
        vpaddq  6144(%rdi), %ymm0, %ymm0
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vpaddq  6176(%rdi), %ymm1, %ymm1
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    -48(%r14), %rax, %rbx
        vpaddq  6208(%rdi), %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     -56(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpsrlq  $58, %ymm0, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        vpand   5888(%rdi), %ymm0, %ymm0
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        vpsrlq  $58, %ymm1, %ymm4
        movq     -24(%r14), %rcx
        addq    %rcx, %rcx
        movq     -16(%r14), %r15
        addq    %r15, %r15
        vpand   5888(%rdi), %ymm1, %ymm1
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vpsrlq  $58, %ymm2, %ymm5
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    -16(%r14), %rax, %rbx
        addq    %rax, %r9
        vpand   5888(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r12
        movq     -24(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        vpaddq  %ymm3, %ymm1, %ymm1
        adcq    %rbx, %r13
        movq    %r8,  0(%rsi)
        movq    %r11,  32(%rsi)
        movq    %r9,  8(%rsi)
        movq    %r12,  40(%rsi)
        vpaddq  %ymm4, %ymm2, %ymm2
        movq    %r10,  16(%rsi)
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        movq     8(%r14), %rcx
        vpermq  $0xd2, %ymm5, %ymm5
        addq    %rcx, %rcx
        movq     16(%r14), %r15
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        vpaddq  %ymm5, %ymm0, %ymm0
        adcq    %rbx, %r11
        mulxq    16(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vmovdqu %ymm0, 1344(%rdi)
        movq     8(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  64(%rsi)
        vmovdqu %ymm1, 1376(%rdi)
        movq    %r11,  96(%rsi)
        movq    %r9,  72(%rsi)
        movq    %r12,  104(%rsi)
        movq    %r10,  80(%rsi)
        vmovdqu %ymm2, 1408(%rdi)
        movq    %r13,  112(%rsi)
        addq    $256, %rsi
        movq     32(%r14), %rdx
        movq     40(%r14), %rcx
        vpsllq  $3, %ymm0, %ymm3
        addq    %rcx, %rcx
        movq     48(%r14), %r15
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpsllq  $3, %ymm1, %ymm4
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        vpsllq  $3, %ymm2, %ymm5
        adcq    %rbx, %r11
        mulxq    48(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     40(%r14), %rdx
        vmovdqu %ymm3, 3008(%rdi)
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  -128(%rsi)
        vmovdqu %ymm4, 3040(%rdi)
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        vmovdqu %ymm5, 3072(%rdi)
        movq    %r13,  -80(%rsi)
        movq     64(%r14), %rdx
        movq     72(%r14), %rcx
        addq    %rcx, %rcx
        movq     80(%r14), %r15
        vpaddq  %ymm4, %ymm3, %ymm6
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vmovdqu %ymm6, 3104(%rdi)
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  %ymm5, %ymm3, %ymm6
        mulxq    80(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     72(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vmovdqu %ymm6, 3136(%rdi)
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vpaddq  %ymm5, %ymm4, %ymm6
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm6, 3168(%rdi)
        leaq    3104(%rdi), %r14
        leaq    3680(%rdi), %r15
        leaq    5248(%rdi), %rsi
        movq     -96(%r14), %rdx
        vmovdqu 4736(%rdi), %ymm6
        mulxq    -96(%r15), %r8, %r11
        mulxq    -88(%r15), %r9, %r12
        mulxq    -80(%r15), %r10, %r13
        vpsrlq  $6, %ymm6, %ymm6
        movq     -88(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vmovdqu 4800(%rdi), %ymm7
        mulxq    -88(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsrlq  $6, %ymm7, %ymm7
        addq    %rdx, %rdx
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 4864(%rdi), %ymm8
        movq     -80(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsrlq  $6, %ymm8, %ymm8
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    -88(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu 4928(%rdi), %ymm9
        adcq    %rbx, %r11
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsrlq  $6, %ymm9, %ymm9
        adcq    %rbx, %r12
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vmovdqu 4992(%rdi), %ymm10
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vpsrlq  $6, %ymm10, %ymm10
        movq     -64(%r14), %rdx
        mulxq    -64(%r15), %r8, %r11
        mulxq    -56(%r15), %r9, %r12
        vmovdqu 5056(%rdi), %ymm11
        mulxq    -48(%r15), %r10, %r13
        movq     -56(%r14), %rdx
        mulxq    -64(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsrlq  $6, %ymm11, %ymm11
        adcq    %rbx, %r12
        mulxq    -56(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsubq  %ymm6, %ymm10, %ymm2
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    -48(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsubq  %ymm8, %ymm2, %ymm2
        adcq    %rbx, %r11
        movq     -48(%r14), %rdx
        mulxq    -64(%r15), %rax, %rbx
        vpaddq  %ymm7, %ymm2, %ymm2
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    -56(%r15), %rax, %rbx
        vpaddq  4960(%rdi), %ymm2, %ymm2
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    -48(%r15), %rax, %rbx
        vpsubq  4768(%rdi), %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq    %r8,  -64(%rsi)
        vpsubq  4832(%rdi), %ymm2, %ymm2
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vmovdqu 4896(%rdi), %ymm3
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        mulxq    -32(%r15), %r8, %r11
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq    -24(%r15), %r9, %r12
        mulxq    -16(%r15), %r10, %r13
        movq     -24(%r14), %rdx
        mulxq    -32(%r15), %rax, %rbx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        mulxq    -24(%r15), %rax, %rbx
        vpaddq  %ymm3, %ymm2, %ymm2
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    -16(%r15), %rax, %rbx
        vpsubq  %ymm6, %ymm9, %ymm1
        addq    %rax, %r8
        adcq    %rbx, %r11
        movq     -16(%r14), %rdx
        vpsubq  %ymm7, %ymm1, %ymm1
        mulxq    -32(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  4768(%rdi), %ymm1, %ymm1
        addq    %rdx, %rdx
        mulxq    -24(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  5088(%rdi), %ymm8, %ymm3
        mulxq    -16(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsubq  4832(%rdi), %ymm3, %ymm3
        movq    %r8,  0(%rsi)
        movq    %r11,  32(%rsi)
        movq    %r9,  8(%rsi)
        movq    %r12,  40(%rsi)
        vpsubq  4896(%rdi), %ymm3, %ymm3
        movq    %r10,  16(%rsi)
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq    0(%r15), %r8, %r11
        mulxq    8(%r15), %r9, %r12
        mulxq    16(%r15), %r10, %r13
        movq     8(%r14), %rdx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        mulxq    0(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq    8(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsubq  %ymm7, %ymm11, %ymm3
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsubq  %ymm8, %ymm3, %ymm3
        movq     16(%r14), %rdx
        mulxq    0(%r15), %rax, %rbx
        addq    %rax, %r10
        vpaddq  5024(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    8(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsubq  4768(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r11
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsubq  4896(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r12
        movq    %r8,  64(%rsi)
        movq    %r11,  96(%rsi)
        movq    %r9,  72(%rsi)
        vpaddq  4832(%rdi), %ymm3, %ymm3
        movq    %r12,  104(%rsi)
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vpermq  $0xd2, %ymm3, %ymm3
        addq    $256, %rsi
        movq     32(%r14), %rdx
        mulxq    32(%r15), %r8, %r11
        mulxq    40(%r15), %r9, %r12
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        mulxq    48(%r15), %r10, %r13
        movq     40(%r14), %rdx
        mulxq    32(%r15), %rax, %rbx
        vpaddq  %ymm3, %ymm6, %ymm0
        addq    %rax, %r9
        adcq    %rbx, %r12
        mulxq    40(%r15), %rax, %rbx
        vpaddq  6048(%rdi), %ymm0, %ymm0
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    48(%r15), %rax, %rbx
        vpaddq  6080(%rdi), %ymm1, %ymm1
        addq    %rax, %r8
        adcq    %rbx, %r11
        movq     48(%r14), %rdx
        vpaddq  6112(%rdi), %ymm2, %ymm2
        mulxq    32(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsrlq  $58, %ymm0, %ymm3
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpand   5888(%rdi), %ymm0, %ymm0
        mulxq    48(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq    %r8,  -128(%rsi)
        vpsrlq  $58, %ymm1, %ymm4
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        vpand   5888(%rdi), %ymm1, %ymm1
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        movq     64(%r14), %rdx
        mulxq    64(%r15), %r8, %r11
        vpsrlq  $58, %ymm2, %ymm5
        mulxq    72(%r15), %r9, %r12
        mulxq    80(%r15), %r10, %r13
        movq     72(%r14), %rdx
        vpand   5888(%rdi), %ymm2, %ymm2
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq    72(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpaddq  %ymm4, %ymm2, %ymm2
        mulxq    80(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpermq  $0xd2, %ymm5, %ymm5
        movq     80(%r14), %rdx
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        addq    %rdx, %rdx
        mulxq    72(%r15), %rax, %rbx
        addq    %rax, %r8
        vpaddq  %ymm5, %ymm0, %ymm0
        adcq    %rbx, %r11
        mulxq    80(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vmovdqu %ymm0, 96(%rdi)
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        vmovdqu %ymm1, 128(%rdi)
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm2, 160(%rdi)
        vmovdqu 5120(%rdi), %ymm6
        vpsrlq  $6, %ymm6, %ymm6
        vmovdqu 5184(%rdi), %ymm7
        vpsrlq  $6, %ymm7, %ymm7
        vmovdqu 5248(%rdi), %ymm8
        vpsrlq  $6, %ymm8, %ymm8
        vmovdqu 5312(%rdi), %ymm9
        vpsrlq  $6, %ymm9, %ymm9
        vmovdqu 5376(%rdi), %ymm10
        vpsrlq  $6, %ymm10, %ymm10
        vmovdqu 5440(%rdi), %ymm11
        vpsrlq  $6, %ymm11, %ymm11
        vpsubq  %ymm6, %ymm10, %ymm2
        vpsubq  %ymm8, %ymm2, %ymm2
        vpaddq  %ymm7, %ymm2, %ymm2
        vpaddq  5344(%rdi), %ymm2, %ymm2
        vpsubq  5152(%rdi), %ymm2, %ymm2
        vpsubq  5216(%rdi), %ymm2, %ymm2
        vmovdqu 5280(%rdi), %ymm3
        vpermq  $0xd2, %ymm3, %ymm3
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        vpaddq  %ymm3, %ymm2, %ymm2
        vpsubq  %ymm6, %ymm9, %ymm1
        vpsubq  %ymm7, %ymm1, %ymm1
        vpaddq  5152(%rdi), %ymm1, %ymm1
        vpaddq  5472(%rdi), %ymm8, %ymm3
        vpsubq  5216(%rdi), %ymm3, %ymm3
        vpsubq  5280(%rdi), %ymm3, %ymm3
        vpermq  $0xd2, %ymm3, %ymm3
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        vpaddq  %ymm3, %ymm1, %ymm1
        vpsubq  %ymm7, %ymm11, %ymm3
        vpsubq  %ymm8, %ymm3, %ymm3
        vpaddq  5408(%rdi), %ymm3, %ymm3
        vpsubq  5152(%rdi), %ymm3, %ymm3
        vpsubq  5280(%rdi), %ymm3, %ymm3
        vpaddq  5216(%rdi), %ymm3, %ymm3
        vpermq  $0xd2, %ymm3, %ymm3
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        vpaddq  %ymm3, %ymm6, %ymm0
        vmovdqu 96(%rdi), %ymm3
        vpsllq  $1, %ymm3, %ymm3
        vpsubq  %ymm3, %ymm0, %ymm0
        vmovdqu 128(%rdi), %ymm3
        vpsllq  $1, %ymm3, %ymm3
        vpsubq  %ymm3, %ymm1, %ymm1
        vmovdqu 160(%rdi), %ymm3
        vpsllq  $1, %ymm3, %ymm3
        vpsubq  %ymm3, %ymm2, %ymm2
        vpaddq  6336(%rdi), %ymm0, %ymm0
        vpaddq  6368(%rdi), %ymm1, %ymm1
        vpaddq  6400(%rdi), %ymm2, %ymm2
        vpsrlq  $58, %ymm0, %ymm3
        vpand   5888(%rdi), %ymm0, %ymm0
        vpsrlq  $58, %ymm1, %ymm4
        vpand   5888(%rdi), %ymm1, %ymm1
        vpsrlq  $58, %ymm2, %ymm5
        vpand   5888(%rdi), %ymm2, %ymm2
        vpaddq  %ymm3, %ymm1, %ymm1
        vpaddq  %ymm4, %ymm2, %ymm2
        vpermq  $0xd2, %ymm5, %ymm5
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        vpaddq  %ymm5, %ymm0, %ymm0
        vmovdqu %ymm0, 192(%rdi)
        vmovdqu %ymm1, 224(%rdi)
        vmovdqu %ymm2, 256(%rdi)
        movq    $58, %r14
        leaq    2032(%rbp), %r15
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
        leaq    8639(%rbp), %rdi
        andq    $-64, %rdi
        vmovdqu 384(%rdi), %ymm0
        vmovdqu 416(%rdi), %ymm1
        vmovdqu 448(%rdi), %ymm2
        vmovdqa %ymm0, %ymm4
        vpsllq  $1, %ymm4, %ymm3
        vpaddq  %ymm3, %ymm0, %ymm0
        vmovdqa %ymm1, %ymm4
        vpsllq  $1, %ymm4, %ymm3
        vpaddq  %ymm3, %ymm1, %ymm1
        vmovdqa %ymm2, %ymm4
        vpsllq  $1, %ymm4, %ymm3
        vpaddq  %ymm3, %ymm2, %ymm2
        vpaddq  6144(%rdi), %ymm0, %ymm0
        vpaddq  6176(%rdi), %ymm1, %ymm1
        vpaddq  6208(%rdi), %ymm2, %ymm2
        vpsrlq  $58, %ymm0, %ymm3
        vpand   5888(%rdi), %ymm0, %ymm0
        vpsrlq  $58, %ymm1, %ymm4
        vpand   5888(%rdi), %ymm1, %ymm1
        vpsrlq  $58, %ymm2, %ymm5
        vpand   5888(%rdi), %ymm2, %ymm2
        vpaddq  %ymm3, %ymm1, %ymm1
        vpaddq  %ymm4, %ymm2, %ymm2
        vpermq  $0xd2, %ymm5, %ymm5
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        vpaddq  %ymm5, %ymm0, %ymm0
        vmovdqu %ymm0, 864(%rdi)
        vmovdqu %ymm1, 896(%rdi)
        vmovdqu %ymm2, 928(%rdi)
        vpsllq  $4, %ymm0, %ymm3
        vpsllq  $4, %ymm1, %ymm4
        vpsllq  $4, %ymm2, %ymm5
        vmovdqu %ymm3, 2816(%rdi)
        vmovdqu %ymm4, 2848(%rdi)
        vmovdqu %ymm5, 2880(%rdi)
        vpaddq  %ymm4, %ymm3, %ymm6
        vmovdqu %ymm6, 2912(%rdi)
        vpaddq  %ymm5, %ymm3, %ymm6
        vmovdqu %ymm6, 2944(%rdi)
        vpaddq  %ymm5, %ymm4, %ymm6
        vmovdqu %ymm6, 2976(%rdi)
        vmovdqu 480(%rdi), %ymm3
        vpsllq  $3, %ymm3, %ymm3
        vmovdqu 512(%rdi), %ymm4
        vpsllq  $3, %ymm4, %ymm4
        vmovdqu 544(%rdi), %ymm5
        vpsllq  $3, %ymm5, %ymm5
        vmovdqu %ymm3, 3008(%rdi)
        vmovdqu %ymm4, 3040(%rdi)
        vmovdqu %ymm5, 3072(%rdi)
        vpaddq  %ymm4, %ymm3, %ymm6
        vmovdqu %ymm6, 3104(%rdi)
        vpaddq  %ymm5, %ymm3, %ymm6
        vmovdqu %ymm6, 3136(%rdi)
        vpaddq  %ymm5, %ymm4, %ymm6
        vmovdqu %ymm6, 3168(%rdi)
        leaq    3104(%rdi), %r14
        leaq    2912(%rdi), %r15
        vmovdqu 576(%rdi), %ymm3
        leaq    4480(%rdi), %rsi
        movq     -96(%r14), %rdx
        vpsllq  $3, %ymm3, %ymm3
        mulxq    -96(%r15), %r8, %r11
        mulxq    -88(%r15), %r9, %r12
        vmovdqu 608(%rdi), %ymm4
        mulxq    -80(%r15), %r10, %r13
        movq     -88(%r14), %rdx
        vpsllq  $3, %ymm4, %ymm4
        mulxq    -96(%r15), %rax, %rbx
        vmovdqu 640(%rdi), %ymm5
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsllq  $3, %ymm5, %ymm5
        mulxq    -88(%r15), %rax, %rbx
        addq    %rax, %r10
        vmovdqu %ymm3, 3200(%rdi)
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu %ymm4, 3232(%rdi)
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu %ymm5, 3264(%rdi)
        adcq    %rbx, %r11
        vpaddq  %ymm4, %ymm3, %ymm6
        movq     -80(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        vmovdqu %ymm6, 3296(%rdi)
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  %ymm5, %ymm3, %ymm6
        addq    %rdx, %rdx
        mulxq    -88(%r15), %rax, %rbx
        vmovdqu %ymm6, 3328(%rdi)
        addq    %rax, %r8
        vpaddq  %ymm5, %ymm4, %ymm6
        adcq    %rbx, %r11
        mulxq    -80(%r15), %rax, %rbx
        vmovdqu %ymm6, 3360(%rdi)
        addq    %rax, %r9
        adcq    %rbx, %r12
        vmovdqu 672(%rdi), %ymm3
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vpsllq  $3, %ymm3, %ymm3
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        vmovdqu 704(%rdi), %ymm4
        movq    %r10,  -112(%rsi)
        vpsllq  $3, %ymm4, %ymm4
        movq    %r13,  -80(%rsi)
        movq     -64(%r14), %rdx
        vmovdqu 736(%rdi), %ymm5
        mulxq    -64(%r15), %r8, %r11
        mulxq    -56(%r15), %r9, %r12
        vpsllq  $3, %ymm5, %ymm5
        mulxq    -48(%r15), %r10, %r13
        movq     -56(%r14), %rdx
        vmovdqu %ymm3, 3392(%rdi)
        mulxq    -64(%r15), %rax, %rbx
        vmovdqu %ymm4, 3424(%rdi)
        addq    %rax, %r9
        adcq    %rbx, %r12
        vmovdqu %ymm5, 3456(%rdi)
        mulxq    -56(%r15), %rax, %rbx
        addq    %rax, %r10
        vpaddq  %ymm4, %ymm3, %ymm6
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu %ymm6, 3488(%rdi)
        mulxq    -48(%r15), %rax, %rbx
        addq    %rax, %r8
        vpaddq  %ymm5, %ymm3, %ymm6
        adcq    %rbx, %r11
        vmovdqu %ymm6, 3520(%rdi)
        movq     -48(%r14), %rdx
        mulxq    -64(%r15), %rax, %rbx
        vpaddq  %ymm5, %ymm4, %ymm6
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqu %ymm6, 3552(%rdi)
        addq    %rdx, %rdx
        mulxq    -56(%r15), %rax, %rbx
        vmovdqu 96(%rdi), %ymm0
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 128(%rdi), %ymm1
        mulxq    -48(%r15), %rax, %rbx
        vmovdqu 160(%rdi), %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsubq  192(%rdi), %ymm0, %ymm0
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vpsubq  224(%rdi), %ymm1, %ymm1
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vpsubq  256(%rdi), %ymm2, %ymm2
        movq    %r10,  -48(%rsi)
        vpaddq  5952(%rdi), %ymm0, %ymm0
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        vpaddq  5984(%rdi), %ymm1, %ymm1
        mulxq    -32(%r15), %r8, %r11
        mulxq    -24(%r15), %r9, %r12
        vpaddq  6016(%rdi), %ymm2, %ymm2
        mulxq    -16(%r15), %r10, %r13
        movq     -24(%r14), %rdx
        vpsrlq  $58, %ymm0, %ymm3
        mulxq    -32(%r15), %rax, %rbx
        addq    %rax, %r9
        vpand   5888(%rdi), %ymm0, %ymm0
        adcq    %rbx, %r12
        vpsrlq  $58, %ymm1, %ymm4
        mulxq    -24(%r15), %rax, %rbx
        addq    %rax, %r10
        vpand   5888(%rdi), %ymm1, %ymm1
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsrlq  $58, %ymm2, %ymm5
        mulxq    -16(%r15), %rax, %rbx
        addq    %rax, %r8
        vpand   5888(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r11
        vpaddq  %ymm3, %ymm1, %ymm1
        movq     -16(%r14), %rdx
        mulxq    -32(%r15), %rax, %rbx
        vpaddq  %ymm4, %ymm2, %ymm2
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpermq  $0xd2, %ymm5, %ymm5
        addq    %rdx, %rdx
        mulxq    -24(%r15), %rax, %rbx
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  %ymm5, %ymm0, %ymm0
        mulxq    -16(%r15), %rax, %rbx
        vmovdqu %ymm0, 960(%rdi)
        addq    %rax, %r9
        adcq    %rbx, %r12
        vmovdqu %ymm1, 992(%rdi)
        movq    %r8,  0(%rsi)
        movq    %r11,  32(%rsi)
        vmovdqu %ymm2, 1024(%rdi)
        movq    %r9,  8(%rsi)
        movq    %r12,  40(%rsi)
        vpsllq  $3, %ymm0, %ymm3
        movq    %r10,  16(%rsi)
        vpsllq  $3, %ymm1, %ymm4
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        vpsllq  $3, %ymm2, %ymm5
        mulxq    0(%r15), %r8, %r11
        mulxq    8(%r15), %r9, %r12
        vmovdqu %ymm3, 3584(%rdi)
        mulxq    16(%r15), %r10, %r13
        movq     8(%r14), %rdx
        vmovdqu %ymm4, 3616(%rdi)
        mulxq    0(%r15), %rax, %rbx
        addq    %rax, %r9
        vmovdqu %ymm5, 3648(%rdi)
        adcq    %rbx, %r12
        vpaddq  %ymm4, %ymm3, %ymm6
        mulxq    8(%r15), %rax, %rbx
        addq    %rax, %r10
        vmovdqu %ymm6, 3680(%rdi)
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpaddq  %ymm5, %ymm3, %ymm6
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu %ymm6, 3712(%rdi)
        adcq    %rbx, %r11
        movq     16(%r14), %rdx
        vpaddq  %ymm5, %ymm4, %ymm6
        mulxq    0(%r15), %rax, %rbx
        vmovdqu %ymm6, 3744(%rdi)
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqu 288(%rdi), %ymm3
        addq    %rdx, %rdx
        mulxq    8(%r15), %rax, %rbx
        vpsllq  $3, %ymm3, %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 320(%rdi), %ymm4
        mulxq    16(%r15), %rax, %rbx
        vpsllq  $3, %ymm4, %ymm4
        addq    %rax, %r9
        adcq    %rbx, %r12
        vmovdqu 352(%rdi), %ymm5
        movq    %r8,  64(%rsi)
        movq    %r11,  96(%rsi)
        vpsllq  $3, %ymm5, %ymm5
        movq    %r9,  72(%rsi)
        movq    %r12,  104(%rsi)
        vmovdqu %ymm3, 3776(%rdi)
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vmovdqu %ymm4, 3808(%rdi)
        addq    $256, %rsi
        vmovdqu %ymm5, 3840(%rdi)
        movq     32(%r14), %rdx
        mulxq    32(%r15), %r8, %r11
        vpaddq  %ymm4, %ymm3, %ymm6
        mulxq    40(%r15), %r9, %r12
        mulxq    48(%r15), %r10, %r13
        vmovdqu %ymm6, 3872(%rdi)
        movq     40(%r14), %rdx
        mulxq    32(%r15), %rax, %rbx
        vpaddq  %ymm5, %ymm3, %ymm6
        addq    %rax, %r9
        vmovdqu %ymm6, 3904(%rdi)
        adcq    %rbx, %r12
        mulxq    40(%r15), %rax, %rbx
        vpaddq  %ymm5, %ymm4, %ymm6
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqu %ymm6, 3936(%rdi)
        addq    %rdx, %rdx
        mulxq    48(%r15), %rax, %rbx
        vmovdqu 192(%rdi), %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsllq  $3, %ymm3, %ymm3
        movq     48(%r14), %rdx
        vmovdqu 224(%rdi), %ymm4
        mulxq    32(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsllq  $3, %ymm4, %ymm4
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu 256(%rdi), %ymm5
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsllq  $3, %ymm5, %ymm5
        adcq    %rbx, %r11
        mulxq    48(%r15), %rax, %rbx
        vmovdqu %ymm3, 3968(%rdi)
        addq    %rax, %r9
        vmovdqu %ymm4, 4000(%rdi)
        adcq    %rbx, %r12
        movq    %r8,  -128(%rsi)
        vmovdqu %ymm5, 4032(%rdi)
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        vpaddq  %ymm4, %ymm3, %ymm6
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        vmovdqu %ymm6, 4064(%rdi)
        movq    %r13,  -80(%rsi)
        vpaddq  %ymm5, %ymm3, %ymm6
        movq     64(%r14), %rdx
        mulxq    64(%r15), %r8, %r11
        vmovdqu %ymm6, 4096(%rdi)
        mulxq    72(%r15), %r9, %r12
        mulxq    80(%r15), %r10, %r13
        vpaddq  %ymm5, %ymm4, %ymm6
        movq     72(%r14), %rdx
        mulxq    64(%r15), %rax, %rbx
        vmovdqu %ymm6, 4128(%rdi)
        addq    %rax, %r9
        adcq    %rbx, %r12
        vmovdqu (%rdi), %ymm3
        mulxq    72(%r15), %rax, %rbx
        vpsllq  $3, %ymm3, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqu 32(%rdi), %ymm4
        addq    %rdx, %rdx
        mulxq    80(%r15), %rax, %rbx
        vpsllq  $3, %ymm4, %ymm4
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 64(%rdi), %ymm5
        movq     80(%r14), %rdx
        vpsllq  $3, %ymm5, %ymm5
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r10
        vmovdqu %ymm3, 4160(%rdi)
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu %ymm4, 4192(%rdi)
        mulxq    72(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu %ymm5, 4224(%rdi)
        adcq    %rbx, %r11
        mulxq    80(%r15), %rax, %rbx
        vpaddq  %ymm4, %ymm3, %ymm6
        addq    %rax, %r9
        vmovdqu %ymm6, 4256(%rdi)
        adcq    %rbx, %r12
        movq    %r8,  -64(%rsi)
        vpaddq  %ymm5, %ymm3, %ymm6
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        vmovdqu %ymm6, 4288(%rdi)
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vpaddq  %ymm5, %ymm4, %ymm6
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm6, 4320(%rdi)
        leaq    3872(%rdi), %r14
        leaq    4864(%rdi), %rsi
        movq     -96(%r14), %rdx
        vmovdqu 4352(%rdi), %ymm6
        movq     -88(%r14), %rcx
        addq    %rcx, %rcx
        vpsrlq  $6, %ymm6, %ymm6
        movq     -80(%r14), %r15
        addq    %r15, %r15
        vmovdqu 4416(%rdi), %ymm7
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpsrlq  $6, %ymm7, %ymm7
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vmovdqu 4480(%rdi), %ymm8
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsrlq  $6, %ymm8, %ymm8
        mulxq    -80(%r14), %rax, %rbx
        addq    %rax, %r9
        vmovdqu 4544(%rdi), %ymm9
        adcq    %rbx, %r12
        movq     -88(%r14), %rdx
        vpsrlq  $6, %ymm9, %ymm9
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        vmovdqu 4608(%rdi), %ymm10
        adcq    %rbx, %r13
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vpsrlq  $6, %ymm10, %ymm10
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        vmovdqu 4672(%rdi), %ymm11
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vpsrlq  $6, %ymm11, %ymm11
        movq     -64(%r14), %rdx
        movq     -56(%r14), %rcx
        vpsubq  %ymm6, %ymm10, %ymm2
        addq    %rcx, %rcx
        movq     -48(%r14), %r15
        addq    %r15, %r15
        vpsubq  %ymm8, %ymm2, %ymm2
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpaddq  %ymm7, %ymm2, %ymm2
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        vpaddq  4576(%rdi), %ymm2, %ymm2
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        vpsubq  4384(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r11
        mulxq    -48(%r14), %rax, %rbx
        vpsubq  4448(%rdi), %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     -56(%r14), %rdx
        vmovdqu 4512(%rdi), %ymm3
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        vpermq  $0xd2, %ymm3, %ymm3
        adcq    %rbx, %r13
        movq    %r8,  -64(%rsi)
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        vpaddq  %ymm3, %ymm2, %ymm2
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vpsubq  %ymm6, %ymm9, %ymm1
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        movq     -24(%r14), %rcx
        vpsubq  %ymm7, %ymm1, %ymm1
        addq    %rcx, %rcx
        movq     -16(%r14), %r15
        vpaddq  4384(%rdi), %ymm1, %ymm1
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        vpaddq  4704(%rdi), %ymm8, %ymm3
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vpsubq  4448(%rdi), %ymm3, %ymm3
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        vpsubq  4512(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r11
        mulxq    -16(%r14), %rax, %rbx
        vpermq  $0xd2, %ymm3, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        movq     -24(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpaddq  %ymm3, %ymm1, %ymm1
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsubq  %ymm7, %ymm11, %ymm3
        movq    %r8,  0(%rsi)
        movq    %r11,  32(%rsi)
        movq    %r9,  8(%rsi)
        vpsubq  %ymm8, %ymm3, %ymm3
        movq    %r12,  40(%rsi)
        movq    %r10,  16(%rsi)
        vpaddq  4640(%rdi), %ymm3, %ymm3
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        vpsubq  4384(%rdi), %ymm3, %ymm3
        movq     8(%r14), %rcx
        addq    %rcx, %rcx
        vpsubq  4512(%rdi), %ymm3, %ymm3
        movq     16(%r14), %r15
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        vpaddq  4448(%rdi), %ymm3, %ymm3
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vpermq  $0xd2, %ymm3, %ymm3
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  %ymm3, %ymm6, %ymm0
        mulxq    16(%r14), %rax, %rbx
        addq    %rax, %r9
        vpaddq  6048(%rdi), %ymm0, %ymm0
        adcq    %rbx, %r12
        movq     8(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpaddq  6080(%rdi), %ymm1, %ymm1
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  6112(%rdi), %ymm2, %ymm2
        movq    %r8,  64(%rsi)
        movq    %r11,  96(%rsi)
        vpsrlq  $58, %ymm0, %ymm3
        movq    %r9,  72(%rsi)
        movq    %r12,  104(%rsi)
        vpand   5888(%rdi), %ymm0, %ymm0
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vpsrlq  $58, %ymm1, %ymm4
        addq    $256, %rsi
        movq     32(%r14), %rdx
        movq     40(%r14), %rcx
        vpand   5888(%rdi), %ymm1, %ymm1
        addq    %rcx, %rcx
        movq     48(%r14), %r15
        vpsrlq  $58, %ymm2, %ymm5
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        vpand   5888(%rdi), %ymm2, %ymm2
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vpaddq  %ymm3, %ymm1, %ymm1
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        vpaddq  %ymm4, %ymm2, %ymm2
        adcq    %rbx, %r11
        mulxq    48(%r14), %rax, %rbx
        vpermq  $0xd2, %ymm5, %ymm5
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        movq     40(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpaddq  %ymm5, %ymm0, %ymm0
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqu %ymm0, 1056(%rdi)
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        vmovdqu %ymm1, 1088(%rdi)
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        vmovdqu %ymm2, 1120(%rdi)
        movq    %r13,  -80(%rsi)
        movq     64(%r14), %rdx
        vpsllq  $3, %ymm0, %ymm3
        movq     72(%r14), %rcx
        addq    %rcx, %rcx
        vpsllq  $3, %ymm1, %ymm4
        movq     80(%r14), %r15
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        vpsllq  $3, %ymm2, %ymm5
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vmovdqu %ymm3, 3008(%rdi)
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vmovdqu %ymm4, 3040(%rdi)
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu %ymm5, 3072(%rdi)
        mulxq    80(%r14), %rax, %rbx
        addq    %rax, %r9
        vpaddq  %ymm4, %ymm3, %ymm6
        adcq    %rbx, %r12
        movq     72(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vmovdqu %ymm6, 3104(%rdi)
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  %ymm5, %ymm3, %ymm6
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vmovdqu %ymm6, 3136(%rdi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vpaddq  %ymm5, %ymm4, %ymm6
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm6, 3168(%rdi)
        leaq    3104(%rdi), %r14
        leaq    5248(%rdi), %rsi
        movq     -96(%r14), %rdx
        vmovdqu 4736(%rdi), %ymm6
        movq     -88(%r14), %rcx
        addq    %rcx, %rcx
        movq     -80(%r14), %r15
        vpsrlq  $6, %ymm6, %ymm6
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vmovdqu 4800(%rdi), %ymm7
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        vpsrlq  $6, %ymm7, %ymm7
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 4864(%rdi), %ymm8
        mulxq    -80(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsrlq  $6, %ymm8, %ymm8
        movq     -88(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vmovdqu 4928(%rdi), %ymm9
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  -128(%rsi)
        vpsrlq  $6, %ymm9, %ymm9
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        vmovdqu 4992(%rdi), %ymm10
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vpsrlq  $6, %ymm10, %ymm10
        movq     -64(%r14), %rdx
        movq     -56(%r14), %rcx
        addq    %rcx, %rcx
        vmovdqu 5056(%rdi), %ymm11
        movq     -48(%r14), %r15
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        vpsrlq  $6, %ymm11, %ymm11
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vpsubq  %ymm6, %ymm10, %ymm2
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        vpsubq  %ymm8, %ymm2, %ymm2
        adcq    %rbx, %r11
        mulxq    -48(%r14), %rax, %rbx
        addq    %rax, %r9
        vpaddq  %ymm7, %ymm2, %ymm2
        adcq    %rbx, %r12
        movq     -56(%r14), %rdx
        vpaddq  4960(%rdi), %ymm2, %ymm2
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsubq  4768(%rdi), %ymm2, %ymm2
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        vpsubq  4832(%rdi), %ymm2, %ymm2
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vmovdqu 4896(%rdi), %ymm3
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        movq     -24(%r14), %rcx
        vpermq  $0xd2, %ymm3, %ymm3
        addq    %rcx, %rcx
        movq     -16(%r14), %r15
        addq    %r15, %r15
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vpaddq  %ymm3, %ymm2, %ymm2
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vpsubq  %ymm6, %ymm9, %ymm1
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    -16(%r14), %rax, %rbx
        vpsubq  %ymm7, %ymm1, %ymm1
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     -24(%r14), %rdx
        vpaddq  4768(%rdi), %ymm1, %ymm1
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        vpaddq  5088(%rdi), %ymm8, %ymm3
        adcq    %rbx, %r13
        movq    %r8,  0(%rsi)
        movq    %r11,  32(%rsi)
        vpsubq  4832(%rdi), %ymm3, %ymm3
        movq    %r9,  8(%rsi)
        movq    %r12,  40(%rsi)
        movq    %r10,  16(%rsi)
        vpsubq  4896(%rdi), %ymm3, %ymm3
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        movq     8(%r14), %rcx
        addq    %rcx, %rcx
        movq     16(%r14), %r15
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        vpsubq  %ymm7, %ymm11, %ymm3
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsubq  %ymm8, %ymm3, %ymm3
        mulxq    16(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  5024(%rdi), %ymm3, %ymm3
        movq     8(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpsubq  4768(%rdi), %ymm3, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  64(%rsi)
        vpsubq  4896(%rdi), %ymm3, %ymm3
        movq    %r11,  96(%rsi)
        movq    %r9,  72(%rsi)
        movq    %r12,  104(%rsi)
        vpaddq  4832(%rdi), %ymm3, %ymm3
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vpermq  $0xd2, %ymm3, %ymm3
        addq    $256, %rsi
        movq     32(%r14), %rdx
        movq     40(%r14), %rcx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %rcx, %rcx
        movq     48(%r14), %r15
        addq    %r15, %r15
        vpaddq  %ymm3, %ymm6, %ymm0
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vpaddq  6048(%rdi), %ymm0, %ymm0
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vpaddq  6080(%rdi), %ymm1, %ymm1
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    48(%r14), %rax, %rbx
        vpaddq  6112(%rdi), %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     40(%r14), %rdx
        vpsrlq  $58, %ymm0, %ymm3
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        vpand   5888(%rdi), %ymm0, %ymm0
        adcq    %rbx, %r13
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vpsrlq  $58, %ymm1, %ymm4
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        vpand   5888(%rdi), %ymm1, %ymm1
        movq    %r13,  -80(%rsi)
        movq     64(%r14), %rdx
        vpsrlq  $58, %ymm2, %ymm5
        movq     72(%r14), %rcx
        addq    %rcx, %rcx
        movq     80(%r14), %r15
        vpand   5888(%rdi), %ymm2, %ymm2
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        vpaddq  %ymm4, %ymm2, %ymm2
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpermq  $0xd2, %ymm5, %ymm5
        mulxq    80(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        movq     72(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpaddq  %ymm5, %ymm0, %ymm0
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  -64(%rsi)
        vmovdqu %ymm0, 1152(%rdi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vmovdqu %ymm1, 1184(%rdi)
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm2, 1216(%rdi)
        leaq    3488(%rdi), %r14
        leaq    3104(%rdi), %r15
        leaq    5632(%rdi), %rsi
        vmovdqu 5120(%rdi), %ymm6
        movq     -96(%r14), %rdx
        mulxq    -96(%r15), %r8, %r11
        mulxq    -88(%r15), %r9, %r12
        vpsrlq  $6, %ymm6, %ymm6
        mulxq    -80(%r15), %r10, %r13
        movq     -88(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        vmovdqu 5184(%rdi), %ymm7
        addq    %rax, %r9
        adcq    %rbx, %r12
        mulxq    -88(%r15), %rax, %rbx
        vpsrlq  $6, %ymm7, %ymm7
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu 5248(%rdi), %ymm8
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsrlq  $6, %ymm8, %ymm8
        movq     -80(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        vmovdqu 5312(%rdi), %ymm9
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsrlq  $6, %ymm9, %ymm9
        mulxq    -88(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 5376(%rdi), %ymm10
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsrlq  $6, %ymm10, %ymm10
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        vmovdqu 5440(%rdi), %ymm11
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vpsrlq  $6, %ymm11, %ymm11
        movq     -64(%r14), %rdx
        mulxq    -64(%r15), %r8, %r11
        vpsubq  %ymm6, %ymm10, %ymm2
        mulxq    -56(%r15), %r9, %r12
        mulxq    -48(%r15), %r10, %r13
        movq     -56(%r14), %rdx
        vpsubq  %ymm8, %ymm2, %ymm2
        mulxq    -64(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  %ymm7, %ymm2, %ymm2
        mulxq    -56(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  5344(%rdi), %ymm2, %ymm2
        addq    %rdx, %rdx
        mulxq    -48(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsubq  5152(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r11
        movq     -48(%r14), %rdx
        mulxq    -64(%r15), %rax, %rbx
        vpsubq  5216(%rdi), %ymm2, %ymm2
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqu 5280(%rdi), %ymm3
        addq    %rdx, %rdx
        mulxq    -56(%r15), %rax, %rbx
        addq    %rax, %r8
        vpermq  $0xd2, %ymm3, %ymm3
        adcq    %rbx, %r11
        mulxq    -48(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r12
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vpaddq  %ymm3, %ymm2, %ymm2
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vpsubq  %ymm6, %ymm9, %ymm1
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        mulxq    -32(%r15), %r8, %r11
        vpsubq  %ymm7, %ymm1, %ymm1
        mulxq    -24(%r15), %r9, %r12
        mulxq    -16(%r15), %r10, %r13
        movq     -24(%r14), %rdx
        vpaddq  5152(%rdi), %ymm1, %ymm1
        mulxq    -32(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  5472(%rdi), %ymm8, %ymm3
        adcq    %rbx, %r12
        mulxq    -24(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsubq  5216(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    -16(%r15), %rax, %rbx
        vpsubq  5280(%rdi), %ymm3, %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        movq     -16(%r14), %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq    -32(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %rdx, %rdx
        mulxq    -24(%r15), %rax, %rbx
        addq    %rax, %r8
        vpaddq  %ymm3, %ymm1, %ymm1
        adcq    %rbx, %r11
        mulxq    -16(%r15), %rax, %rbx
        vpsubq  %ymm7, %ymm11, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq    %r8,  0(%rsi)
        vpsubq  %ymm8, %ymm3, %ymm3
        movq    %r11,  32(%rsi)
        movq    %r9,  8(%rsi)
        movq    %r12,  40(%rsi)
        vpaddq  5408(%rdi), %ymm3, %ymm3
        movq    %r10,  16(%rsi)
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        vpsubq  5152(%rdi), %ymm3, %ymm3
        mulxq    0(%r15), %r8, %r11
        mulxq    8(%r15), %r9, %r12
        mulxq    16(%r15), %r10, %r13
        vpsubq  5280(%rdi), %ymm3, %ymm3
        movq     8(%r14), %rdx
        mulxq    0(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  5216(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r12
        mulxq    8(%r15), %rax, %rbx
        vpermq  $0xd2, %ymm3, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  %ymm3, %ymm6, %ymm0
        movq     16(%r14), %rdx
        mulxq    0(%r15), %rax, %rbx
        addq    %rax, %r10
        vpaddq  6048(%rdi), %ymm0, %ymm0
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    8(%r15), %rax, %rbx
        vpaddq  6080(%rdi), %ymm1, %ymm1
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    16(%r15), %rax, %rbx
        vpaddq  6112(%rdi), %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsrlq  $58, %ymm0, %ymm3
        movq    %r8,  64(%rsi)
        movq    %r11,  96(%rsi)
        movq    %r9,  72(%rsi)
        vpand   5888(%rdi), %ymm0, %ymm0
        movq    %r12,  104(%rsi)
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vpsrlq  $58, %ymm1, %ymm4
        addq    $256, %rsi
        movq     32(%r14), %rdx
        mulxq    32(%r15), %r8, %r11
        vpand   5888(%rdi), %ymm1, %ymm1
        mulxq    40(%r15), %r9, %r12
        mulxq    48(%r15), %r10, %r13
        movq     40(%r14), %rdx
        vpsrlq  $58, %ymm2, %ymm5
        mulxq    32(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpand   5888(%rdi), %ymm2, %ymm2
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  %ymm3, %ymm1, %ymm1
        addq    %rdx, %rdx
        mulxq    48(%r15), %rax, %rbx
        vpaddq  %ymm4, %ymm2, %ymm2
        addq    %rax, %r8
        adcq    %rbx, %r11
        movq     48(%r14), %rdx
        vpermq  $0xd2, %ymm5, %ymm5
        mulxq    32(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        addq    %rdx, %rdx
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r8
        vpaddq  %ymm5, %ymm0, %ymm0
        adcq    %rbx, %r11
        mulxq    48(%r15), %rax, %rbx
        addq    %rax, %r9
        vmovdqu %ymm0, 1248(%rdi)
        adcq    %rbx, %r12
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vmovdqu %ymm1, 1280(%rdi)
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        vmovdqu %ymm2, 1312(%rdi)
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        movq     64(%r14), %rdx
        vpsllq  $3, %ymm0, %ymm3
        mulxq    64(%r15), %r8, %r11
        mulxq    72(%r15), %r9, %r12
        mulxq    80(%r15), %r10, %r13
        vpsllq  $3, %ymm1, %ymm4
        movq     72(%r14), %rdx
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsllq  $3, %ymm2, %ymm5
        adcq    %rbx, %r12
        mulxq    72(%r15), %rax, %rbx
        addq    %rax, %r10
        vmovdqu %ymm3, 2816(%rdi)
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    80(%r15), %rax, %rbx
        vmovdqu %ymm4, 2848(%rdi)
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu %ymm5, 2880(%rdi)
        movq     80(%r14), %rdx
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r10
        vpaddq  %ymm4, %ymm3, %ymm6
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    72(%r15), %rax, %rbx
        vmovdqu %ymm6, 2912(%rdi)
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    80(%r15), %rax, %rbx
        vpaddq  %ymm5, %ymm3, %ymm6
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq    %r8,  -64(%rsi)
        vmovdqu %ymm6, 2944(%rdi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vpaddq  %ymm5, %ymm4, %ymm6
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm6, 2976(%rdi)
        leaq    3296(%rdi), %r14
        leaq    2912(%rdi), %r15
        leaq    4480(%rdi), %rsi
        vmovdqu 5504(%rdi), %ymm6
        movq     -96(%r14), %rdx
        mulxq    -96(%r15), %r8, %r11
        mulxq    -88(%r15), %r9, %r12
        vpsrlq  $6, %ymm6, %ymm6
        mulxq    -80(%r15), %r10, %r13
        movq     -88(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        vmovdqu 5568(%rdi), %ymm7
        addq    %rax, %r9
        adcq    %rbx, %r12
        mulxq    -88(%r15), %rax, %rbx
        vpsrlq  $6, %ymm7, %ymm7
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu 5632(%rdi), %ymm8
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsrlq  $6, %ymm8, %ymm8
        movq     -80(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        vmovdqu 5696(%rdi), %ymm9
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsrlq  $6, %ymm9, %ymm9
        mulxq    -88(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 5760(%rdi), %ymm10
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsrlq  $6, %ymm10, %ymm10
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        vmovdqu 5824(%rdi), %ymm11
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vpsrlq  $6, %ymm11, %ymm11
        movq     -64(%r14), %rdx
        mulxq    -64(%r15), %r8, %r11
        vpsubq  %ymm6, %ymm10, %ymm2
        mulxq    -56(%r15), %r9, %r12
        mulxq    -48(%r15), %r10, %r13
        movq     -56(%r14), %rdx
        vpsubq  %ymm8, %ymm2, %ymm2
        mulxq    -64(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  %ymm7, %ymm2, %ymm2
        mulxq    -56(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  5728(%rdi), %ymm2, %ymm2
        addq    %rdx, %rdx
        mulxq    -48(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsubq  5536(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r11
        movq     -48(%r14), %rdx
        mulxq    -64(%r15), %rax, %rbx
        vpsubq  5600(%rdi), %ymm2, %ymm2
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqu 5664(%rdi), %ymm3
        addq    %rdx, %rdx
        mulxq    -56(%r15), %rax, %rbx
        addq    %rax, %r8
        vpermq  $0xd2, %ymm3, %ymm3
        adcq    %rbx, %r11
        mulxq    -48(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r12
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vpaddq  %ymm3, %ymm2, %ymm2
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vpsubq  %ymm6, %ymm9, %ymm1
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        mulxq    -32(%r15), %r8, %r11
        vpsubq  %ymm7, %ymm1, %ymm1
        mulxq    -24(%r15), %r9, %r12
        mulxq    -16(%r15), %r10, %r13
        movq     -24(%r14), %rdx
        vpaddq  5536(%rdi), %ymm1, %ymm1
        mulxq    -32(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  5856(%rdi), %ymm8, %ymm3
        adcq    %rbx, %r12
        mulxq    -24(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsubq  5600(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    -16(%r15), %rax, %rbx
        vpsubq  5664(%rdi), %ymm3, %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        movq     -16(%r14), %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq    -32(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %rdx, %rdx
        mulxq    -24(%r15), %rax, %rbx
        addq    %rax, %r8
        vpaddq  %ymm3, %ymm1, %ymm1
        adcq    %rbx, %r11
        mulxq    -16(%r15), %rax, %rbx
        vpsubq  %ymm7, %ymm11, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq    %r8,  0(%rsi)
        vpsubq  %ymm8, %ymm3, %ymm3
        movq    %r11,  32(%rsi)
        movq    %r9,  8(%rsi)
        movq    %r12,  40(%rsi)
        vpaddq  5792(%rdi), %ymm3, %ymm3
        movq    %r10,  16(%rsi)
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        vpsubq  5536(%rdi), %ymm3, %ymm3
        mulxq    0(%r15), %r8, %r11
        mulxq    8(%r15), %r9, %r12
        mulxq    16(%r15), %r10, %r13
        vpsubq  5664(%rdi), %ymm3, %ymm3
        movq     8(%r14), %rdx
        mulxq    0(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  5600(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r12
        mulxq    8(%r15), %rax, %rbx
        vpermq  $0xd2, %ymm3, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  %ymm3, %ymm6, %ymm0
        movq     16(%r14), %rdx
        mulxq    0(%r15), %rax, %rbx
        addq    %rax, %r10
        vpaddq  6048(%rdi), %ymm0, %ymm0
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    8(%r15), %rax, %rbx
        vpaddq  6080(%rdi), %ymm1, %ymm1
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    16(%r15), %rax, %rbx
        vpaddq  6112(%rdi), %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsrlq  $58, %ymm0, %ymm3
        movq    %r8,  64(%rsi)
        movq    %r11,  96(%rsi)
        movq    %r9,  72(%rsi)
        vpand   5888(%rdi), %ymm0, %ymm0
        movq    %r12,  104(%rsi)
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vpsrlq  $58, %ymm1, %ymm4
        addq    $256, %rsi
        movq     32(%r14), %rdx
        mulxq    32(%r15), %r8, %r11
        vpand   5888(%rdi), %ymm1, %ymm1
        mulxq    40(%r15), %r9, %r12
        mulxq    48(%r15), %r10, %r13
        movq     40(%r14), %rdx
        vpsrlq  $58, %ymm2, %ymm5
        mulxq    32(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpand   5888(%rdi), %ymm2, %ymm2
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  %ymm3, %ymm1, %ymm1
        addq    %rdx, %rdx
        mulxq    48(%r15), %rax, %rbx
        vpaddq  %ymm4, %ymm2, %ymm2
        addq    %rax, %r8
        adcq    %rbx, %r11
        movq     48(%r14), %rdx
        vpermq  $0xd2, %ymm5, %ymm5
        mulxq    32(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        addq    %rdx, %rdx
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r8
        vpaddq  %ymm5, %ymm0, %ymm0
        adcq    %rbx, %r11
        mulxq    48(%r15), %rax, %rbx
        addq    %rax, %r9
        vmovdqu %ymm0, 1344(%rdi)
        adcq    %rbx, %r12
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vmovdqu %ymm1, 1376(%rdi)
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        vmovdqu %ymm2, 1408(%rdi)
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        movq     64(%r14), %rdx
        vpsllq  $3, %ymm0, %ymm3
        mulxq    64(%r15), %r8, %r11
        mulxq    72(%r15), %r9, %r12
        mulxq    80(%r15), %r10, %r13
        vpsllq  $3, %ymm1, %ymm4
        movq     72(%r14), %rdx
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsllq  $3, %ymm2, %ymm5
        adcq    %rbx, %r12
        mulxq    72(%r15), %rax, %rbx
        addq    %rax, %r10
        vmovdqu %ymm3, 3776(%rdi)
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    80(%r15), %rax, %rbx
        vmovdqu %ymm4, 3808(%rdi)
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu %ymm5, 3840(%rdi)
        movq     80(%r14), %rdx
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r10
        vpaddq  %ymm4, %ymm3, %ymm6
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    72(%r15), %rax, %rbx
        vmovdqu %ymm6, 3872(%rdi)
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    80(%r15), %rax, %rbx
        vpaddq  %ymm5, %ymm3, %ymm6
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq    %r8,  -64(%rsi)
        vmovdqu %ymm6, 3904(%rdi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vpaddq  %ymm5, %ymm4, %ymm6
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm6, 3936(%rdi)
        leaq    4064(%rdi), %r14
        leaq    4256(%rdi), %r15
        leaq    4864(%rdi), %rsi
        vmovdqu 4352(%rdi), %ymm6
        movq     -96(%r14), %rdx
        mulxq    -96(%r15), %r8, %r11
        vpsrlq  $6, %ymm6, %ymm6
        mulxq    -88(%r15), %r9, %r12
        mulxq    -80(%r15), %r10, %r13
        vmovdqu 4416(%rdi), %ymm7
        movq     -88(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsrlq  $6, %ymm7, %ymm7
        adcq    %rbx, %r12
        mulxq    -88(%r15), %rax, %rbx
        vmovdqu 4480(%rdi), %ymm8
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsrlq  $6, %ymm8, %ymm8
        addq    %rdx, %rdx
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu 4544(%rdi), %ymm9
        adcq    %rbx, %r11
        movq     -80(%r14), %rdx
        vpsrlq  $6, %ymm9, %ymm9
        mulxq    -96(%r15), %rax, %rbx
        addq    %rax, %r10
        vmovdqu 4608(%rdi), %ymm10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    -88(%r15), %rax, %rbx
        vpsrlq  $6, %ymm10, %ymm10
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 4672(%rdi), %ymm11
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsrlq  $6, %ymm11, %ymm11
        adcq    %rbx, %r12
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vpsubq  %ymm6, %ymm10, %ymm2
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        vpsubq  %ymm8, %ymm2, %ymm2
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vpaddq  %ymm7, %ymm2, %ymm2
        movq     -64(%r14), %rdx
        mulxq    -64(%r15), %r8, %r11
        mulxq    -56(%r15), %r9, %r12
        vpaddq  4576(%rdi), %ymm2, %ymm2
        mulxq    -48(%r15), %r10, %r13
        movq     -56(%r14), %rdx
        vpsubq  4384(%rdi), %ymm2, %ymm2
        mulxq    -64(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsubq  4448(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r12
        mulxq    -56(%r15), %rax, %rbx
        addq    %rax, %r10
        vmovdqu 4512(%rdi), %ymm3
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq    -48(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r11
        movq     -48(%r14), %rdx
        mulxq    -64(%r15), %rax, %rbx
        vpaddq  %ymm3, %ymm2, %ymm2
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsubq  %ymm6, %ymm9, %ymm1
        addq    %rdx, %rdx
        mulxq    -56(%r15), %rax, %rbx
        vpsubq  %ymm7, %ymm1, %ymm1
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    -48(%r15), %rax, %rbx
        vpaddq  4384(%rdi), %ymm1, %ymm1
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  4704(%rdi), %ymm8, %ymm3
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vpsubq  4448(%rdi), %ymm3, %ymm3
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vpsubq  4512(%rdi), %ymm3, %ymm3
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq    -32(%r15), %r8, %r11
        mulxq    -24(%r15), %r9, %r12
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        mulxq    -16(%r15), %r10, %r13
        movq     -24(%r14), %rdx
        mulxq    -32(%r15), %rax, %rbx
        vpaddq  %ymm3, %ymm1, %ymm1
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsubq  %ymm7, %ymm11, %ymm3
        mulxq    -24(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsubq  %ymm8, %ymm3, %ymm3
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    -16(%r15), %rax, %rbx
        vpaddq  4640(%rdi), %ymm3, %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsubq  4384(%rdi), %ymm3, %ymm3
        movq     -16(%r14), %rdx
        mulxq    -32(%r15), %rax, %rbx
        vpsubq  4512(%rdi), %ymm3, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpaddq  4448(%rdi), %ymm3, %ymm3
        mulxq    -24(%r15), %rax, %rbx
        addq    %rax, %r8
        vpermq  $0xd2, %ymm3, %ymm3
        adcq    %rbx, %r11
        mulxq    -16(%r15), %rax, %rbx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq    %r8,  0(%rsi)
        vpaddq  %ymm3, %ymm6, %ymm0
        movq    %r11,  32(%rsi)
        movq    %r9,  8(%rsi)
        vmovdqu 960(%rdi), %ymm4
        movq    %r12,  40(%rsi)
        movq    %r10,  16(%rsi)
        vpsllq  $2, %ymm4, %ymm3
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        mulxq    0(%r15), %r8, %r11
        vpsubq  %ymm3, %ymm0, %ymm0
        mulxq    8(%r15), %r9, %r12
        mulxq    16(%r15), %r10, %r13
        vpsllq  $3, %ymm4, %ymm3
        movq     8(%r14), %rdx
        mulxq    0(%r15), %rax, %rbx
        vpsubq  %ymm3, %ymm0, %ymm0
        addq    %rax, %r9
        adcq    %rbx, %r12
        mulxq    8(%r15), %rax, %rbx
        vmovdqu 992(%rdi), %ymm4
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsllq  $2, %ymm4, %ymm3
        addq    %rdx, %rdx
        mulxq    16(%r15), %rax, %rbx
        vpsubq  %ymm3, %ymm1, %ymm1
        addq    %rax, %r8
        adcq    %rbx, %r11
        movq     16(%r14), %rdx
        vpsllq  $3, %ymm4, %ymm3
        mulxq    0(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsubq  %ymm3, %ymm1, %ymm1
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu 1024(%rdi), %ymm4
        mulxq    8(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsllq  $2, %ymm4, %ymm3
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsubq  %ymm3, %ymm2, %ymm2
        adcq    %rbx, %r12
        movq    %r8,  64(%rsi)
        vpsllq  $3, %ymm4, %ymm3
        movq    %r11,  96(%rsi)
        movq    %r9,  72(%rsi)
        movq    %r12,  104(%rsi)
        vpsubq  %ymm3, %ymm2, %ymm2
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vpaddq  6432(%rdi), %ymm0, %ymm0
        addq    $256, %rsi
        movq     32(%r14), %rdx
        vpaddq  6464(%rdi), %ymm1, %ymm1
        mulxq    32(%r15), %r8, %r11
        mulxq    40(%r15), %r9, %r12
        mulxq    48(%r15), %r10, %r13
        vpaddq  6496(%rdi), %ymm2, %ymm2
        movq     40(%r14), %rdx
        mulxq    32(%r15), %rax, %rbx
        vpsrlq  $58, %ymm0, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpand   5888(%rdi), %ymm0, %ymm0
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsrlq  $58, %ymm1, %ymm4
        addq    %rdx, %rdx
        mulxq    48(%r15), %rax, %rbx
        vpand   5888(%rdi), %ymm1, %ymm1
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsrlq  $58, %ymm2, %ymm5
        movq     48(%r14), %rdx
        mulxq    32(%r15), %rax, %rbx
        addq    %rax, %r10
        vpand   5888(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r8
        vpaddq  %ymm4, %ymm2, %ymm2
        adcq    %rbx, %r11
        mulxq    48(%r15), %rax, %rbx
        addq    %rax, %r9
        vpermq  $0xd2, %ymm5, %ymm5
        adcq    %rbx, %r12
        movq    %r8,  -128(%rsi)
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        vpaddq  %ymm5, %ymm0, %ymm0
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vmovdqu %ymm0, 1440(%rdi)
        movq     64(%r14), %rdx
        mulxq    64(%r15), %r8, %r11
        vmovdqu %ymm1, 1472(%rdi)
        mulxq    72(%r15), %r9, %r12
        mulxq    80(%r15), %r10, %r13
        vmovdqu %ymm2, 1504(%rdi)
        movq     72(%r14), %rdx
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsllq  $3, %ymm0, %ymm3
        adcq    %rbx, %r12
        mulxq    72(%r15), %rax, %rbx
        vpsllq  $3, %ymm1, %ymm4
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsllq  $3, %ymm2, %ymm5
        addq    %rdx, %rdx
        mulxq    80(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu %ymm3, 3392(%rdi)
        adcq    %rbx, %r11
        movq     80(%r14), %rdx
        vmovdqu %ymm4, 3424(%rdi)
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r10
        vmovdqu %ymm5, 3456(%rdi)
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    72(%r15), %rax, %rbx
        vpaddq  %ymm4, %ymm3, %ymm6
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu %ymm6, 3488(%rdi)
        mulxq    80(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  %ymm5, %ymm3, %ymm6
        adcq    %rbx, %r12
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vmovdqu %ymm6, 3520(%rdi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vpaddq  %ymm5, %ymm4, %ymm6
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm6, 3552(%rdi)
        leaq    3488(%rdi), %r14
        leaq    5248(%rdi), %rsi
        movq     -96(%r14), %rdx
        vmovdqu 4736(%rdi), %ymm6
        movq     -88(%r14), %rcx
        addq    %rcx, %rcx
        vpsrlq  $6, %ymm6, %ymm6
        movq     -80(%r14), %r15
        addq    %r15, %r15
        vmovdqu 4800(%rdi), %ymm7
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vpsrlq  $6, %ymm7, %ymm7
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vmovdqu 4864(%rdi), %ymm8
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsrlq  $6, %ymm8, %ymm8
        mulxq    -80(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vmovdqu 4928(%rdi), %ymm9
        movq     -88(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpsrlq  $6, %ymm9, %ymm9
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqu 4992(%rdi), %ymm10
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        vpsrlq  $6, %ymm10, %ymm10
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        vmovdqu 5056(%rdi), %ymm11
        movq    %r13,  -80(%rsi)
        movq     -64(%r14), %rdx
        vpsrlq  $6, %ymm11, %ymm11
        movq     -56(%r14), %rcx
        addq    %rcx, %rcx
        movq     -48(%r14), %r15
        vpsubq  %ymm6, %ymm10, %ymm2
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        vpsubq  %ymm8, %ymm2, %ymm2
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vpaddq  %ymm7, %ymm2, %ymm2
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        vpaddq  4960(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r11
        mulxq    -48(%r14), %rax, %rbx
        vpsubq  4768(%rdi), %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsubq  4832(%rdi), %ymm2, %ymm2
        movq     -56(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        vmovdqu 4896(%rdi), %ymm3
        adcq    %rbx, %r13
        movq    %r8,  -64(%rsi)
        vpermq  $0xd2, %ymm3, %ymm3
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vpaddq  %ymm3, %ymm2, %ymm2
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        movq     -24(%r14), %rcx
        vpsubq  %ymm6, %ymm9, %ymm1
        addq    %rcx, %rcx
        movq     -16(%r14), %r15
        vpsubq  %ymm7, %ymm1, %ymm1
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        vpaddq  4768(%rdi), %ymm1, %ymm1
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        vpaddq  5088(%rdi), %ymm8, %ymm3
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        vpsubq  4832(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r11
        mulxq    -16(%r14), %rax, %rbx
        vpsubq  4896(%rdi), %ymm3, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     -24(%r14), %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r13
        movq    %r8,  0(%rsi)
        vpaddq  %ymm3, %ymm1, %ymm1
        movq    %r11,  32(%rsi)
        movq    %r9,  8(%rsi)
        movq    %r12,  40(%rsi)
        vpsubq  %ymm7, %ymm11, %ymm3
        movq    %r10,  16(%rsi)
        movq    %r13,  48(%rsi)
        vpsubq  %ymm8, %ymm3, %ymm3
        movq     0(%r14), %rdx
        movq     8(%r14), %rcx
        vpaddq  5024(%rdi), %ymm3, %ymm3
        addq    %rcx, %rcx
        movq     16(%r14), %r15
        addq    %r15, %r15
        vpsubq  4768(%rdi), %ymm3, %ymm3
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpsubq  4896(%rdi), %ymm3, %ymm3
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        vpaddq  4832(%rdi), %ymm3, %ymm3
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq    16(%r14), %rax, %rbx
        addq    %rax, %r9
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r12
        movq     8(%r14), %rdx
        vpaddq  %ymm3, %ymm6, %ymm0
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqu 1152(%rdi), %ymm3
        movq    %r8,  64(%rsi)
        movq    %r11,  96(%rsi)
        vpsllq  $1, %ymm3, %ymm3
        movq    %r9,  72(%rsi)
        movq    %r12,  104(%rsi)
        vpaddq  %ymm3, %ymm0, %ymm0
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vmovdqu 1184(%rdi), %ymm3
        addq    $256, %rsi
        movq     32(%r14), %rdx
        movq     40(%r14), %rcx
        vpsllq  $1, %ymm3, %ymm3
        addq    %rcx, %rcx
        movq     48(%r14), %r15
        vpaddq  %ymm3, %ymm1, %ymm1
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        vmovdqu 1216(%rdi), %ymm3
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        vpsllq  $1, %ymm3, %ymm3
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        vpaddq  %ymm3, %ymm2, %ymm2
        adcq    %rbx, %r11
        mulxq    48(%r14), %rax, %rbx
        vpaddq  6048(%rdi), %ymm0, %ymm0
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     40(%r14), %rdx
        vpaddq  6080(%rdi), %ymm1, %ymm1
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        vpaddq  6112(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r13
        movq    %r8,  -128(%rsi)
        vpsrlq  $58, %ymm0, %ymm3
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        vpand   5888(%rdi), %ymm0, %ymm0
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vpsrlq  $58, %ymm1, %ymm4
        movq     64(%r14), %rdx
        movq     72(%r14), %rcx
        vpand   5888(%rdi), %ymm1, %ymm1
        addq    %rcx, %rcx
        movq     80(%r14), %r15
        addq    %r15, %r15
        vpsrlq  $58, %ymm2, %ymm5
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpand   5888(%rdi), %ymm2, %ymm2
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  %ymm4, %ymm2, %ymm2
        mulxq    80(%r14), %rax, %rbx
        addq    %rax, %r9
        vpermq  $0xd2, %ymm5, %ymm5
        adcq    %rbx, %r12
        movq     72(%r14), %rdx
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  %ymm5, %ymm0, %ymm0
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vmovdqu %ymm0, 1536(%rdi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vmovdqu %ymm1, 1568(%rdi)
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm2, 1600(%rdi)
        leaq    3872(%rdi), %r14
        leaq    2912(%rdi), %r15
        vmovdqu 5120(%rdi), %ymm6
        leaq    5632(%rdi), %rsi
        movq     -96(%r14), %rdx
        vpsrlq  $6, %ymm6, %ymm6
        mulxq    -96(%r15), %r8, %r11
        vmovdqu 5184(%rdi), %ymm7
        mulxq    -88(%r15), %r9, %r12
        mulxq    -80(%r15), %r10, %r13
        vpsrlq  $6, %ymm7, %ymm7
        movq     -88(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        vmovdqu 5248(%rdi), %ymm8
        addq    %rax, %r9
        vpsrlq  $6, %ymm8, %ymm8
        adcq    %rbx, %r12
        mulxq    -88(%r15), %rax, %rbx
        vmovdqu 5312(%rdi), %ymm9
        addq    %rax, %r10
        vpsrlq  $6, %ymm9, %ymm9
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu 5376(%rdi), %ymm10
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsrlq  $6, %ymm10, %ymm10
        adcq    %rbx, %r11
        vmovdqu 5440(%rdi), %ymm11
        movq     -80(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        vpsrlq  $6, %ymm11, %ymm11
        addq    %rax, %r10
        vpsubq  %ymm6, %ymm10, %ymm2
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsubq  %ymm8, %ymm2, %ymm2
        mulxq    -88(%r15), %rax, %rbx
        addq    %rax, %r8
        vpaddq  %ymm7, %ymm2, %ymm2
        adcq    %rbx, %r11
        vpaddq  5344(%rdi), %ymm2, %ymm2
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsubq  5152(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r12
        vpsubq  5216(%rdi), %ymm2, %ymm2
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vmovdqu 5280(%rdi), %ymm3
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        vpermq  $0xd2, %ymm3, %ymm3
        movq    %r10,  -112(%rsi)
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        movq    %r13,  -80(%rsi)
        movq     -64(%r14), %rdx
        vpaddq  %ymm3, %ymm2, %ymm2
        mulxq    -64(%r15), %r8, %r11
        vpsubq  %ymm6, %ymm9, %ymm1
        mulxq    -56(%r15), %r9, %r12
        mulxq    -48(%r15), %r10, %r13
        vpsubq  %ymm7, %ymm1, %ymm1
        movq     -56(%r14), %rdx
        mulxq    -64(%r15), %rax, %rbx
        vpaddq  5152(%rdi), %ymm1, %ymm1
        addq    %rax, %r9
        vpaddq  5472(%rdi), %ymm8, %ymm3
        adcq    %rbx, %r12
        mulxq    -56(%r15), %rax, %rbx
        vpsubq  5216(%rdi), %ymm3, %ymm3
        addq    %rax, %r10
        vpsubq  5280(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq    -48(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r11
        vpaddq  %ymm3, %ymm1, %ymm1
        movq     -48(%r14), %rdx
        mulxq    -64(%r15), %rax, %rbx
        vpsubq  %ymm7, %ymm11, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsubq  %ymm8, %ymm3, %ymm3
        addq    %rdx, %rdx
        vpaddq  5408(%rdi), %ymm3, %ymm3
        mulxq    -56(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsubq  5152(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r11
        vpsubq  5280(%rdi), %ymm3, %ymm3
        mulxq    -48(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  5216(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r12
        movq    %r8,  -64(%rsi)
        vpermq  $0xd2, %ymm3, %ymm3
        movq    %r11,  -32(%rsi)
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vpaddq  %ymm3, %ymm6, %ymm0
        movq    %r10,  -48(%rsi)
        vpaddq  6048(%rdi), %ymm0, %ymm0
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        vpaddq  6080(%rdi), %ymm1, %ymm1
        mulxq    -32(%r15), %r8, %r11
        mulxq    -24(%r15), %r9, %r12
        vpaddq  6112(%rdi), %ymm2, %ymm2
        mulxq    -16(%r15), %r10, %r13
        vpsrlq  $58, %ymm0, %ymm3
        movq     -24(%r14), %rdx
        mulxq    -32(%r15), %rax, %rbx
        vpand   5888(%rdi), %ymm0, %ymm0
        addq    %rax, %r9
        vpsrlq  $58, %ymm1, %ymm4
        adcq    %rbx, %r12
        mulxq    -24(%r15), %rax, %rbx
        vpand   5888(%rdi), %ymm1, %ymm1
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsrlq  $58, %ymm2, %ymm5
        addq    %rdx, %rdx
        vpand   5888(%rdi), %ymm2, %ymm2
        mulxq    -16(%r15), %rax, %rbx
        addq    %rax, %r8
        vpaddq  %ymm3, %ymm1, %ymm1
        adcq    %rbx, %r11
        vpaddq  %ymm4, %ymm2, %ymm2
        movq     -16(%r14), %rdx
        mulxq    -32(%r15), %rax, %rbx
        vpermq  $0xd2, %ymm5, %ymm5
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        addq    %rdx, %rdx
        vpaddq  %ymm5, %ymm0, %ymm0
        mulxq    -24(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu %ymm0, 1632(%rdi)
        adcq    %rbx, %r11
        vmovdqu %ymm1, 1664(%rdi)
        mulxq    -16(%r15), %rax, %rbx
        addq    %rax, %r9
        vmovdqu %ymm2, 1696(%rdi)
        adcq    %rbx, %r12
        movq    %r8,  0(%rsi)
        vpsllq  $3, %ymm0, %ymm3
        movq    %r11,  32(%rsi)
        vpsllq  $3, %ymm1, %ymm4
        movq    %r9,  8(%rsi)
        movq    %r12,  40(%rsi)
        vpsllq  $3, %ymm2, %ymm5
        movq    %r10,  16(%rsi)
        vmovdqu %ymm3, 3200(%rdi)
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        vmovdqu %ymm4, 3232(%rdi)
        mulxq    0(%r15), %r8, %r11
        mulxq    8(%r15), %r9, %r12
        vmovdqu %ymm5, 3264(%rdi)
        mulxq    16(%r15), %r10, %r13
        vpaddq  %ymm4, %ymm3, %ymm6
        movq     8(%r14), %rdx
        mulxq    0(%r15), %rax, %rbx
        vmovdqu %ymm6, 3296(%rdi)
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  %ymm5, %ymm3, %ymm6
        mulxq    8(%r15), %rax, %rbx
        vmovdqu %ymm6, 3328(%rdi)
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  %ymm5, %ymm4, %ymm6
        addq    %rdx, %rdx
        vmovdqu %ymm6, 3360(%rdi)
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu 1536(%rdi), %ymm0
        adcq    %rbx, %r11
        movq     16(%r14), %rdx
        vmovdqu 1568(%rdi), %ymm1
        mulxq    0(%r15), %rax, %rbx
        vmovdqu 1600(%rdi), %ymm2
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqa %ymm0, %ymm4
        addq    %rdx, %rdx
        vpsllq  $1, %ymm4, %ymm3
        mulxq    8(%r15), %rax, %rbx
        addq    %rax, %r8
        vpaddq  %ymm3, %ymm0, %ymm0
        adcq    %rbx, %r11
        mulxq    16(%r15), %rax, %rbx
        vpsllq  $3, %ymm4, %ymm3
        addq    %rax, %r9
        vpaddq  %ymm3, %ymm0, %ymm0
        adcq    %rbx, %r12
        movq    %r8,  64(%rsi)
        vpsllq  $4, %ymm4, %ymm3
        movq    %r11,  96(%rsi)
        vpaddq  %ymm3, %ymm0, %ymm0
        movq    %r9,  72(%rsi)
        movq    %r12,  104(%rsi)
        vmovdqa %ymm1, %ymm4
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vpsllq  $1, %ymm4, %ymm3
        addq    $256, %rsi
        vpaddq  %ymm3, %ymm1, %ymm1
        movq     32(%r14), %rdx
        mulxq    32(%r15), %r8, %r11
        vpsllq  $3, %ymm4, %ymm3
        mulxq    40(%r15), %r9, %r12
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq    48(%r15), %r10, %r13
        movq     40(%r14), %rdx
        vpsllq  $4, %ymm4, %ymm3
        mulxq    32(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  %ymm3, %ymm1, %ymm1
        adcq    %rbx, %r12
        vmovdqa %ymm2, %ymm4
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsllq  $1, %ymm4, %ymm3
        adcq    %rbx, %r13
        vpaddq  %ymm3, %ymm2, %ymm2
        addq    %rdx, %rdx
        mulxq    48(%r15), %rax, %rbx
        vpsllq  $3, %ymm4, %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  %ymm3, %ymm2, %ymm2
        movq     48(%r14), %rdx
        vpsllq  $4, %ymm4, %ymm3
        mulxq    32(%r15), %rax, %rbx
        addq    %rax, %r10
        vpaddq  %ymm3, %ymm2, %ymm2
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpaddq  6144(%rdi), %ymm0, %ymm0
        mulxq    40(%r15), %rax, %rbx
        vpaddq  6176(%rdi), %ymm1, %ymm1
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  6208(%rdi), %ymm2, %ymm2
        mulxq    48(%r15), %rax, %rbx
        vpsrlq  $58, %ymm0, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpand   5888(%rdi), %ymm0, %ymm0
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vpsrlq  $58, %ymm1, %ymm4
        movq    %r9,  -120(%rsi)
        vpand   5888(%rdi), %ymm1, %ymm1
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        vpsrlq  $58, %ymm2, %ymm5
        movq    %r13,  -80(%rsi)
        vpand   5888(%rdi), %ymm2, %ymm2
        movq     64(%r14), %rdx
        mulxq    64(%r15), %r8, %r11
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq    72(%r15), %r9, %r12
        mulxq    80(%r15), %r10, %r13
        vpaddq  %ymm4, %ymm2, %ymm2
        movq     72(%r14), %rdx
        vpermq  $0xd2, %ymm5, %ymm5
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        adcq    %rbx, %r12
        vpaddq  %ymm5, %ymm0, %ymm0
        mulxq    72(%r15), %rax, %rbx
        addq    %rax, %r10
        vmovdqu %ymm0, 1728(%rdi)
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu %ymm1, 1760(%rdi)
        mulxq    80(%r15), %rax, %rbx
        vmovdqu %ymm2, 1792(%rdi)
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsllq  $3, %ymm0, %ymm3
        movq     80(%r14), %rdx
        vpsllq  $3, %ymm1, %ymm4
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsllq  $3, %ymm2, %ymm5
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu %ymm3, 3968(%rdi)
        mulxq    72(%r15), %rax, %rbx
        vmovdqu %ymm4, 4000(%rdi)
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu %ymm5, 4032(%rdi)
        mulxq    80(%r15), %rax, %rbx
        vpaddq  %ymm4, %ymm3, %ymm6
        addq    %rax, %r9
        adcq    %rbx, %r12
        vmovdqu %ymm6, 4064(%rdi)
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vpaddq  %ymm5, %ymm3, %ymm6
        movq    %r9,  -56(%rsi)
        vmovdqu %ymm6, 4096(%rdi)
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vpaddq  %ymm5, %ymm4, %ymm6
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm6, 4128(%rdi)
        leaq    3488(%rdi), %r14
        leaq    3296(%rdi), %r15
        leaq    4480(%rdi), %rsi
        vmovdqu 5504(%rdi), %ymm6
        movq     -96(%r14), %rdx
        mulxq    -96(%r15), %r8, %r11
        mulxq    -88(%r15), %r9, %r12
        vpsrlq  $6, %ymm6, %ymm6
        mulxq    -80(%r15), %r10, %r13
        movq     -88(%r14), %rdx
        vmovdqu 5568(%rdi), %ymm7
        mulxq    -96(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsrlq  $6, %ymm7, %ymm7
        mulxq    -88(%r15), %rax, %rbx
        addq    %rax, %r10
        vmovdqu 5632(%rdi), %ymm8
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    -80(%r15), %rax, %rbx
        vpsrlq  $6, %ymm8, %ymm8
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 5696(%rdi), %ymm9
        movq     -80(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsrlq  $6, %ymm9, %ymm9
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu 5760(%rdi), %ymm10
        mulxq    -88(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsrlq  $6, %ymm10, %ymm10
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r9
        vmovdqu 5824(%rdi), %ymm11
        adcq    %rbx, %r12
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vpsrlq  $6, %ymm11, %ymm11
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        vpsubq  %ymm6, %ymm10, %ymm2
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        movq     -64(%r14), %rdx
        vpsubq  %ymm8, %ymm2, %ymm2
        mulxq    -64(%r15), %r8, %r11
        mulxq    -56(%r15), %r9, %r12
        vpaddq  %ymm7, %ymm2, %ymm2
        mulxq    -48(%r15), %r10, %r13
        movq     -56(%r14), %rdx
        mulxq    -64(%r15), %rax, %rbx
        vpaddq  5728(%rdi), %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsubq  5536(%rdi), %ymm2, %ymm2
        mulxq    -56(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsubq  5600(%rdi), %ymm2, %ymm2
        addq    %rdx, %rdx
        mulxq    -48(%r15), %rax, %rbx
        vmovdqu 5664(%rdi), %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        movq     -48(%r14), %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq    -64(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    -56(%r15), %rax, %rbx
        vpaddq  %ymm3, %ymm2, %ymm2
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsubq  %ymm6, %ymm9, %ymm1
        mulxq    -48(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsubq  %ymm7, %ymm1, %ymm1
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vpaddq  5536(%rdi), %ymm1, %ymm1
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vpaddq  5856(%rdi), %ymm8, %ymm3
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        vpsubq  5600(%rdi), %ymm3, %ymm3
        mulxq    -32(%r15), %r8, %r11
        mulxq    -24(%r15), %r9, %r12
        mulxq    -16(%r15), %r10, %r13
        vpsubq  5664(%rdi), %ymm3, %ymm3
        movq     -24(%r14), %rdx
        mulxq    -32(%r15), %rax, %rbx
        vpermq  $0xd2, %ymm3, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        mulxq    -24(%r15), %rax, %rbx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  %ymm3, %ymm1, %ymm1
        addq    %rdx, %rdx
        mulxq    -16(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsubq  %ymm7, %ymm11, %ymm3
        adcq    %rbx, %r11
        movq     -16(%r14), %rdx
        vpsubq  %ymm8, %ymm3, %ymm3
        mulxq    -32(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  5792(%rdi), %ymm3, %ymm3
        addq    %rdx, %rdx
        mulxq    -24(%r15), %rax, %rbx
        vpsubq  5536(%rdi), %ymm3, %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    -16(%r15), %rax, %rbx
        vpsubq  5664(%rdi), %ymm3, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  5600(%rdi), %ymm3, %ymm3
        movq    %r8,  0(%rsi)
        movq    %r11,  32(%rsi)
        movq    %r9,  8(%rsi)
        vpermq  $0xd2, %ymm3, %ymm3
        movq    %r12,  40(%rsi)
        movq    %r10,  16(%rsi)
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        mulxq    0(%r15), %r8, %r11
        vpaddq  %ymm3, %ymm6, %ymm0
        mulxq    8(%r15), %r9, %r12
        mulxq    16(%r15), %r10, %r13
        movq     8(%r14), %rdx
        vmovdqu 1728(%rdi), %ymm3
        mulxq    0(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsllq  $2, %ymm3, %ymm3
        adcq    %rbx, %r12
        mulxq    8(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsubq  %ymm3, %ymm0, %ymm0
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu 1760(%rdi), %ymm3
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsllq  $2, %ymm3, %ymm3
        movq     16(%r14), %rdx
        mulxq    0(%r15), %rax, %rbx
        vpsubq  %ymm3, %ymm1, %ymm1
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu 1792(%rdi), %ymm3
        mulxq    8(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsllq  $2, %ymm3, %ymm3
        adcq    %rbx, %r11
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsubq  %ymm3, %ymm2, %ymm2
        adcq    %rbx, %r12
        movq    %r8,  64(%rsi)
        vpaddq  6240(%rdi), %ymm0, %ymm0
        movq    %r11,  96(%rsi)
        movq    %r9,  72(%rsi)
        movq    %r12,  104(%rsi)
        vpaddq  6272(%rdi), %ymm1, %ymm1
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vpaddq  6304(%rdi), %ymm2, %ymm2
        addq    $256, %rsi
        movq     32(%r14), %rdx
        mulxq    32(%r15), %r8, %r11
        vpsrlq  $58, %ymm0, %ymm3
        mulxq    40(%r15), %r9, %r12
        mulxq    48(%r15), %r10, %r13
        vpand   5888(%rdi), %ymm0, %ymm0
        movq     40(%r14), %rdx
        mulxq    32(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsrlq  $58, %ymm1, %ymm4
        adcq    %rbx, %r12
        mulxq    40(%r15), %rax, %rbx
        vpand   5888(%rdi), %ymm1, %ymm1
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsrlq  $58, %ymm2, %ymm5
        mulxq    48(%r15), %rax, %rbx
        addq    %rax, %r8
        vpand   5888(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r11
        movq     48(%r14), %rdx
        mulxq    32(%r15), %rax, %rbx
        vpaddq  %ymm3, %ymm1, %ymm1
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  %ymm4, %ymm2, %ymm2
        addq    %rdx, %rdx
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r8
        vpermq  $0xd2, %ymm5, %ymm5
        adcq    %rbx, %r11
        mulxq    48(%r15), %rax, %rbx
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq    %r8,  -128(%rsi)
        vpaddq  %ymm5, %ymm0, %ymm0
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        vmovdqu %ymm0, 1824(%rdi)
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vmovdqu %ymm1, 1856(%rdi)
        movq     64(%r14), %rdx
        mulxq    64(%r15), %r8, %r11
        vmovdqu %ymm2, 1888(%rdi)
        mulxq    72(%r15), %r9, %r12
        mulxq    80(%r15), %r10, %r13
        movq     72(%r14), %rdx
        vpsllq  $3, %ymm0, %ymm3
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsllq  $3, %ymm1, %ymm4
        adcq    %rbx, %r12
        mulxq    72(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsllq  $3, %ymm2, %ymm5
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu %ymm3, 4160(%rdi)
        mulxq    80(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu %ymm4, 4192(%rdi)
        movq     80(%r14), %rdx
        mulxq    64(%r15), %rax, %rbx
        vmovdqu %ymm5, 4224(%rdi)
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpaddq  %ymm4, %ymm3, %ymm6
        mulxq    72(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu %ymm6, 4256(%rdi)
        adcq    %rbx, %r11
        mulxq    80(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  %ymm5, %ymm3, %ymm6
        adcq    %rbx, %r12
        movq    %r8,  -64(%rsi)
        vmovdqu %ymm6, 4288(%rdi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vpaddq  %ymm5, %ymm4, %ymm6
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm6, 4320(%rdi)
        leaq    3680(%rdi), %r14
        leaq    3296(%rdi), %r15
        leaq    4864(%rdi), %rsi
        vmovdqu 4352(%rdi), %ymm6
        movq     -96(%r14), %rdx
        mulxq    -96(%r15), %r8, %r11
        mulxq    -88(%r15), %r9, %r12
        vpsrlq  $6, %ymm6, %ymm6
        mulxq    -80(%r15), %r10, %r13
        movq     -88(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        vmovdqu 4416(%rdi), %ymm7
        addq    %rax, %r9
        adcq    %rbx, %r12
        mulxq    -88(%r15), %rax, %rbx
        vpsrlq  $6, %ymm7, %ymm7
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu 4480(%rdi), %ymm8
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsrlq  $6, %ymm8, %ymm8
        movq     -80(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        vmovdqu 4544(%rdi), %ymm9
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsrlq  $6, %ymm9, %ymm9
        mulxq    -88(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 4608(%rdi), %ymm10
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsrlq  $6, %ymm10, %ymm10
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        vmovdqu 4672(%rdi), %ymm11
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vpsrlq  $6, %ymm11, %ymm11
        movq     -64(%r14), %rdx
        mulxq    -64(%r15), %r8, %r11
        vpsubq  %ymm6, %ymm10, %ymm2
        mulxq    -56(%r15), %r9, %r12
        mulxq    -48(%r15), %r10, %r13
        movq     -56(%r14), %rdx
        vpsubq  %ymm8, %ymm2, %ymm2
        mulxq    -64(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  %ymm7, %ymm2, %ymm2
        mulxq    -56(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  4576(%rdi), %ymm2, %ymm2
        addq    %rdx, %rdx
        mulxq    -48(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsubq  4384(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r11
        movq     -48(%r14), %rdx
        mulxq    -64(%r15), %rax, %rbx
        vpsubq  4448(%rdi), %ymm2, %ymm2
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqu 4512(%rdi), %ymm3
        addq    %rdx, %rdx
        mulxq    -56(%r15), %rax, %rbx
        addq    %rax, %r8
        vpermq  $0xd2, %ymm3, %ymm3
        adcq    %rbx, %r11
        mulxq    -48(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r12
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vpaddq  %ymm3, %ymm2, %ymm2
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vpsubq  %ymm6, %ymm9, %ymm1
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        mulxq    -32(%r15), %r8, %r11
        vpsubq  %ymm7, %ymm1, %ymm1
        mulxq    -24(%r15), %r9, %r12
        mulxq    -16(%r15), %r10, %r13
        movq     -24(%r14), %rdx
        vpaddq  4384(%rdi), %ymm1, %ymm1
        mulxq    -32(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  4704(%rdi), %ymm8, %ymm3
        adcq    %rbx, %r12
        mulxq    -24(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsubq  4448(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    -16(%r15), %rax, %rbx
        vpsubq  4512(%rdi), %ymm3, %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        movq     -16(%r14), %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq    -32(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %rdx, %rdx
        mulxq    -24(%r15), %rax, %rbx
        addq    %rax, %r8
        vpaddq  %ymm3, %ymm1, %ymm1
        adcq    %rbx, %r11
        mulxq    -16(%r15), %rax, %rbx
        vpsubq  %ymm7, %ymm11, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq    %r8,  0(%rsi)
        vpsubq  %ymm8, %ymm3, %ymm3
        movq    %r11,  32(%rsi)
        movq    %r9,  8(%rsi)
        movq    %r12,  40(%rsi)
        vpaddq  4640(%rdi), %ymm3, %ymm3
        movq    %r10,  16(%rsi)
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        vpsubq  4384(%rdi), %ymm3, %ymm3
        mulxq    0(%r15), %r8, %r11
        mulxq    8(%r15), %r9, %r12
        mulxq    16(%r15), %r10, %r13
        vpsubq  4512(%rdi), %ymm3, %ymm3
        movq     8(%r14), %rdx
        mulxq    0(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  4448(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r12
        mulxq    8(%r15), %rax, %rbx
        vpermq  $0xd2, %ymm3, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  %ymm3, %ymm6, %ymm0
        movq     16(%r14), %rdx
        mulxq    0(%r15), %rax, %rbx
        addq    %rax, %r10
        vpaddq  6048(%rdi), %ymm0, %ymm0
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    8(%r15), %rax, %rbx
        vpaddq  6080(%rdi), %ymm1, %ymm1
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    16(%r15), %rax, %rbx
        vpaddq  6112(%rdi), %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsrlq  $58, %ymm0, %ymm3
        movq    %r8,  64(%rsi)
        movq    %r11,  96(%rsi)
        movq    %r9,  72(%rsi)
        vpand   5888(%rdi), %ymm0, %ymm0
        movq    %r12,  104(%rsi)
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vpsrlq  $58, %ymm1, %ymm4
        addq    $256, %rsi
        movq     32(%r14), %rdx
        mulxq    32(%r15), %r8, %r11
        vpand   5888(%rdi), %ymm1, %ymm1
        mulxq    40(%r15), %r9, %r12
        mulxq    48(%r15), %r10, %r13
        movq     40(%r14), %rdx
        vpsrlq  $58, %ymm2, %ymm5
        mulxq    32(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpand   5888(%rdi), %ymm2, %ymm2
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  %ymm3, %ymm1, %ymm1
        addq    %rdx, %rdx
        mulxq    48(%r15), %rax, %rbx
        vpaddq  %ymm4, %ymm2, %ymm2
        addq    %rax, %r8
        adcq    %rbx, %r11
        movq     48(%r14), %rdx
        vpermq  $0xd2, %ymm5, %ymm5
        mulxq    32(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        addq    %rdx, %rdx
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r8
        vpaddq  %ymm5, %ymm0, %ymm0
        adcq    %rbx, %r11
        mulxq    48(%r15), %rax, %rbx
        addq    %rax, %r9
        vmovdqu %ymm0, 1920(%rdi)
        adcq    %rbx, %r12
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vmovdqu %ymm1, 1952(%rdi)
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        vmovdqu %ymm2, 1984(%rdi)
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        movq     64(%r14), %rdx
        vpsllq  $3, %ymm0, %ymm3
        mulxq    64(%r15), %r8, %r11
        mulxq    72(%r15), %r9, %r12
        mulxq    80(%r15), %r10, %r13
        vpsllq  $3, %ymm1, %ymm4
        movq     72(%r14), %rdx
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsllq  $3, %ymm2, %ymm5
        adcq    %rbx, %r12
        mulxq    72(%r15), %rax, %rbx
        addq    %rax, %r10
        vmovdqu %ymm3, 3776(%rdi)
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    80(%r15), %rax, %rbx
        vmovdqu %ymm4, 3808(%rdi)
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu %ymm5, 3840(%rdi)
        movq     80(%r14), %rdx
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r10
        vpaddq  %ymm4, %ymm3, %ymm6
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    72(%r15), %rax, %rbx
        vmovdqu %ymm6, 3872(%rdi)
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    80(%r15), %rax, %rbx
        vpaddq  %ymm5, %ymm3, %ymm6
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq    %r8,  -64(%rsi)
        vmovdqu %ymm6, 3904(%rdi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vpaddq  %ymm5, %ymm4, %ymm6
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm6, 3936(%rdi)
        leaq    4256(%rdi), %r14
        leaq    5248(%rdi), %rsi
        movq     -96(%r14), %rdx
        vmovdqu 4736(%rdi), %ymm6
        movq     -88(%r14), %rcx
        addq    %rcx, %rcx
        movq     -80(%r14), %r15
        vpsrlq  $6, %ymm6, %ymm6
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vmovdqu 4800(%rdi), %ymm7
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        vpsrlq  $6, %ymm7, %ymm7
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 4864(%rdi), %ymm8
        mulxq    -80(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsrlq  $6, %ymm8, %ymm8
        movq     -88(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vmovdqu 4928(%rdi), %ymm9
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  -128(%rsi)
        vpsrlq  $6, %ymm9, %ymm9
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        vmovdqu 4992(%rdi), %ymm10
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vpsrlq  $6, %ymm10, %ymm10
        movq     -64(%r14), %rdx
        movq     -56(%r14), %rcx
        addq    %rcx, %rcx
        vmovdqu 5056(%rdi), %ymm11
        movq     -48(%r14), %r15
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        vpsrlq  $6, %ymm11, %ymm11
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vpsubq  %ymm6, %ymm10, %ymm2
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        vpsubq  %ymm8, %ymm2, %ymm2
        adcq    %rbx, %r11
        mulxq    -48(%r14), %rax, %rbx
        addq    %rax, %r9
        vpaddq  %ymm7, %ymm2, %ymm2
        adcq    %rbx, %r12
        movq     -56(%r14), %rdx
        vpaddq  4960(%rdi), %ymm2, %ymm2
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsubq  4768(%rdi), %ymm2, %ymm2
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        vpsubq  4832(%rdi), %ymm2, %ymm2
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vmovdqu 4896(%rdi), %ymm3
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        movq     -24(%r14), %rcx
        vpermq  $0xd2, %ymm3, %ymm3
        addq    %rcx, %rcx
        movq     -16(%r14), %r15
        addq    %r15, %r15
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vpaddq  %ymm3, %ymm2, %ymm2
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vpsubq  %ymm6, %ymm9, %ymm1
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    -16(%r14), %rax, %rbx
        vpsubq  %ymm7, %ymm1, %ymm1
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     -24(%r14), %rdx
        vpaddq  4768(%rdi), %ymm1, %ymm1
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        vpaddq  5088(%rdi), %ymm8, %ymm3
        adcq    %rbx, %r13
        movq    %r8,  0(%rsi)
        movq    %r11,  32(%rsi)
        vpsubq  4832(%rdi), %ymm3, %ymm3
        movq    %r9,  8(%rsi)
        movq    %r12,  40(%rsi)
        movq    %r10,  16(%rsi)
        vpsubq  4896(%rdi), %ymm3, %ymm3
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        movq     8(%r14), %rcx
        addq    %rcx, %rcx
        movq     16(%r14), %r15
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        vpsubq  %ymm7, %ymm11, %ymm3
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsubq  %ymm8, %ymm3, %ymm3
        mulxq    16(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  5024(%rdi), %ymm3, %ymm3
        movq     8(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpsubq  4768(%rdi), %ymm3, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  64(%rsi)
        vpsubq  4896(%rdi), %ymm3, %ymm3
        movq    %r11,  96(%rsi)
        movq    %r9,  72(%rsi)
        movq    %r12,  104(%rsi)
        vpaddq  4832(%rdi), %ymm3, %ymm3
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vpermq  $0xd2, %ymm3, %ymm3
        addq    $256, %rsi
        movq     32(%r14), %rdx
        movq     40(%r14), %rcx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %rcx, %rcx
        movq     48(%r14), %r15
        addq    %r15, %r15
        vpaddq  %ymm3, %ymm6, %ymm0
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vpaddq  6048(%rdi), %ymm0, %ymm0
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vpaddq  6080(%rdi), %ymm1, %ymm1
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    48(%r14), %rax, %rbx
        vpaddq  6112(%rdi), %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     40(%r14), %rdx
        vpsrlq  $58, %ymm0, %ymm3
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        vpand   5888(%rdi), %ymm0, %ymm0
        adcq    %rbx, %r13
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vpsrlq  $58, %ymm1, %ymm4
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        vpand   5888(%rdi), %ymm1, %ymm1
        movq    %r13,  -80(%rsi)
        movq     64(%r14), %rdx
        vpsrlq  $58, %ymm2, %ymm5
        movq     72(%r14), %rcx
        addq    %rcx, %rcx
        movq     80(%r14), %r15
        vpand   5888(%rdi), %ymm2, %ymm2
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        vpaddq  %ymm4, %ymm2, %ymm2
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpermq  $0xd2, %ymm5, %ymm5
        mulxq    80(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        movq     72(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpaddq  %ymm5, %ymm0, %ymm0
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  -64(%rsi)
        vmovdqu %ymm0, 2016(%rdi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vmovdqu %ymm1, 2048(%rdi)
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm2, 2080(%rdi)
        leaq    4064(%rdi), %r14
        leaq    3872(%rdi), %r15
        leaq    5632(%rdi), %rsi
        vmovdqu 5120(%rdi), %ymm6
        movq     -96(%r14), %rdx
        mulxq    -96(%r15), %r8, %r11
        mulxq    -88(%r15), %r9, %r12
        vpsrlq  $6, %ymm6, %ymm6
        mulxq    -80(%r15), %r10, %r13
        movq     -88(%r14), %rdx
        vmovdqu 5184(%rdi), %ymm7
        mulxq    -96(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsrlq  $6, %ymm7, %ymm7
        mulxq    -88(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqu 5248(%rdi), %ymm8
        addq    %rdx, %rdx
        mulxq    -80(%r15), %rax, %rbx
        vpsrlq  $6, %ymm8, %ymm8
        addq    %rax, %r8
        adcq    %rbx, %r11
        movq     -80(%r14), %rdx
        vmovdqu 5312(%rdi), %ymm9
        mulxq    -96(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsrlq  $6, %ymm9, %ymm9
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    -88(%r15), %rax, %rbx
        vmovdqu 5376(%rdi), %ymm10
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    -80(%r15), %rax, %rbx
        vpsrlq  $6, %ymm10, %ymm10
        addq    %rax, %r9
        adcq    %rbx, %r12
        vmovdqu 5440(%rdi), %ymm11
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        vpsrlq  $6, %ymm11, %ymm11
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        vpsubq  %ymm6, %ymm10, %ymm2
        movq    %r13,  -80(%rsi)
        movq     -64(%r14), %rdx
        mulxq    -64(%r15), %r8, %r11
        vpsubq  %ymm8, %ymm2, %ymm2
        mulxq    -56(%r15), %r9, %r12
        mulxq    -48(%r15), %r10, %r13
        movq     -56(%r14), %rdx
        vpaddq  %ymm7, %ymm2, %ymm2
        mulxq    -64(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  5344(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r12
        mulxq    -56(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsubq  5152(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    -48(%r15), %rax, %rbx
        vpsubq  5216(%rdi), %ymm2, %ymm2
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 5280(%rdi), %ymm3
        movq     -48(%r14), %rdx
        mulxq    -64(%r15), %rax, %rbx
        addq    %rax, %r10
        vpermq  $0xd2, %ymm3, %ymm3
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        mulxq    -56(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  %ymm3, %ymm2, %ymm2
        mulxq    -48(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsubq  %ymm6, %ymm9, %ymm1
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vpsubq  %ymm7, %ymm1, %ymm1
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vpaddq  5152(%rdi), %ymm1, %ymm1
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        vpaddq  5472(%rdi), %ymm8, %ymm3
        mulxq    -32(%r15), %r8, %r11
        mulxq    -24(%r15), %r9, %r12
        mulxq    -16(%r15), %r10, %r13
        vpsubq  5216(%rdi), %ymm3, %ymm3
        movq     -24(%r14), %rdx
        mulxq    -32(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsubq  5280(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r12
        mulxq    -24(%r15), %rax, %rbx
        vpermq  $0xd2, %ymm3, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        mulxq    -16(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  %ymm3, %ymm1, %ymm1
        movq     -16(%r14), %rdx
        mulxq    -32(%r15), %rax, %rbx
        vpsubq  %ymm7, %ymm11, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsubq  %ymm8, %ymm3, %ymm3
        mulxq    -24(%r15), %rax, %rbx
        addq    %rax, %r8
        vpaddq  5408(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r11
        mulxq    -16(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsubq  5152(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r12
        movq    %r8,  0(%rsi)
        movq    %r11,  32(%rsi)
        vpsubq  5280(%rdi), %ymm3, %ymm3
        movq    %r9,  8(%rsi)
        movq    %r12,  40(%rsi)
        vpaddq  5216(%rdi), %ymm3, %ymm3
        movq    %r10,  16(%rsi)
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq    0(%r15), %r8, %r11
        mulxq    8(%r15), %r9, %r12
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        mulxq    16(%r15), %r10, %r13
        movq     8(%r14), %rdx
        mulxq    0(%r15), %rax, %rbx
        vpaddq  %ymm3, %ymm6, %ymm0
        addq    %rax, %r9
        adcq    %rbx, %r12
        mulxq    8(%r15), %rax, %rbx
        vpsubq  1920(%rdi), %ymm0, %ymm0
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsubq  1952(%rdi), %ymm1, %ymm1
        addq    %rdx, %rdx
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsubq  1984(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r11
        movq     16(%r14), %rdx
        vmovdqu 2016(%rdi), %ymm4
        mulxq    0(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsllq  $3, %ymm4, %ymm3
        addq    %rdx, %rdx
        mulxq    8(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsubq  %ymm3, %ymm0, %ymm0
        adcq    %rbx, %r11
        mulxq    16(%r15), %rax, %rbx
        vpsllq  $4, %ymm4, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq    %r8,  64(%rsi)
        vpsubq  %ymm3, %ymm0, %ymm0
        movq    %r11,  96(%rsi)
        movq    %r9,  72(%rsi)
        movq    %r12,  104(%rsi)
        vmovdqu 2048(%rdi), %ymm4
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vpsllq  $3, %ymm4, %ymm3
        addq    $256, %rsi
        movq     32(%r14), %rdx
        mulxq    32(%r15), %r8, %r11
        vpsubq  %ymm3, %ymm1, %ymm1
        mulxq    40(%r15), %r9, %r12
        mulxq    48(%r15), %r10, %r13
        vpsllq  $4, %ymm4, %ymm3
        movq     40(%r14), %rdx
        mulxq    32(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsubq  %ymm3, %ymm1, %ymm1
        adcq    %rbx, %r12
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r10
        vmovdqu 2080(%rdi), %ymm4
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsllq  $3, %ymm4, %ymm3
        mulxq    48(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsubq  %ymm3, %ymm2, %ymm2
        movq     48(%r14), %rdx
        mulxq    32(%r15), %rax, %rbx
        vpsllq  $4, %ymm4, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsubq  %ymm3, %ymm2, %ymm2
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  6528(%rdi), %ymm0, %ymm0
        mulxq    48(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  6560(%rdi), %ymm1, %ymm1
        adcq    %rbx, %r12
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vpaddq  6592(%rdi), %ymm2, %ymm2
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        vpsrlq  $58, %ymm0, %ymm3
        movq    %r13,  -80(%rsi)
        movq     64(%r14), %rdx
        vpand   5888(%rdi), %ymm0, %ymm0
        mulxq    64(%r15), %r8, %r11
        mulxq    72(%r15), %r9, %r12
        mulxq    80(%r15), %r10, %r13
        vpsrlq  $58, %ymm1, %ymm4
        movq     72(%r14), %rdx
        mulxq    64(%r15), %rax, %rbx
        vpand   5888(%rdi), %ymm1, %ymm1
        addq    %rax, %r9
        adcq    %rbx, %r12
        mulxq    72(%r15), %rax, %rbx
        vpsrlq  $58, %ymm2, %ymm5
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpand   5888(%rdi), %ymm2, %ymm2
        mulxq    80(%r15), %rax, %rbx
        addq    %rax, %r8
        vpaddq  %ymm3, %ymm1, %ymm1
        adcq    %rbx, %r11
        movq     80(%r14), %rdx
        mulxq    64(%r15), %rax, %rbx
        vpaddq  %ymm4, %ymm2, %ymm2
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpermq  $0xd2, %ymm5, %ymm5
        addq    %rdx, %rdx
        mulxq    72(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        adcq    %rbx, %r11
        mulxq    80(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  %ymm5, %ymm0, %ymm0
        adcq    %rbx, %r12
        movq    %r8,  -64(%rsi)
        vmovdqu %ymm0, 768(%rdi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vmovdqu %ymm1, 800(%rdi)
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm2, 832(%rdi)
        leaq    3488(%rdi), %r14
        leaq    3104(%rdi), %r15
        vmovdqu 2016(%rdi), %ymm0
        leaq    4480(%rdi), %rsi
        vmovdqu 2048(%rdi), %ymm1
        movq     -96(%r14), %rdx
        mulxq    -96(%r15), %r8, %r11
        vmovdqu 2080(%rdi), %ymm2
        mulxq    -88(%r15), %r9, %r12
        vmovdqa %ymm0, %ymm4
        mulxq    -80(%r15), %r10, %r13
        vpsllq  $2, %ymm4, %ymm0
        movq     -88(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        vpsllq  $3, %ymm4, %ymm3
        addq    %rax, %r9
        vpaddq  %ymm3, %ymm0, %ymm0
        adcq    %rbx, %r12
        vmovdqa %ymm1, %ymm4
        mulxq    -88(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsllq  $2, %ymm4, %ymm1
        adcq    %rbx, %r13
        vpsllq  $3, %ymm4, %ymm3
        addq    %rdx, %rdx
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqa %ymm2, %ymm4
        adcq    %rbx, %r11
        vpsllq  $2, %ymm4, %ymm2
        movq     -80(%r14), %rdx
        vpsllq  $3, %ymm4, %ymm3
        mulxq    -96(%r15), %rax, %rbx
        addq    %rax, %r10
        vpaddq  %ymm3, %ymm2, %ymm2
        adcq    %rbx, %r13
        vpsubq  768(%rdi), %ymm0, %ymm0
        addq    %rdx, %rdx
        vpsubq  800(%rdi), %ymm1, %ymm1
        mulxq    -88(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsubq  832(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r11
        vpaddq  5952(%rdi), %ymm0, %ymm0
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  5984(%rdi), %ymm1, %ymm1
        adcq    %rbx, %r12
        vpaddq  6016(%rdi), %ymm2, %ymm2
        movq    %r8,  -128(%rsi)
        vpsrlq  $58, %ymm0, %ymm3
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        vpand   5888(%rdi), %ymm0, %ymm0
        movq    %r12,  -88(%rsi)
        vpsrlq  $58, %ymm1, %ymm4
        movq    %r10,  -112(%rsi)
        vpand   5888(%rdi), %ymm1, %ymm1
        movq    %r13,  -80(%rsi)
        movq     -64(%r14), %rdx
        vpsrlq  $58, %ymm2, %ymm5
        mulxq    -64(%r15), %r8, %r11
        vpand   5888(%rdi), %ymm2, %ymm2
        mulxq    -56(%r15), %r9, %r12
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq    -48(%r15), %r10, %r13
        movq     -56(%r14), %rdx
        vpaddq  %ymm4, %ymm2, %ymm2
        mulxq    -64(%r15), %rax, %rbx
        vpermq  $0xd2, %ymm5, %ymm5
        addq    %rax, %r9
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        adcq    %rbx, %r12
        mulxq    -56(%r15), %rax, %rbx
        vpaddq  %ymm5, %ymm0, %ymm0
        addq    %rax, %r10
        vmovdqu %ymm0, 2112(%rdi)
        adcq    %rbx, %r13
        vmovdqu %ymm1, 2144(%rdi)
        addq    %rdx, %rdx
        mulxq    -48(%r15), %rax, %rbx
        vmovdqu %ymm2, 2176(%rdi)
        addq    %rax, %r8
        vpsllq  $3, %ymm0, %ymm3
        adcq    %rbx, %r11
        movq     -48(%r14), %rdx
        vpsllq  $3, %ymm1, %ymm4
        mulxq    -64(%r15), %rax, %rbx
        vpsllq  $3, %ymm2, %ymm5
        addq    %rax, %r10
        vmovdqu %ymm3, 2816(%rdi)
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu %ymm4, 2848(%rdi)
        mulxq    -56(%r15), %rax, %rbx
        vmovdqu %ymm5, 2880(%rdi)
        addq    %rax, %r8
        vpaddq  %ymm4, %ymm3, %ymm6
        adcq    %rbx, %r11
        mulxq    -48(%r15), %rax, %rbx
        vmovdqu %ymm6, 2912(%rdi)
        addq    %rax, %r9
        vpaddq  %ymm5, %ymm3, %ymm6
        adcq    %rbx, %r12
        vmovdqu %ymm6, 2944(%rdi)
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vpaddq  %ymm5, %ymm4, %ymm6
        movq    %r9,  -56(%rsi)
        vmovdqu %ymm6, 2976(%rdi)
        movq    %r12,  -24(%rsi)
        vmovdqu 5504(%rdi), %ymm6
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vpsrlq  $6, %ymm6, %ymm6
        movq     -32(%r14), %rdx
        vmovdqu 5568(%rdi), %ymm7
        mulxq    -32(%r15), %r8, %r11
        vpsrlq  $6, %ymm7, %ymm7
        mulxq    -24(%r15), %r9, %r12
        mulxq    -16(%r15), %r10, %r13
        vmovdqu 5632(%rdi), %ymm8
        movq     -24(%r14), %rdx
        vpsrlq  $6, %ymm8, %ymm8
        mulxq    -32(%r15), %rax, %rbx
        vmovdqu 5696(%rdi), %ymm9
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsrlq  $6, %ymm9, %ymm9
        mulxq    -24(%r15), %rax, %rbx
        vmovdqu 5760(%rdi), %ymm10
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsrlq  $6, %ymm10, %ymm10
        addq    %rdx, %rdx
        vmovdqu 5824(%rdi), %ymm11
        mulxq    -16(%r15), %rax, %rbx
        vpsrlq  $6, %ymm11, %ymm11
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsubq  %ymm6, %ymm10, %ymm2
        movq     -16(%r14), %rdx
        vpsubq  %ymm8, %ymm2, %ymm2
        mulxq    -32(%r15), %rax, %rbx
        vpaddq  %ymm7, %ymm2, %ymm2
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  5728(%rdi), %ymm2, %ymm2
        addq    %rdx, %rdx
        vpsubq  5536(%rdi), %ymm2, %ymm2
        mulxq    -24(%r15), %rax, %rbx
        vpsubq  5600(%rdi), %ymm2, %ymm2
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 5664(%rdi), %ymm3
        mulxq    -16(%r15), %rax, %rbx
        vpermq  $0xd2, %ymm3, %ymm3
        addq    %rax, %r9
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r12
        movq    %r8,  0(%rsi)
        vpaddq  %ymm3, %ymm2, %ymm2
        movq    %r11,  32(%rsi)
        vpsubq  %ymm6, %ymm9, %ymm1
        movq    %r9,  8(%rsi)
        vpsubq  %ymm7, %ymm1, %ymm1
        movq    %r12,  40(%rsi)
        movq    %r10,  16(%rsi)
        vpaddq  5536(%rdi), %ymm1, %ymm1
        movq    %r13,  48(%rsi)
        vpaddq  5856(%rdi), %ymm8, %ymm3
        movq     0(%r14), %rdx
        mulxq    0(%r15), %r8, %r11
        vpsubq  5600(%rdi), %ymm3, %ymm3
        mulxq    8(%r15), %r9, %r12
        vpsubq  5664(%rdi), %ymm3, %ymm3
        mulxq    16(%r15), %r10, %r13
        vpermq  $0xd2, %ymm3, %ymm3
        movq     8(%r14), %rdx
        mulxq    0(%r15), %rax, %rbx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %rax, %r9
        vpaddq  %ymm3, %ymm1, %ymm1
        adcq    %rbx, %r12
        vpsubq  %ymm7, %ymm11, %ymm3
        mulxq    8(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsubq  %ymm8, %ymm3, %ymm3
        adcq    %rbx, %r13
        vpaddq  5792(%rdi), %ymm3, %ymm3
        addq    %rdx, %rdx
        vpsubq  5536(%rdi), %ymm3, %ymm3
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsubq  5664(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r11
        vpaddq  5600(%rdi), %ymm3, %ymm3
        movq     16(%r14), %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq    0(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r13
        vpaddq  %ymm3, %ymm6, %ymm0
        addq    %rdx, %rdx
        vpaddq  6048(%rdi), %ymm0, %ymm0
        mulxq    8(%r15), %rax, %rbx
        addq    %rax, %r8
        vpaddq  6080(%rdi), %ymm1, %ymm1
        adcq    %rbx, %r11
        vpaddq  6112(%rdi), %ymm2, %ymm2
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsrlq  $58, %ymm0, %ymm3
        adcq    %rbx, %r12
        vpand   5888(%rdi), %ymm0, %ymm0
        movq    %r8,  64(%rsi)
        vpsrlq  $58, %ymm1, %ymm4
        movq    %r11,  96(%rsi)
        movq    %r9,  72(%rsi)
        vpand   5888(%rdi), %ymm1, %ymm1
        movq    %r12,  104(%rsi)
        vpsrlq  $58, %ymm2, %ymm5
        movq    %r10,  80(%rsi)
        vpand   5888(%rdi), %ymm2, %ymm2
        movq    %r13,  112(%rsi)
        addq    $256, %rsi
        vpaddq  %ymm3, %ymm1, %ymm1
        movq     32(%r14), %rdx
        vpaddq  %ymm4, %ymm2, %ymm2
        mulxq    32(%r15), %r8, %r11
        vpermq  $0xd2, %ymm5, %ymm5
        mulxq    40(%r15), %r9, %r12
        mulxq    48(%r15), %r10, %r13
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        movq     40(%r14), %rdx
        vpaddq  %ymm5, %ymm0, %ymm0
        mulxq    32(%r15), %rax, %rbx
        vmovdqu %ymm0, 2208(%rdi)
        addq    %rax, %r9
        adcq    %rbx, %r12
        vmovdqu %ymm1, 2240(%rdi)
        mulxq    40(%r15), %rax, %rbx
        vmovdqu %ymm2, 2272(%rdi)
        addq    %rax, %r10
        vmovdqu 768(%rdi), %ymm0
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu 800(%rdi), %ymm1
        mulxq    48(%r15), %rax, %rbx
        vmovdqu 832(%rdi), %ymm2
        addq    %rax, %r8
        vmovdqa %ymm0, %ymm4
        adcq    %rbx, %r11
        movq     48(%r14), %rdx
        vpsllq  $1, %ymm4, %ymm3
        mulxq    32(%r15), %rax, %rbx
        vpaddq  %ymm3, %ymm0, %ymm0
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqa %ymm1, %ymm4
        addq    %rdx, %rdx
        vpsllq  $1, %ymm4, %ymm3
        mulxq    40(%r15), %rax, %rbx
        vpaddq  %ymm3, %ymm1, %ymm1
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqa %ymm2, %ymm4
        mulxq    48(%r15), %rax, %rbx
        vpsllq  $1, %ymm4, %ymm3
        addq    %rax, %r9
        vpaddq  %ymm3, %ymm2, %ymm2
        adcq    %rbx, %r12
        movq    %r8,  -128(%rsi)
        vpaddq  6144(%rdi), %ymm0, %ymm0
        movq    %r11,  -96(%rsi)
        vpaddq  6176(%rdi), %ymm1, %ymm1
        movq    %r9,  -120(%rsi)
        vpaddq  6208(%rdi), %ymm2, %ymm2
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        vpsrlq  $58, %ymm0, %ymm3
        movq    %r13,  -80(%rsi)
        vpand   5888(%rdi), %ymm0, %ymm0
        movq     64(%r14), %rdx
        vpsrlq  $58, %ymm1, %ymm4
        mulxq    64(%r15), %r8, %r11
        mulxq    72(%r15), %r9, %r12
        vpand   5888(%rdi), %ymm1, %ymm1
        mulxq    80(%r15), %r10, %r13
        vpsrlq  $58, %ymm2, %ymm5
        movq     72(%r14), %rdx
        vpand   5888(%rdi), %ymm2, %ymm2
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  %ymm3, %ymm1, %ymm1
        adcq    %rbx, %r12
        vpaddq  %ymm4, %ymm2, %ymm2
        mulxq    72(%r15), %rax, %rbx
        addq    %rax, %r10
        vpermq  $0xd2, %ymm5, %ymm5
        adcq    %rbx, %r13
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        addq    %rdx, %rdx
        vpaddq  %ymm5, %ymm0, %ymm0
        mulxq    80(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu %ymm0, 2304(%rdi)
        adcq    %rbx, %r11
        vmovdqu %ymm1, 2336(%rdi)
        movq     80(%r14), %rdx
        vmovdqu %ymm2, 2368(%rdi)
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsllq  $3, %ymm0, %ymm3
        adcq    %rbx, %r13
        vpsllq  $3, %ymm1, %ymm4
        addq    %rdx, %rdx
        vpsllq  $3, %ymm2, %ymm5
        mulxq    72(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu %ymm3, 3584(%rdi)
        adcq    %rbx, %r11
        vmovdqu %ymm4, 3616(%rdi)
        mulxq    80(%r15), %rax, %rbx
        vmovdqu %ymm5, 3648(%rdi)
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  %ymm4, %ymm3, %ymm6
        movq    %r8,  -64(%rsi)
        vmovdqu %ymm6, 3680(%rdi)
        movq    %r11,  -32(%rsi)
        vpaddq  %ymm5, %ymm3, %ymm6
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vmovdqu %ymm6, 3712(%rdi)
        movq    %r10,  -48(%rsi)
        vpaddq  %ymm5, %ymm4, %ymm6
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm6, 3744(%rdi)
        leaq    4256(%rdi), %r14
        leaq    2912(%rdi), %r15
        leaq    4864(%rdi), %rsi
        vmovdqu 2112(%rdi), %ymm0
        movq     -96(%r14), %rdx
        mulxq    -96(%r15), %r8, %r11
        vmovdqu 2144(%rdi), %ymm1
        mulxq    -88(%r15), %r9, %r12
        mulxq    -80(%r15), %r10, %r13
        vmovdqu 2176(%rdi), %ymm2
        movq     -88(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        vpaddq  1920(%rdi), %ymm0, %ymm0
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  1952(%rdi), %ymm1, %ymm1
        mulxq    -88(%r15), %rax, %rbx
        addq    %rax, %r10
        vpaddq  1984(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpaddq  6144(%rdi), %ymm0, %ymm0
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  6176(%rdi), %ymm1, %ymm1
        movq     -80(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        vpaddq  6208(%rdi), %ymm2, %ymm2
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsrlq  $58, %ymm0, %ymm3
        addq    %rdx, %rdx
        mulxq    -88(%r15), %rax, %rbx
        vpand   5888(%rdi), %ymm0, %ymm0
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsrlq  $58, %ymm1, %ymm4
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r9
        vpand   5888(%rdi), %ymm1, %ymm1
        adcq    %rbx, %r12
        movq    %r8,  -128(%rsi)
        vpsrlq  $58, %ymm2, %ymm5
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        vpand   5888(%rdi), %ymm2, %ymm2
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vpaddq  %ymm3, %ymm1, %ymm1
        movq     -64(%r14), %rdx
        mulxq    -64(%r15), %r8, %r11
        vpaddq  %ymm4, %ymm2, %ymm2
        mulxq    -56(%r15), %r9, %r12
        mulxq    -48(%r15), %r10, %r13
        vpermq  $0xd2, %ymm5, %ymm5
        movq     -56(%r14), %rdx
        mulxq    -64(%r15), %rax, %rbx
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  %ymm5, %ymm0, %ymm0
        mulxq    -56(%r15), %rax, %rbx
        addq    %rax, %r10
        vmovdqu %ymm0, 2400(%rdi)
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu %ymm1, 2432(%rdi)
        mulxq    -48(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu %ymm2, 2464(%rdi)
        adcq    %rbx, %r11
        movq     -48(%r14), %rdx
        mulxq    -64(%r15), %rax, %rbx
        vpsllq  $3, %ymm0, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsllq  $3, %ymm1, %ymm4
        addq    %rdx, %rdx
        mulxq    -56(%r15), %rax, %rbx
        vpsllq  $3, %ymm2, %ymm5
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu %ymm3, 3200(%rdi)
        mulxq    -48(%r15), %rax, %rbx
        addq    %rax, %r9
        vmovdqu %ymm4, 3232(%rdi)
        adcq    %rbx, %r12
        movq    %r8,  -64(%rsi)
        vmovdqu %ymm5, 3264(%rdi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        vpaddq  %ymm4, %ymm3, %ymm6
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm6, 3296(%rdi)
        movq     -32(%r14), %rdx
        mulxq    -32(%r15), %r8, %r11
        vpaddq  %ymm5, %ymm3, %ymm6
        mulxq    -24(%r15), %r9, %r12
        mulxq    -16(%r15), %r10, %r13
        vmovdqu %ymm6, 3328(%rdi)
        movq     -24(%r14), %rdx
        mulxq    -32(%r15), %rax, %rbx
        vpaddq  %ymm5, %ymm4, %ymm6
        addq    %rax, %r9
        adcq    %rbx, %r12
        vmovdqu %ymm6, 3360(%rdi)
        mulxq    -24(%r15), %rax, %rbx
        addq    %rax, %r10
        vmovdqu 4352(%rdi), %ymm6
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsrlq  $6, %ymm6, %ymm6
        mulxq    -16(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu 4416(%rdi), %ymm7
        adcq    %rbx, %r11
        movq     -16(%r14), %rdx
        mulxq    -32(%r15), %rax, %rbx
        vpsrlq  $6, %ymm7, %ymm7
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqu 4480(%rdi), %ymm8
        addq    %rdx, %rdx
        mulxq    -24(%r15), %rax, %rbx
        vpsrlq  $6, %ymm8, %ymm8
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 4544(%rdi), %ymm9
        mulxq    -16(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsrlq  $6, %ymm9, %ymm9
        adcq    %rbx, %r12
        movq    %r8,  0(%rsi)
        vmovdqu 4608(%rdi), %ymm10
        movq    %r11,  32(%rsi)
        movq    %r9,  8(%rsi)
        vpsrlq  $6, %ymm10, %ymm10
        movq    %r12,  40(%rsi)
        movq    %r10,  16(%rsi)
        vmovdqu 4672(%rdi), %ymm11
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        mulxq    0(%r15), %r8, %r11
        vpsrlq  $6, %ymm11, %ymm11
        mulxq    8(%r15), %r9, %r12
        mulxq    16(%r15), %r10, %r13
        vpsubq  %ymm6, %ymm10, %ymm2
        movq     8(%r14), %rdx
        mulxq    0(%r15), %rax, %rbx
        vpsubq  %ymm8, %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  %ymm7, %ymm2, %ymm2
        mulxq    8(%r15), %rax, %rbx
        addq    %rax, %r10
        vpaddq  4576(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsubq  4384(%rdi), %ymm2, %ymm2
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsubq  4448(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r11
        movq     16(%r14), %rdx
        mulxq    0(%r15), %rax, %rbx
        vmovdqu 4512(%rdi), %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpermq  $0xd2, %ymm3, %ymm3
        addq    %rdx, %rdx
        mulxq    8(%r15), %rax, %rbx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  %ymm3, %ymm2, %ymm2
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsubq  %ymm6, %ymm9, %ymm1
        adcq    %rbx, %r12
        movq    %r8,  64(%rsi)
        vpsubq  %ymm7, %ymm1, %ymm1
        movq    %r11,  96(%rsi)
        movq    %r9,  72(%rsi)
        vpaddq  4384(%rdi), %ymm1, %ymm1
        movq    %r12,  104(%rsi)
        movq    %r10,  80(%rsi)
        vpaddq  4704(%rdi), %ymm8, %ymm3
        movq    %r13,  112(%rsi)
        addq    $256, %rsi
        movq     32(%r14), %rdx
        vpsubq  4448(%rdi), %ymm3, %ymm3
        mulxq    32(%r15), %r8, %r11
        mulxq    40(%r15), %r9, %r12
        vpsubq  4512(%rdi), %ymm3, %ymm3
        mulxq    48(%r15), %r10, %r13
        movq     40(%r14), %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq    32(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r12
        mulxq    40(%r15), %rax, %rbx
        vpaddq  %ymm3, %ymm1, %ymm1
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsubq  %ymm7, %ymm11, %ymm3
        addq    %rdx, %rdx
        mulxq    48(%r15), %rax, %rbx
        vpsubq  %ymm8, %ymm3, %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  4640(%rdi), %ymm3, %ymm3
        movq     48(%r14), %rdx
        mulxq    32(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsubq  4384(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsubq  4512(%rdi), %ymm3, %ymm3
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r8
        vpaddq  4448(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r11
        mulxq    48(%r15), %rax, %rbx
        vpermq  $0xd2, %ymm3, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vpaddq  %ymm3, %ymm6, %ymm0
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        vpaddq  6048(%rdi), %ymm0, %ymm0
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        movq     64(%r14), %rdx
        vpaddq  6080(%rdi), %ymm1, %ymm1
        mulxq    64(%r15), %r8, %r11
        mulxq    72(%r15), %r9, %r12
        vpaddq  6112(%rdi), %ymm2, %ymm2
        mulxq    80(%r15), %r10, %r13
        movq     72(%r14), %rdx
        vpsrlq  $58, %ymm0, %ymm3
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r9
        vpand   5888(%rdi), %ymm0, %ymm0
        adcq    %rbx, %r12
        mulxq    72(%r15), %rax, %rbx
        vpsrlq  $58, %ymm1, %ymm4
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpand   5888(%rdi), %ymm1, %ymm1
        addq    %rdx, %rdx
        mulxq    80(%r15), %rax, %rbx
        vpsrlq  $58, %ymm2, %ymm5
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpand   5888(%rdi), %ymm2, %ymm2
        movq     80(%r14), %rdx
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r10
        vpaddq  %ymm3, %ymm1, %ymm1
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpaddq  %ymm4, %ymm2, %ymm2
        mulxq    72(%r15), %rax, %rbx
        addq    %rax, %r8
        vpermq  $0xd2, %ymm5, %ymm5
        adcq    %rbx, %r11
        mulxq    80(%r15), %rax, %rbx
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  %ymm5, %ymm0, %ymm0
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vmovdqu %ymm0, 480(%rdi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vmovdqu %ymm1, 512(%rdi)
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm2, 544(%rdi)
        leaq    2912(%rdi), %r14
        leaq    3296(%rdi), %r15
        leaq    5248(%rdi), %rsi
        vmovdqu 4736(%rdi), %ymm6
        movq     -96(%r14), %rdx
        mulxq    -96(%r15), %r8, %r11
        mulxq    -88(%r15), %r9, %r12
        vpsrlq  $6, %ymm6, %ymm6
        mulxq    -80(%r15), %r10, %r13
        movq     -88(%r14), %rdx
        vmovdqu 4800(%rdi), %ymm7
        mulxq    -96(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsrlq  $6, %ymm7, %ymm7
        mulxq    -88(%r15), %rax, %rbx
        addq    %rax, %r10
        vmovdqu 4864(%rdi), %ymm8
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    -80(%r15), %rax, %rbx
        vpsrlq  $6, %ymm8, %ymm8
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 4928(%rdi), %ymm9
        movq     -80(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsrlq  $6, %ymm9, %ymm9
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu 4992(%rdi), %ymm10
        mulxq    -88(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsrlq  $6, %ymm10, %ymm10
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r9
        vmovdqu 5056(%rdi), %ymm11
        adcq    %rbx, %r12
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vpsrlq  $6, %ymm11, %ymm11
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        vpsubq  %ymm6, %ymm10, %ymm2
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        movq     -64(%r14), %rdx
        vpsubq  %ymm8, %ymm2, %ymm2
        mulxq    -64(%r15), %r8, %r11
        mulxq    -56(%r15), %r9, %r12
        vpaddq  %ymm7, %ymm2, %ymm2
        mulxq    -48(%r15), %r10, %r13
        movq     -56(%r14), %rdx
        mulxq    -64(%r15), %rax, %rbx
        vpaddq  4960(%rdi), %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsubq  4768(%rdi), %ymm2, %ymm2
        mulxq    -56(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsubq  4832(%rdi), %ymm2, %ymm2
        addq    %rdx, %rdx
        mulxq    -48(%r15), %rax, %rbx
        vmovdqu 4896(%rdi), %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        movq     -48(%r14), %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq    -64(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    -56(%r15), %rax, %rbx
        vpaddq  %ymm3, %ymm2, %ymm2
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsubq  %ymm6, %ymm9, %ymm1
        mulxq    -48(%r15), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsubq  %ymm7, %ymm1, %ymm1
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vpaddq  4768(%rdi), %ymm1, %ymm1
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vpaddq  5088(%rdi), %ymm8, %ymm3
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        vpsubq  4832(%rdi), %ymm3, %ymm3
        mulxq    -32(%r15), %r8, %r11
        mulxq    -24(%r15), %r9, %r12
        mulxq    -16(%r15), %r10, %r13
        vpsubq  4896(%rdi), %ymm3, %ymm3
        movq     -24(%r14), %rdx
        mulxq    -32(%r15), %rax, %rbx
        vpermq  $0xd2, %ymm3, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        mulxq    -24(%r15), %rax, %rbx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  %ymm3, %ymm1, %ymm1
        addq    %rdx, %rdx
        mulxq    -16(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsubq  %ymm7, %ymm11, %ymm3
        adcq    %rbx, %r11
        movq     -16(%r14), %rdx
        vpsubq  %ymm8, %ymm3, %ymm3
        mulxq    -32(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  5024(%rdi), %ymm3, %ymm3
        addq    %rdx, %rdx
        mulxq    -24(%r15), %rax, %rbx
        vpsubq  4768(%rdi), %ymm3, %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    -16(%r15), %rax, %rbx
        vpsubq  4896(%rdi), %ymm3, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  4832(%rdi), %ymm3, %ymm3
        movq    %r8,  0(%rsi)
        movq    %r11,  32(%rsi)
        movq    %r9,  8(%rsi)
        vpermq  $0xd2, %ymm3, %ymm3
        movq    %r12,  40(%rsi)
        movq    %r10,  16(%rsi)
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        mulxq    0(%r15), %r8, %r11
        vpaddq  %ymm3, %ymm6, %ymm0
        mulxq    8(%r15), %r9, %r12
        mulxq    16(%r15), %r10, %r13
        movq     8(%r14), %rdx
        vmovdqu 2208(%rdi), %ymm3
        mulxq    0(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsllq  $2, %ymm3, %ymm3
        adcq    %rbx, %r12
        mulxq    8(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsubq  %ymm3, %ymm0, %ymm0
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu 2240(%rdi), %ymm3
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsllq  $2, %ymm3, %ymm3
        movq     16(%r14), %rdx
        mulxq    0(%r15), %rax, %rbx
        vpsubq  %ymm3, %ymm1, %ymm1
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu 2272(%rdi), %ymm3
        mulxq    8(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsllq  $2, %ymm3, %ymm3
        adcq    %rbx, %r11
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsubq  %ymm3, %ymm2, %ymm2
        adcq    %rbx, %r12
        movq    %r8,  64(%rsi)
        vpaddq  6240(%rdi), %ymm0, %ymm0
        movq    %r11,  96(%rsi)
        movq    %r9,  72(%rsi)
        movq    %r12,  104(%rsi)
        vpaddq  6272(%rdi), %ymm1, %ymm1
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vpaddq  6304(%rdi), %ymm2, %ymm2
        addq    $256, %rsi
        movq     32(%r14), %rdx
        mulxq    32(%r15), %r8, %r11
        vpsrlq  $58, %ymm0, %ymm3
        mulxq    40(%r15), %r9, %r12
        mulxq    48(%r15), %r10, %r13
        vpand   5888(%rdi), %ymm0, %ymm0
        movq     40(%r14), %rdx
        mulxq    32(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsrlq  $58, %ymm1, %ymm4
        adcq    %rbx, %r12
        mulxq    40(%r15), %rax, %rbx
        vpand   5888(%rdi), %ymm1, %ymm1
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsrlq  $58, %ymm2, %ymm5
        mulxq    48(%r15), %rax, %rbx
        addq    %rax, %r8
        vpand   5888(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r11
        movq     48(%r14), %rdx
        mulxq    32(%r15), %rax, %rbx
        vpaddq  %ymm3, %ymm1, %ymm1
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  %ymm4, %ymm2, %ymm2
        addq    %rdx, %rdx
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r8
        vpermq  $0xd2, %ymm5, %ymm5
        adcq    %rbx, %r11
        mulxq    48(%r15), %rax, %rbx
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq    %r8,  -128(%rsi)
        vpaddq  %ymm5, %ymm0, %ymm0
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        vmovdqu %ymm0, 384(%rdi)
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vmovdqu %ymm1, 416(%rdi)
        movq     64(%r14), %rdx
        mulxq    64(%r15), %r8, %r11
        vmovdqu %ymm2, 448(%rdi)
        mulxq    72(%r15), %r9, %r12
        mulxq    80(%r15), %r10, %r13
        movq     72(%r14), %rdx
        vpsllq  $3, %ymm0, %ymm3
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsllq  $3, %ymm1, %ymm4
        adcq    %rbx, %r12
        mulxq    72(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsllq  $3, %ymm2, %ymm5
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vmovdqu %ymm3, 3968(%rdi)
        mulxq    80(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu %ymm4, 4000(%rdi)
        movq     80(%r14), %rdx
        mulxq    64(%r15), %rax, %rbx
        vmovdqu %ymm5, 4032(%rdi)
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpaddq  %ymm4, %ymm3, %ymm6
        mulxq    72(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu %ymm6, 4064(%rdi)
        adcq    %rbx, %r11
        mulxq    80(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  %ymm5, %ymm3, %ymm6
        adcq    %rbx, %r12
        movq    %r8,  -64(%rsi)
        vmovdqu %ymm6, 4096(%rdi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vpaddq  %ymm5, %ymm4, %ymm6
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm6, 4128(%rdi)
        leaq    4064(%rdi), %r14
        leaq    5632(%rdi), %rsi
        vmovdqu 1824(%rdi), %ymm0
        movq     -96(%r14), %rdx
        movq     -88(%r14), %rcx
        vmovdqu 1856(%rdi), %ymm1
        addq    %rcx, %rcx
        vmovdqu 1888(%rdi), %ymm2
        movq     -80(%r14), %r15
        addq    %r15, %r15
        vpaddq  384(%rdi), %ymm0, %ymm0
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpaddq  416(%rdi), %ymm1, %ymm1
        mulxq   %r15, %r10, %r13
        vpaddq  448(%rdi), %ymm2, %ymm2
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vpaddq  6144(%rdi), %ymm0, %ymm0
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  6176(%rdi), %ymm1, %ymm1
        mulxq    -80(%r14), %rax, %rbx
        vpaddq  6208(%rdi), %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsrlq  $58, %ymm0, %ymm3
        movq     -88(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpand   5888(%rdi), %ymm0, %ymm0
        addq    %rax, %r10
        vpsrlq  $58, %ymm1, %ymm4
        adcq    %rbx, %r13
        movq    %r8,  -128(%rsi)
        vpand   5888(%rdi), %ymm1, %ymm1
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        vpsrlq  $58, %ymm2, %ymm5
        movq    %r12,  -88(%rsi)
        vpand   5888(%rdi), %ymm2, %ymm2
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vpaddq  %ymm3, %ymm1, %ymm1
        movq     -64(%r14), %rdx
        movq     -56(%r14), %rcx
        vpaddq  %ymm4, %ymm2, %ymm2
        addq    %rcx, %rcx
        vpermq  $0xd2, %ymm5, %ymm5
        movq     -48(%r14), %r15
        addq    %r15, %r15
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpaddq  %ymm5, %ymm0, %ymm0
        mulxq   %r15, %r10, %r13
        vmovdqu %ymm0, 2496(%rdi)
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vmovdqu %ymm1, 2528(%rdi)
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu %ymm2, 2560(%rdi)
        mulxq    -48(%r14), %rax, %rbx
        vpsllq  $3, %ymm0, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsllq  $3, %ymm1, %ymm4
        movq     -56(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpsllq  $3, %ymm2, %ymm5
        addq    %rax, %r10
        vmovdqu %ymm3, 3776(%rdi)
        adcq    %rbx, %r13
        movq    %r8,  -64(%rsi)
        vmovdqu %ymm4, 3808(%rdi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        vmovdqu %ymm5, 3840(%rdi)
        movq    %r12,  -24(%rsi)
        vpaddq  %ymm4, %ymm3, %ymm6
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm6, 3872(%rdi)
        movq     -32(%r14), %rdx
        movq     -24(%r14), %rcx
        vpaddq  %ymm5, %ymm3, %ymm6
        addq    %rcx, %rcx
        vmovdqu %ymm6, 3904(%rdi)
        movq     -16(%r14), %r15
        addq    %r15, %r15
        vpaddq  %ymm5, %ymm4, %ymm6
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vmovdqu %ymm6, 3936(%rdi)
        mulxq   %r15, %r10, %r13
        vmovdqu 5120(%rdi), %ymm6
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vpsrlq  $6, %ymm6, %ymm6
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 5184(%rdi), %ymm7
        mulxq    -16(%r14), %rax, %rbx
        vpsrlq  $6, %ymm7, %ymm7
        addq    %rax, %r9
        adcq    %rbx, %r12
        vmovdqu 5248(%rdi), %ymm8
        movq     -24(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpsrlq  $6, %ymm8, %ymm8
        addq    %rax, %r10
        vmovdqu 5312(%rdi), %ymm9
        adcq    %rbx, %r13
        movq    %r8,  0(%rsi)
        vpsrlq  $6, %ymm9, %ymm9
        movq    %r11,  32(%rsi)
        movq    %r9,  8(%rsi)
        vmovdqu 5376(%rdi), %ymm10
        movq    %r12,  40(%rsi)
        vpsrlq  $6, %ymm10, %ymm10
        movq    %r10,  16(%rsi)
        movq    %r13,  48(%rsi)
        vmovdqu 5440(%rdi), %ymm11
        movq     0(%r14), %rdx
        movq     8(%r14), %rcx
        vpsrlq  $6, %ymm11, %ymm11
        addq    %rcx, %rcx
        vpsubq  %ymm6, %ymm10, %ymm2
        movq     16(%r14), %r15
        addq    %r15, %r15
        vpsubq  %ymm8, %ymm2, %ymm2
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpaddq  %ymm7, %ymm2, %ymm2
        mulxq   %r15, %r10, %r13
        vpaddq  5344(%rdi), %ymm2, %ymm2
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vpsubq  5152(%rdi), %ymm2, %ymm2
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsubq  5216(%rdi), %ymm2, %ymm2
        mulxq    16(%r14), %rax, %rbx
        vmovdqu 5280(%rdi), %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpermq  $0xd2, %ymm3, %ymm3
        movq     8(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %rax, %r10
        vpaddq  %ymm3, %ymm2, %ymm2
        adcq    %rbx, %r13
        movq    %r8,  64(%rsi)
        vpsubq  %ymm6, %ymm9, %ymm1
        movq    %r11,  96(%rsi)
        movq    %r9,  72(%rsi)
        vpsubq  %ymm7, %ymm1, %ymm1
        movq    %r12,  104(%rsi)
        vpaddq  5152(%rdi), %ymm1, %ymm1
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vpaddq  5472(%rdi), %ymm8, %ymm3
        addq    $256, %rsi
        movq     32(%r14), %rdx
        vpsubq  5216(%rdi), %ymm3, %ymm3
        movq     40(%r14), %rcx
        vpsubq  5280(%rdi), %ymm3, %ymm3
        addq    %rcx, %rcx
        movq     48(%r14), %r15
        vpermq  $0xd2, %ymm3, %ymm3
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        mulxq   %rcx, %r9, %r12
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        vpsubq  %ymm7, %ymm11, %ymm3
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        vpsubq  %ymm8, %ymm3, %ymm3
        adcq    %rbx, %r11
        vpaddq  5408(%rdi), %ymm3, %ymm3
        mulxq    48(%r14), %rax, %rbx
        addq    %rax, %r9
        vpsubq  5152(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r12
        movq     40(%r14), %rdx
        vpsubq  5280(%rdi), %ymm3, %ymm3
        mulxq   %rdx, %rax, %rbx
        vpaddq  5216(%rdi), %ymm3, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpermq  $0xd2, %ymm3, %ymm3
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        movq    %r9,  -120(%rsi)
        vpaddq  %ymm3, %ymm6, %ymm0
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        vpaddq  6048(%rdi), %ymm0, %ymm0
        movq    %r13,  -80(%rsi)
        movq     64(%r14), %rdx
        vpaddq  6080(%rdi), %ymm1, %ymm1
        movq     72(%r14), %rcx
        vpaddq  6112(%rdi), %ymm2, %ymm2
        addq    %rcx, %rcx
        movq     80(%r14), %r15
        vpsrlq  $58, %ymm0, %ymm3
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        vpand   5888(%rdi), %ymm0, %ymm0
        mulxq   %rcx, %r9, %r12
        vpsrlq  $58, %ymm1, %ymm4
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        vpand   5888(%rdi), %ymm1, %ymm1
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        vpsrlq  $58, %ymm2, %ymm5
        adcq    %rbx, %r11
        vpand   5888(%rdi), %ymm2, %ymm2
        mulxq    80(%r14), %rax, %rbx
        addq    %rax, %r9
        vpaddq  %ymm3, %ymm1, %ymm1
        adcq    %rbx, %r12
        movq     72(%r14), %rdx
        vpaddq  %ymm4, %ymm2, %ymm2
        mulxq   %rdx, %rax, %rbx
        vpermq  $0xd2, %ymm5, %ymm5
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vpaddq  %ymm5, %ymm0, %ymm0
        movq    %r9,  -56(%rsi)
        vmovdqu %ymm0, 2592(%rdi)
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vmovdqu %ymm1, 2624(%rdi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm2, 2656(%rdi)
        leaq    3872(%rdi), %r14
        leaq    4480(%rdi), %rsi
        movq     -96(%r14), %rdx
        vmovdqu 5504(%rdi), %ymm6
        movq     -88(%r14), %rcx
        addq    %rcx, %rcx
        vpsrlq  $6, %ymm6, %ymm6
        movq     -80(%r14), %r15
        addq    %r15, %r15
        vmovdqu 5568(%rdi), %ymm7
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpsrlq  $6, %ymm7, %ymm7
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vmovdqu 5632(%rdi), %ymm8
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsrlq  $6, %ymm8, %ymm8
        mulxq    -80(%r14), %rax, %rbx
        addq    %rax, %r9
        vmovdqu 5696(%rdi), %ymm9
        adcq    %rbx, %r12
        movq     -88(%r14), %rdx
        vpsrlq  $6, %ymm9, %ymm9
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        vmovdqu 5760(%rdi), %ymm10
        adcq    %rbx, %r13
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vpsrlq  $6, %ymm10, %ymm10
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        vmovdqu 5824(%rdi), %ymm11
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vpsrlq  $6, %ymm11, %ymm11
        movq     -64(%r14), %rdx
        movq     -56(%r14), %rcx
        vpsubq  %ymm6, %ymm10, %ymm2
        addq    %rcx, %rcx
        movq     -48(%r14), %r15
        addq    %r15, %r15
        vpsubq  %ymm8, %ymm2, %ymm2
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        vpaddq  %ymm7, %ymm2, %ymm2
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        vpaddq  5728(%rdi), %ymm2, %ymm2
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        vpsubq  5536(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r11
        mulxq    -48(%r14), %rax, %rbx
        vpsubq  5600(%rdi), %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     -56(%r14), %rdx
        vmovdqu 5664(%rdi), %ymm3
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        vpermq  $0xd2, %ymm3, %ymm3
        adcq    %rbx, %r13
        movq    %r8,  -64(%rsi)
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        vpaddq  %ymm3, %ymm2, %ymm2
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vpsubq  %ymm6, %ymm9, %ymm1
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        movq     -24(%r14), %rcx
        vpsubq  %ymm7, %ymm1, %ymm1
        addq    %rcx, %rcx
        movq     -16(%r14), %r15
        vpaddq  5536(%rdi), %ymm1, %ymm1
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        vpaddq  5856(%rdi), %ymm8, %ymm3
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vpsubq  5600(%rdi), %ymm3, %ymm3
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        vpsubq  5664(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r11
        mulxq    -16(%r14), %rax, %rbx
        vpermq  $0xd2, %ymm3, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        movq     -24(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpaddq  %ymm3, %ymm1, %ymm1
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsubq  %ymm7, %ymm11, %ymm3
        movq    %r8,  0(%rsi)
        movq    %r11,  32(%rsi)
        movq    %r9,  8(%rsi)
        vpsubq  %ymm8, %ymm3, %ymm3
        movq    %r12,  40(%rsi)
        movq    %r10,  16(%rsi)
        vpaddq  5792(%rdi), %ymm3, %ymm3
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        vpsubq  5536(%rdi), %ymm3, %ymm3
        movq     8(%r14), %rcx
        addq    %rcx, %rcx
        vpsubq  5664(%rdi), %ymm3, %ymm3
        movq     16(%r14), %r15
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        vpaddq  5600(%rdi), %ymm3, %ymm3
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vpermq  $0xd2, %ymm3, %ymm3
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpaddq  %ymm3, %ymm6, %ymm0
        mulxq    16(%r14), %rax, %rbx
        addq    %rax, %r9
        vpaddq  6048(%rdi), %ymm0, %ymm0
        adcq    %rbx, %r12
        movq     8(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpaddq  6080(%rdi), %ymm1, %ymm1
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  6112(%rdi), %ymm2, %ymm2
        movq    %r8,  64(%rsi)
        movq    %r11,  96(%rsi)
        vpsrlq  $58, %ymm0, %ymm3
        movq    %r9,  72(%rsi)
        movq    %r12,  104(%rsi)
        vpand   5888(%rdi), %ymm0, %ymm0
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vpsrlq  $58, %ymm1, %ymm4
        addq    $256, %rsi
        movq     32(%r14), %rdx
        movq     40(%r14), %rcx
        vpand   5888(%rdi), %ymm1, %ymm1
        addq    %rcx, %rcx
        movq     48(%r14), %r15
        vpsrlq  $58, %ymm2, %ymm5
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        vpand   5888(%rdi), %ymm2, %ymm2
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vpaddq  %ymm3, %ymm1, %ymm1
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        vpaddq  %ymm4, %ymm2, %ymm2
        adcq    %rbx, %r11
        mulxq    48(%r14), %rax, %rbx
        vpermq  $0xd2, %ymm5, %ymm5
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        movq     40(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vpaddq  %ymm5, %ymm0, %ymm0
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqu %ymm0, 288(%rdi)
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        vmovdqu %ymm1, 320(%rdi)
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        vmovdqu %ymm2, 352(%rdi)
        movq    %r13,  -80(%rsi)
        movq     64(%r14), %rdx
        vpsllq  $4, %ymm0, %ymm3
        movq     72(%r14), %rcx
        addq    %rcx, %rcx
        vpsllq  $4, %ymm1, %ymm4
        movq     80(%r14), %r15
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        vpsllq  $4, %ymm2, %ymm5
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        vmovdqu %ymm3, 3392(%rdi)
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        vmovdqu %ymm4, 3424(%rdi)
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu %ymm5, 3456(%rdi)
        mulxq    80(%r14), %rax, %rbx
        addq    %rax, %r9
        vpaddq  %ymm4, %ymm3, %ymm6
        adcq    %rbx, %r12
        movq     72(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        vmovdqu %ymm6, 3488(%rdi)
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpaddq  %ymm5, %ymm3, %ymm6
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vmovdqu %ymm6, 3520(%rdi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vpaddq  %ymm5, %ymm4, %ymm6
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm6, 3552(%rdi)
        leaq    3680(%rdi), %r14
        leaq    3488(%rdi), %r15
        leaq    4864(%rdi), %rsi
        vmovdqu 4352(%rdi), %ymm6
        movq     -96(%r14), %rdx
        mulxq    -96(%r15), %r8, %r11
        vpsrlq  $6, %ymm6, %ymm6
        mulxq    -88(%r15), %r9, %r12
        mulxq    -80(%r15), %r10, %r13
        vmovdqu 4416(%rdi), %ymm7
        movq     -88(%r14), %rdx
        mulxq    -96(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsrlq  $6, %ymm7, %ymm7
        adcq    %rbx, %r12
        mulxq    -88(%r15), %rax, %rbx
        vmovdqu 4480(%rdi), %ymm8
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsrlq  $6, %ymm8, %ymm8
        addq    %rdx, %rdx
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r8
        vmovdqu 4544(%rdi), %ymm9
        adcq    %rbx, %r11
        movq     -80(%r14), %rdx
        vpsrlq  $6, %ymm9, %ymm9
        mulxq    -96(%r15), %rax, %rbx
        addq    %rax, %r10
        vmovdqu 4608(%rdi), %ymm10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    -88(%r15), %rax, %rbx
        vpsrlq  $6, %ymm10, %ymm10
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 4672(%rdi), %ymm11
        mulxq    -80(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsrlq  $6, %ymm11, %ymm11
        adcq    %rbx, %r12
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        vpsubq  %ymm6, %ymm10, %ymm2
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        vpsubq  %ymm8, %ymm2, %ymm2
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vpaddq  %ymm7, %ymm2, %ymm2
        movq     -64(%r14), %rdx
        mulxq    -64(%r15), %r8, %r11
        mulxq    -56(%r15), %r9, %r12
        vpaddq  4576(%rdi), %ymm2, %ymm2
        mulxq    -48(%r15), %r10, %r13
        movq     -56(%r14), %rdx
        vpsubq  4384(%rdi), %ymm2, %ymm2
        mulxq    -64(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsubq  4448(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r12
        mulxq    -56(%r15), %rax, %rbx
        addq    %rax, %r10
        vmovdqu 4512(%rdi), %ymm3
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq    -48(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        adcq    %rbx, %r11
        movq     -48(%r14), %rdx
        mulxq    -64(%r15), %rax, %rbx
        vpaddq  %ymm3, %ymm2, %ymm2
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsubq  %ymm6, %ymm9, %ymm1
        addq    %rdx, %rdx
        mulxq    -56(%r15), %rax, %rbx
        vpsubq  %ymm7, %ymm1, %ymm1
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    -48(%r15), %rax, %rbx
        vpaddq  4384(%rdi), %ymm1, %ymm1
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpaddq  4704(%rdi), %ymm8, %ymm3
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vpsubq  4448(%rdi), %ymm3, %ymm3
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        vpsubq  4512(%rdi), %ymm3, %ymm3
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        vpermq  $0xd2, %ymm3, %ymm3
        mulxq    -32(%r15), %r8, %r11
        mulxq    -24(%r15), %r9, %r12
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        mulxq    -16(%r15), %r10, %r13
        movq     -24(%r14), %rdx
        mulxq    -32(%r15), %rax, %rbx
        vpaddq  %ymm3, %ymm1, %ymm1
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsubq  %ymm7, %ymm11, %ymm3
        mulxq    -24(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsubq  %ymm8, %ymm3, %ymm3
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    -16(%r15), %rax, %rbx
        vpaddq  4640(%rdi), %ymm3, %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsubq  4384(%rdi), %ymm3, %ymm3
        movq     -16(%r14), %rdx
        mulxq    -32(%r15), %rax, %rbx
        vpsubq  4512(%rdi), %ymm3, %ymm3
        addq    %rax, %r10
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpaddq  4448(%rdi), %ymm3, %ymm3
        mulxq    -24(%r15), %rax, %rbx
        addq    %rax, %r8
        vpermq  $0xd2, %ymm3, %ymm3
        adcq    %rbx, %r11
        mulxq    -16(%r15), %rax, %rbx
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq    %r8,  0(%rsi)
        vpaddq  %ymm3, %ymm6, %ymm0
        movq    %r11,  32(%rsi)
        movq    %r9,  8(%rsi)
        vpsubq  768(%rdi), %ymm0, %ymm0
        movq    %r12,  40(%rsi)
        movq    %r10,  16(%rsi)
        vpsubq  800(%rdi), %ymm1, %ymm1
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        mulxq    0(%r15), %r8, %r11
        vpsubq  832(%rdi), %ymm2, %ymm2
        mulxq    8(%r15), %r9, %r12
        mulxq    16(%r15), %r10, %r13
        vpsubq  1920(%rdi), %ymm0, %ymm0
        movq     8(%r14), %rdx
        mulxq    0(%r15), %rax, %rbx
        vpsubq  1952(%rdi), %ymm1, %ymm1
        addq    %rax, %r9
        adcq    %rbx, %r12
        mulxq    8(%r15), %rax, %rbx
        vpsubq  1984(%rdi), %ymm2, %ymm2
        addq    %rax, %r10
        adcq    %rbx, %r13
        vmovdqu 2016(%rdi), %ymm4
        addq    %rdx, %rdx
        mulxq    16(%r15), %rax, %rbx
        vpsllq  $3, %ymm4, %ymm3
        addq    %rax, %r8
        adcq    %rbx, %r11
        movq     16(%r14), %rdx
        vpsubq  %ymm3, %ymm0, %ymm0
        mulxq    0(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsllq  $4, %ymm4, %ymm3
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsubq  %ymm3, %ymm0, %ymm0
        mulxq    8(%r15), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        vmovdqu 2048(%rdi), %ymm4
        mulxq    16(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsllq  $3, %ymm4, %ymm3
        adcq    %rbx, %r12
        movq    %r8,  64(%rsi)
        vpsubq  %ymm3, %ymm1, %ymm1
        movq    %r11,  96(%rsi)
        movq    %r9,  72(%rsi)
        movq    %r12,  104(%rsi)
        vpsllq  $4, %ymm4, %ymm3
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        vpsubq  %ymm3, %ymm1, %ymm1
        addq    $256, %rsi
        movq     32(%r14), %rdx
        vmovdqu 2080(%rdi), %ymm4
        mulxq    32(%r15), %r8, %r11
        mulxq    40(%r15), %r9, %r12
        mulxq    48(%r15), %r10, %r13
        vpsllq  $3, %ymm4, %ymm3
        movq     40(%r14), %rdx
        mulxq    32(%r15), %rax, %rbx
        vpsubq  %ymm3, %ymm2, %ymm2
        addq    %rax, %r9
        adcq    %rbx, %r12
        vpsllq  $4, %ymm4, %ymm3
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsubq  %ymm3, %ymm2, %ymm2
        addq    %rdx, %rdx
        mulxq    48(%r15), %rax, %rbx
        vpsubq  288(%rdi), %ymm0, %ymm0
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsubq  320(%rdi), %ymm1, %ymm1
        movq     48(%r14), %rdx
        mulxq    32(%r15), %rax, %rbx
        addq    %rax, %r10
        vpsubq  352(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        vpsubq  2592(%rdi), %ymm0, %ymm0
        mulxq    40(%r15), %rax, %rbx
        addq    %rax, %r8
        vpsubq  2624(%rdi), %ymm1, %ymm1
        adcq    %rbx, %r11
        mulxq    48(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsubq  2656(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r12
        movq    %r8,  -128(%rsi)
        vpaddq  6624(%rdi), %ymm0, %ymm0
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        vpaddq  6656(%rdi), %ymm1, %ymm1
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        vpaddq  6688(%rdi), %ymm2, %ymm2
        movq     64(%r14), %rdx
        mulxq    64(%r15), %r8, %r11
        vpsrlq  $58, %ymm0, %ymm3
        mulxq    72(%r15), %r9, %r12
        mulxq    80(%r15), %r10, %r13
        vpand   5888(%rdi), %ymm0, %ymm0
        movq     72(%r14), %rdx
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r9
        vpsrlq  $58, %ymm1, %ymm4
        adcq    %rbx, %r12
        mulxq    72(%r15), %rax, %rbx
        vpand   5888(%rdi), %ymm1, %ymm1
        addq    %rax, %r10
        adcq    %rbx, %r13
        vpsrlq  $58, %ymm2, %ymm5
        addq    %rdx, %rdx
        mulxq    80(%r15), %rax, %rbx
        addq    %rax, %r8
        vpand   5888(%rdi), %ymm2, %ymm2
        adcq    %rbx, %r11
        movq     80(%r14), %rdx
        vpaddq  %ymm3, %ymm1, %ymm1
        mulxq    64(%r15), %rax, %rbx
        addq    %rax, %r10
        vpaddq  %ymm4, %ymm2, %ymm2
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq    72(%r15), %rax, %rbx
        vpermq  $0xd2, %ymm5, %ymm5
        addq    %rax, %r8
        adcq    %rbx, %r11
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        mulxq    80(%r15), %rax, %rbx
        addq    %rax, %r9
        vpaddq  %ymm5, %ymm0, %ymm0
        adcq    %rbx, %r12
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        vmovdqu %ymm0, 2688(%rdi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        vmovdqu %ymm1, 2720(%rdi)
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu %ymm2, 2752(%rdi)
        vmovdqu 2688(%rdi), %ymm0
        vmovdqu 2720(%rdi), %ymm1
        vmovdqu 2752(%rdi), %ymm2
        vpand   6720(%rdi), %ymm1, %ymm3
        vpand   6720(%rdi), %ymm2, %ymm4
        vpermq  $0xc9, %ymm0, %ymm5
        vpand   6720(%rdi), %ymm5, %ymm5
        vpsrlq  $1, %ymm0, %ymm0
        vpsrlq  $1, %ymm1, %ymm1
        vpsrlq  $1, %ymm2, %ymm2
        vpsllq  $57, %ymm3, %ymm3
        vpsllq  $57, %ymm4, %ymm4
        vpsllvq 6752(%rdi), %ymm5, %ymm5
        vpaddq  %ymm3, %ymm0, %ymm0
        vpaddq  %ymm4, %ymm1, %ymm1
        vpaddq  %ymm5, %ymm2, %ymm2
        vmovdqu %ymm0, (%rdi)
        vmovdqu %ymm1, 32(%rdi)
        vmovdqu %ymm2, 64(%rdi)
        vpsllq  $3, %ymm0, %ymm3
        vpsllq  $3, %ymm1, %ymm4
        vpsllq  $3, %ymm2, %ymm5
        vmovdqu %ymm3, 3008(%rdi)
        vmovdqu %ymm4, 3040(%rdi)
        vmovdqu %ymm5, 3072(%rdi)
        vpaddq  %ymm4, %ymm3, %ymm6
        vmovdqu %ymm6, 3104(%rdi)
        vpaddq  %ymm5, %ymm3, %ymm6
        vmovdqu %ymm6, 3136(%rdi)
        vpaddq  %ymm5, %ymm4, %ymm6
        vmovdqu %ymm6, 3168(%rdi)
        leaq    3104(%rdi), %r14
        leaq    5248(%rdi), %rsi
        movq     -96(%r14), %rdx
        movq     -88(%r14), %rcx
        addq    %rcx, %rcx
        movq     -80(%r14), %r15
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    -80(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     -88(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        movq     -64(%r14), %rdx
        movq     -56(%r14), %rcx
        addq    %rcx, %rcx
        movq     -48(%r14), %r15
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    -48(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     -56(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        movq     -32(%r14), %rdx
        movq     -24(%r14), %rcx
        addq    %rcx, %rcx
        movq     -16(%r14), %r15
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    -16(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     -24(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  0(%rsi)
        movq    %r11,  32(%rsi)
        movq    %r9,  8(%rsi)
        movq    %r12,  40(%rsi)
        movq    %r10,  16(%rsi)
        movq    %r13,  48(%rsi)
        movq     0(%r14), %rdx
        movq     8(%r14), %rcx
        addq    %rcx, %rcx
        movq     16(%r14), %r15
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    16(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     8(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  64(%rsi)
        movq    %r11,  96(%rsi)
        movq    %r9,  72(%rsi)
        movq    %r12,  104(%rsi)
        movq    %r10,  80(%rsi)
        movq    %r13,  112(%rsi)
        addq    $256, %rsi
        movq     32(%r14), %rdx
        movq     40(%r14), %rcx
        addq    %rcx, %rcx
        movq     48(%r14), %r15
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    48(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     40(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  -128(%rsi)
        movq    %r11,  -96(%rsi)
        movq    %r9,  -120(%rsi)
        movq    %r12,  -88(%rsi)
        movq    %r10,  -112(%rsi)
        movq    %r13,  -80(%rsi)
        movq     64(%r14), %rdx
        movq     72(%r14), %rcx
        addq    %rcx, %rcx
        movq     80(%r14), %r15
        addq    %r15, %r15
        mulxq   %rdx, %r8, %r11
        mulxq   %rcx, %r9, %r12
        mulxq   %r15, %r10, %r13
        movq    %r15, %rdx
        mulxq   %rcx, %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r11
        mulxq    80(%r14), %rax, %rbx
        addq    %rax, %r9
        adcq    %rbx, %r12
        movq     72(%r14), %rdx
        mulxq   %rdx, %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r13
        movq    %r8,  -64(%rsi)
        movq    %r11,  -32(%rsi)
        movq    %r9,  -56(%rsi)
        movq    %r12,  -24(%rsi)
        movq    %r10,  -48(%rsi)
        movq    %r13,  -16(%rsi)
        vmovdqu 5120(%rdi), %ymm6
        vpsrlq  $6, %ymm6, %ymm6
        vmovdqu 5184(%rdi), %ymm7
        vpsrlq  $6, %ymm7, %ymm7
        vmovdqu 5248(%rdi), %ymm8
        vpsrlq  $6, %ymm8, %ymm8
        vmovdqu 5312(%rdi), %ymm9
        vpsrlq  $6, %ymm9, %ymm9
        vmovdqu 5376(%rdi), %ymm10
        vpsrlq  $6, %ymm10, %ymm10
        vmovdqu 5440(%rdi), %ymm11
        vpsrlq  $6, %ymm11, %ymm11
        vpsubq  %ymm6, %ymm10, %ymm2
        vpsubq  %ymm8, %ymm2, %ymm2
        vpaddq  %ymm7, %ymm2, %ymm2
        vpaddq  5344(%rdi), %ymm2, %ymm2
        vpsubq  5152(%rdi), %ymm2, %ymm2
        vpsubq  5216(%rdi), %ymm2, %ymm2
        vmovdqu 5280(%rdi), %ymm3
        vpermq  $0xd2, %ymm3, %ymm3
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        vpaddq  %ymm3, %ymm2, %ymm2
        vpsubq  %ymm6, %ymm9, %ymm1
        vpsubq  %ymm7, %ymm1, %ymm1
        vpaddq  5152(%rdi), %ymm1, %ymm1
        vpaddq  5472(%rdi), %ymm8, %ymm3
        vpsubq  5216(%rdi), %ymm3, %ymm3
        vpsubq  5280(%rdi), %ymm3, %ymm3
        vpermq  $0xd2, %ymm3, %ymm3
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        vpaddq  %ymm3, %ymm1, %ymm1
        vpsubq  %ymm7, %ymm11, %ymm3
        vpsubq  %ymm8, %ymm3, %ymm3
        vpaddq  5408(%rdi), %ymm3, %ymm3
        vpsubq  5152(%rdi), %ymm3, %ymm3
        vpsubq  5280(%rdi), %ymm3, %ymm3
        vpaddq  5216(%rdi), %ymm3, %ymm3
        vpermq  $0xd2, %ymm3, %ymm3
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        vpaddq  %ymm3, %ymm6, %ymm0
        vpaddq  6048(%rdi), %ymm0, %ymm0
        vpaddq  6080(%rdi), %ymm1, %ymm1
        vpaddq  6112(%rdi), %ymm2, %ymm2
        vpsrlq  $58, %ymm0, %ymm3
        vpand   5888(%rdi), %ymm0, %ymm0
        vpsrlq  $58, %ymm1, %ymm4
        vpand   5888(%rdi), %ymm1, %ymm1
        vpsrlq  $58, %ymm2, %ymm5
        vpand   5888(%rdi), %ymm2, %ymm2
        vpaddq  %ymm3, %ymm1, %ymm1
        vpaddq  %ymm4, %ymm2, %ymm2
        vpermq  $0xd2, %ymm5, %ymm5
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        vpaddq  %ymm5, %ymm0, %ymm0
        vmovdqu %ymm0, 96(%rdi)
        vmovdqu %ymm1, 128(%rdi)
        vmovdqu %ymm2, 160(%rdi)
        vmovdqu 4736(%rdi), %ymm6
        vpsrlq  $6, %ymm6, %ymm6
        vmovdqu 4800(%rdi), %ymm7
        vpsrlq  $6, %ymm7, %ymm7
        vmovdqu 4864(%rdi), %ymm8
        vpsrlq  $6, %ymm8, %ymm8
        vmovdqu 4928(%rdi), %ymm9
        vpsrlq  $6, %ymm9, %ymm9
        vmovdqu 4992(%rdi), %ymm10
        vpsrlq  $6, %ymm10, %ymm10
        vmovdqu 5056(%rdi), %ymm11
        vpsrlq  $6, %ymm11, %ymm11
        vpsubq  %ymm6, %ymm10, %ymm2
        vpsubq  %ymm8, %ymm2, %ymm2
        vpaddq  %ymm7, %ymm2, %ymm2
        vpaddq  4960(%rdi), %ymm2, %ymm2
        vpsubq  4768(%rdi), %ymm2, %ymm2
        vpsubq  4832(%rdi), %ymm2, %ymm2
        vmovdqu 4896(%rdi), %ymm3
        vpermq  $0xd2, %ymm3, %ymm3
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        vpaddq  %ymm3, %ymm2, %ymm2
        vpsubq  %ymm6, %ymm9, %ymm1
        vpsubq  %ymm7, %ymm1, %ymm1
        vpaddq  4768(%rdi), %ymm1, %ymm1
        vpaddq  5088(%rdi), %ymm8, %ymm3
        vpsubq  4832(%rdi), %ymm3, %ymm3
        vpsubq  4896(%rdi), %ymm3, %ymm3
        vpermq  $0xd2, %ymm3, %ymm3
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        vpaddq  %ymm3, %ymm1, %ymm1
        vpsubq  %ymm7, %ymm11, %ymm3
        vpsubq  %ymm8, %ymm3, %ymm3
        vpaddq  5024(%rdi), %ymm3, %ymm3
        vpsubq  4768(%rdi), %ymm3, %ymm3
        vpsubq  4896(%rdi), %ymm3, %ymm3
        vpaddq  4832(%rdi), %ymm3, %ymm3
        vpermq  $0xd2, %ymm3, %ymm3
        vpsllvq 5920(%rdi), %ymm3, %ymm3
        vpaddq  %ymm3, %ymm6, %ymm0
        vmovdqu 96(%rdi), %ymm3
        vpsllq  $1, %ymm3, %ymm3
        vpsubq  %ymm3, %ymm0, %ymm0
        vmovdqu 128(%rdi), %ymm3
        vpsllq  $1, %ymm3, %ymm3
        vpsubq  %ymm3, %ymm1, %ymm1
        vmovdqu 160(%rdi), %ymm3
        vpsllq  $1, %ymm3, %ymm3
        vpsubq  %ymm3, %ymm2, %ymm2
        vpaddq  6336(%rdi), %ymm0, %ymm0
        vpaddq  6368(%rdi), %ymm1, %ymm1
        vpaddq  6400(%rdi), %ymm2, %ymm2
        vpsrlq  $58, %ymm0, %ymm3
        vpand   5888(%rdi), %ymm0, %ymm0
        vpsrlq  $58, %ymm1, %ymm4
        vpand   5888(%rdi), %ymm1, %ymm1
        vpsrlq  $58, %ymm2, %ymm5
        vpand   5888(%rdi), %ymm2, %ymm2
        vpaddq  %ymm3, %ymm1, %ymm1
        vpaddq  %ymm4, %ymm2, %ymm2
        vpermq  $0xd2, %ymm5, %ymm5
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        vpaddq  %ymm5, %ymm0, %ymm0
        vmovdqu %ymm0, 192(%rdi)
        vmovdqu %ymm1, 224(%rdi)
        vmovdqu %ymm2, 256(%rdi)
        movq    $58, %r14
        leaq    2032(%rbp), %r15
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
        leaq    8639(%rbp), %rdi
        andq    $-64, %rdi
        movq     432(%rbp), %rax
        movq    %rax,  576(%rdi)
        movq     440(%rbp), %rax
        movq    %rax,  608(%rdi)
        movq     448(%rbp), %rax
        movq    %rax,  640(%rdi)
        movq     456(%rbp), %rax
        movq    %rax,  584(%rdi)
        movq     464(%rbp), %rax
        movq    %rax,  616(%rdi)
        movq     472(%rbp), %rax
        movq    %rax,  648(%rdi)
        movq     480(%rbp), %rax
        movq    %rax,  592(%rdi)
        movq     488(%rbp), %rax
        movq    %rax,  624(%rdi)
        movq     496(%rbp), %rax
        movq    %rax,  656(%rdi)
        vmovdqu 576(%rdi), %ymm0
        vmovdqu 608(%rdi), %ymm1
        vmovdqu 640(%rdi), %ymm2
        vpsrlq  $58, %ymm0, %ymm3
        vpand   5888(%rdi), %ymm0, %ymm0
        vpsrlq  $58, %ymm1, %ymm4
        vpand   5888(%rdi), %ymm1, %ymm1
        vpsrlq  $58, %ymm2, %ymm5
        vpand   5888(%rdi), %ymm2, %ymm2
        vpaddq  %ymm3, %ymm1, %ymm1
        vpaddq  %ymm4, %ymm2, %ymm2
        vpermq  $0xd2, %ymm5, %ymm5
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        vpaddq  %ymm5, %ymm0, %ymm0
        vmovdqu %ymm0, 576(%rdi)
        vmovdqu %ymm1, 608(%rdi)
        vmovdqu %ymm2, 640(%rdi)
        movq     504(%rbp), %rax
        movq    %rax,  672(%rdi)
        movq     512(%rbp), %rax
        movq    %rax,  704(%rdi)
        movq     520(%rbp), %rax
        movq    %rax,  736(%rdi)
        movq     528(%rbp), %rax
        movq    %rax,  680(%rdi)
        movq     536(%rbp), %rax
        movq    %rax,  712(%rdi)
        movq     544(%rbp), %rax
        movq    %rax,  744(%rdi)
        movq     552(%rbp), %rax
        movq    %rax,  688(%rdi)
        movq     560(%rbp), %rax
        movq    %rax,  720(%rdi)
        movq     568(%rbp), %rax
        movq    %rax,  752(%rdi)
        vmovdqu 672(%rdi), %ymm0
        vmovdqu 704(%rdi), %ymm1
        vmovdqu 736(%rdi), %ymm2
        vpsrlq  $58, %ymm0, %ymm3
        vpand   5888(%rdi), %ymm0, %ymm0
        vpsrlq  $58, %ymm1, %ymm4
        vpand   5888(%rdi), %ymm1, %ymm1
        vpsrlq  $58, %ymm2, %ymm5
        vpand   5888(%rdi), %ymm2, %ymm2
        vpaddq  %ymm3, %ymm1, %ymm1
        vpaddq  %ymm4, %ymm2, %ymm2
        vpermq  $0xd2, %ymm5, %ymm5
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        vpaddq  %ymm5, %ymm0, %ymm0
        vmovdqu %ymm0, 672(%rdi)
        vmovdqu %ymm1, 704(%rdi)
        vmovdqu %ymm2, 736(%rdi)
        movq    $58, %r14
        leaq    2032(%rbp), %r15
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_hentry)

// ****************************************************************************
// Local routine: field multiplication z = a * x mod p_521 in radix 2^58
// (Toeplitz 3-way split, 54 word products, MULX). Arguments: %rdi = z,
// %rsi = a, %rcx = x; the 40-word scratch at %rbp + 1584.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_kmul)

        .balign 64
Lp521_jscalarmul_kmul:
        CFI_START
        movq    0x18(%rsi), %r8
        movq    0x20(%rsi), %r9
        movq    0x28(%rsi), %r10
        movq    0x30(%rsi), %r11
        movq    0x38(%rsi), %r12
        movq    0x40(%rsi), %r13
        leaq    (%r10,%r13), %rax
        addq    0x10(%rsi), %rax
        movq    %rax, 0x680(%rbp)
        addq    %r13, %rax
        movq    %rax, 0x668(%rbp)
        addq    %r10, %rax
        movq    %rax, 0x650(%rbp)
        addq    0x10(%rsi), %rax
        movq    %rax, 0x638(%rbp)
        leaq    (%r9,%r12), %rbx
        addq    0x8(%rsi), %rbx
        movq    %rbx, 0x678(%rbp)
        addq    %r12, %rbx
        movq    %rbx, 0x660(%rbp)
        addq    %r9, %rbx
        movq    %rbx, 0x648(%rbp)
        addq    0x8(%rsi), %rbx
        movq    %rbx, 0x630(%rbp)
        leaq    (%r8,%r11), %rdx
        addq    (%rsi), %rdx
        movq    %rdx, 0x670(%rbp)
        addq    %r11, %rdx
        movq    %rdx, 0x658(%rbp)
        addq    %r8, %rdx
        movq    %rdx, 0x640(%rbp)
        movq    0x18(%rcx), %rdx
        subq    0x30(%rcx), %rdx
        addq    -0x80(%r15), %rdx
        addq    %rdx, %rdx
        mulxq   0x30(%rsi), %r8, %r9
        mulxq   0x38(%rsi), %r10, %r11
        mulxq   0x40(%rsi), %r12, %r13
        movq    0x20(%rcx), %rdx
        subq    0x38(%rcx), %rdx
        addq    -0x80(%r15), %rdx
        addq    %rdx, %rdx
        mulxq   0x28(%rsi), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x30(%rsi), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        mulxq   0x38(%rsi), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        movq    0x28(%rcx), %rdx
        subq    0x40(%rcx), %rdx
        addq    -0x78(%r15), %rdx
        addq    %rdx, %rdx
        mulxq   0x20(%rsi), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x28(%rsi), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        mulxq   0x30(%rsi), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        movq    %r8, 0x688(%rbp)
        movq    %r9, 0x690(%rbp)
        movq    %r10, 0x698(%rbp)
        movq    %r11, 0x6a0(%rbp)
        movq    %r12, 0x6a8(%rbp)
        movq    %r13, 0x6b0(%rbp)
        movq    (%rcx), %rdx
        subq    0x30(%rcx), %rdx
        addq    -0x70(%r15), %rdx
        mulxq   (%rsi), %r8, %r9
        mulxq   0x8(%rsi), %r10, %r11
        mulxq   0x10(%rsi), %r12, %r13
        movq    0x8(%rcx), %rdx
        subq    0x38(%rcx), %rdx
        addq    -0x68(%r15), %rdx
        mulxq   (%rsi), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        mulxq   0x8(%rsi), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq   0x40(%rsi), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        movq    0x10(%rcx), %rdx
        subq    0x40(%rcx), %rdx
        addq    -0x60(%r15), %rdx
        mulxq   (%rsi), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq   0x38(%rsi), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x40(%rsi), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        movq    %r8, 0x6b8(%rbp)
        movq    %r9, 0x6c0(%rbp)
        movq    %r10, 0x6c8(%rbp)
        movq    %r11, 0x6d0(%rbp)
        movq    %r12, 0x6d8(%rbp)
        movq    %r13, 0x6e0(%rbp)
        movq    0x30(%rcx), %rdx
        addq    -0x58(%r15), %rdx
        mulxq   0x640(%rbp), %r8, %r9
        mulxq   0x648(%rbp), %r10, %r11
        mulxq   0x650(%rbp), %r12, %r13
        movq    0x38(%rcx), %rdx
        addq    -0x50(%r15), %rdx
        mulxq   0x638(%rbp), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x640(%rbp), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        mulxq   0x648(%rbp), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        movq    0x40(%rcx), %rdx
        addq    -0x48(%r15), %rdx
        mulxq   0x630(%rbp), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x638(%rbp), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        mulxq   0x640(%rbp), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        addq    0x6b8(%rbp), %r8
        adcq    0x6c0(%rbp), %r9
        addq    0x688(%rbp), %r8
        adcq    0x690(%rbp), %r9
        addq    0x6c8(%rbp), %r10
        adcq    0x6d0(%rbp), %r11
        addq    0x698(%rbp), %r10
        adcq    0x6a0(%rbp), %r11
        addq    0x6d8(%rbp), %r12
        adcq    0x6e0(%rbp), %r13
        addq    0x6a8(%rbp), %r12
        adcq    0x6b0(%rbp), %r13
        bzhi    %r14, %r8, %rax
        shrdq   $58, %r9, %r8
        shrq    $58, %r9
        movq    %rax, (%rdi)
        addq    %r8, %r10
        adcq    %r9, %r11
        bzhi    %r14, %r10, %rax
        shrdq   $58, %r11, %r10
        shrq    $58, %r11
        movq    %rax, 0x8(%rdi)
        addq    %r10, %r12
        adcq    %r11, %r13
        bzhi    %r14, %r12, %rax
        shrdq   $58, %r13, %r12
        shrq    $58, %r13
        movq    %rax, 0x10(%rdi)
        movq    %r12, 0x728(%rbp)
        movq    %r13, 0x720(%rbp)
        movq    (%rcx), %rdx
        subq    0x18(%rcx), %rdx
        addq    -0x40(%r15), %rdx
        mulxq   0x18(%rsi), %r8, %r9
        mulxq   0x20(%rsi), %r10, %r11
        mulxq   0x28(%rsi), %r12, %r13
        movq    0x8(%rcx), %rdx
        subq    0x20(%rcx), %rdx
        addq    -0x38(%r15), %rdx
        mulxq   0x10(%rsi), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x18(%rsi), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        mulxq   0x20(%rsi), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        movq    0x10(%rcx), %rdx
        subq    0x28(%rcx), %rdx
        addq    -0x80(%r15), %rdx
        mulxq   0x8(%rsi), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x10(%rsi), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        mulxq   0x18(%rsi), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        movq    %r8, 0x6e8(%rbp)
        movq    %r9, 0x6f0(%rbp)
        movq    %r10, 0x6f8(%rbp)
        movq    %r11, 0x700(%rbp)
        movq    %r12, 0x708(%rbp)
        movq    %r13, 0x710(%rbp)
        movq    0x18(%rcx), %rdx
        addq    -0x30(%r15), %rdx
        mulxq   0x658(%rbp), %r8, %r9
        mulxq   0x660(%rbp), %r10, %r11
        mulxq   0x668(%rbp), %r12, %r13
        movq    0x20(%rcx), %rdx
        addq    -0x28(%r15), %rdx
        mulxq   0x650(%rbp), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x658(%rbp), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        mulxq   0x660(%rbp), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        movq    0x28(%rcx), %rdx
        addq    -0x20(%r15), %rdx
        mulxq   0x648(%rbp), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x650(%rbp), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        mulxq   0x658(%rbp), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        addq    0x6e8(%rbp), %r8
        adcq    0x6f0(%rbp), %r9
        subq    0x688(%rbp), %r8
        sbbq    0x690(%rbp), %r9
        addq    0x6f8(%rbp), %r10
        adcq    0x700(%rbp), %r11
        subq    0x698(%rbp), %r10
        sbbq    0x6a0(%rbp), %r11
        addq    0x708(%rbp), %r12
        adcq    0x710(%rbp), %r13
        subq    0x6a8(%rbp), %r12
        sbbq    0x6b0(%rbp), %r13
        addq    0x728(%rbp), %r8
        adcq    0x720(%rbp), %r9
        bzhi    %r14, %r8, %rax
        shrdq   $58, %r9, %r8
        shrq    $58, %r9
        movq    %rax, 0x18(%rdi)
        addq    %r8, %r10
        adcq    %r9, %r11
        bzhi    %r14, %r10, %rax
        shrdq   $58, %r11, %r10
        shrq    $58, %r11
        movq    %rax, 0x20(%rdi)
        addq    %r10, %r12
        adcq    %r11, %r13
        bzhi    %r14, %r12, %rax
        shrdq   $58, %r13, %r12
        shrq    $58, %r13
        movq    %rax, 0x28(%rdi)
        movq    %r12, 0x728(%rbp)
        movq    %r13, 0x720(%rbp)
        movq    (%rcx), %rdx
        addq    -0x18(%r15), %rdx
        mulxq   0x670(%rbp), %r8, %r9
        mulxq   0x678(%rbp), %r10, %r11
        mulxq   0x680(%rbp), %r12, %r13
        movq    0x8(%rcx), %rdx
        addq    -0x10(%r15), %rdx
        mulxq   0x668(%rbp), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x670(%rbp), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        mulxq   0x678(%rbp), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        movq    0x10(%rcx), %rdx
        addq    -0x8(%r15), %rdx
        mulxq   0x660(%rbp), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x668(%rbp), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        mulxq   0x670(%rbp), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        subq    0x6e8(%rbp), %r8
        sbbq    0x6f0(%rbp), %r9
        subq    0x6b8(%rbp), %r8
        sbbq    0x6c0(%rbp), %r9
        subq    0x6f8(%rbp), %r10
        sbbq    0x700(%rbp), %r11
        subq    0x6c8(%rbp), %r10
        sbbq    0x6d0(%rbp), %r11
        subq    0x708(%rbp), %r12
        sbbq    0x710(%rbp), %r13
        subq    0x6d8(%rbp), %r12
        sbbq    0x6e0(%rbp), %r13
        addq    0x728(%rbp), %r8
        adcq    0x720(%rbp), %r9
        bzhi    %r14, %r8, %rax
        shrdq   $58, %r9, %r8
        shrq    $58, %r9
        movq    %rax, 0x30(%rdi)
        addq    %r8, %r10
        adcq    %r9, %r11
        bzhi    %r14, %r10, %rax
        shrdq   $58, %r11, %r10
        shrq    $58, %r11
        movq    %rax, 0x38(%rdi)
        addq    %r10, %r12
        adcq    %r11, %r13
        movq    %r12, %rax
        shlq    $7, %rax
        shrq    $7, %rax
        shrdq   $57, %r13, %r12
        shrq    $57, %r13
        movq    %rax, 0x40(%rdi)
        bzhi    %r14, %r12, %rax
        shrdq   $58, %r13, %r12
        addq    %rax, (%rdi)
        addq    %r12, 0x8(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_kmul)

// ****************************************************************************
// Local routine: field squaring z = a^2 mod p_521 in radix 2^58 (45 word
// products, MULX). Arguments: %rdi = z, %rsi = a; scratch at %rbp + 1584.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_ksqr)

        .balign 64
Lp521_jscalarmul_ksqr:
        CFI_START
        movq    (%rsi), %rdx
        mulxq   (%rsi), %r8, %r9
        addq    %rdx, %rdx
        mulxq   0x8(%rsi), %r10, %r11
        mulxq   0x10(%rsi), %r12, %r13
        movq    0x28(%rsi), %rdx
        addq    %rdx, %rdx
        mulxq   0x28(%rsi), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        addq    %rdx, %rdx
        mulxq   0x20(%rsi), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x30(%rsi), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        movq    0x38(%rsi), %rdx
        addq    %rdx, %rdx
        addq    %rdx, %rdx
        mulxq   0x10(%rsi), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x18(%rsi), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        mulxq   0x20(%rsi), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        movq    0x40(%rsi), %rdx
        addq    %rdx, %rdx
        addq    %rdx, %rdx
        mulxq   0x8(%rsi), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x10(%rsi), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        mulxq   0x18(%rsi), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        movq    0x30(%rsi), %rdx
        addq    %rdx, %rdx
        addq    %rdx, %rdx
        mulxq   0x18(%rsi), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x20(%rsi), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        movq    0x8(%rsi), %rdx
        mulxq   0x8(%rsi), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        bzhi    %r14, %r8, %rax
        shrdq   $58, %r9, %r8
        shrq    $58, %r9
        movq    %rax, (%rdi)
        addq    %r8, %r10
        adcq    %r9, %r11
        bzhi    %r14, %r10, %rax
        shrdq   $58, %r11, %r10
        shrq    $58, %r11
        movq    %rax, 0x8(%rdi)
        addq    %r10, %r12
        adcq    %r11, %r13
        bzhi    %r14, %r12, %rax
        shrdq   $58, %r13, %r12
        shrq    $58, %r13
        movq    %rax, 0x10(%rdi)
        movq    %r12, %rcx
        movq    %r13, 0x720(%rbp)
        movq    (%rsi), %rdx
        addq    %rdx, %rdx
        mulxq   0x18(%rsi), %r8, %r9
        mulxq   0x20(%rsi), %r10, %r11
        mulxq   0x28(%rsi), %r12, %r13
        movq    0x8(%rsi), %rdx
        addq    %rdx, %rdx
        mulxq   0x10(%rsi), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x18(%rsi), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        mulxq   0x20(%rsi), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        movq    0x38(%rsi), %rdx
        addq    %rdx, %rdx
        mulxq   0x38(%rsi), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        addq    %rdx, %rdx
        mulxq   0x28(%rsi), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x30(%rsi), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        movq    0x40(%rsi), %rdx
        addq    %rdx, %rdx
        addq    %rdx, %rdx
        mulxq   0x20(%rsi), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x28(%rsi), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        mulxq   0x30(%rsi), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        movq    0x10(%rsi), %rdx
        mulxq   0x10(%rsi), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        addq    %rdx, %rdx
        mulxq   0x18(%rsi), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        movq    0x30(%rsi), %rdx
        addq    %rdx, %rdx
        mulxq   0x30(%rsi), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        addq    %rcx, %r8
        adcq    0x720(%rbp), %r9
        bzhi    %r14, %r8, %rax
        shrdq   $58, %r9, %r8
        shrq    $58, %r9
        movq    %rax, 0x18(%rdi)
        addq    %r8, %r10
        adcq    %r9, %r11
        bzhi    %r14, %r10, %rax
        shrdq   $58, %r11, %r10
        shrq    $58, %r11
        movq    %rax, 0x20(%rdi)
        addq    %r10, %r12
        adcq    %r11, %r13
        bzhi    %r14, %r12, %rax
        shrdq   $58, %r13, %r12
        shrq    $58, %r13
        movq    %rax, 0x28(%rdi)
        movq    %r12, %rcx
        movq    %r13, 0x720(%rbp)
        movq    (%rsi), %rdx
        addq    %rdx, %rdx
        mulxq   0x30(%rsi), %r8, %r9
        mulxq   0x38(%rsi), %r10, %r11
        mulxq   0x40(%rsi), %r12, %r13
        movq    0x8(%rsi), %rdx
        addq    %rdx, %rdx
        mulxq   0x28(%rsi), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x30(%rsi), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        mulxq   0x38(%rsi), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        movq    0x10(%rsi), %rdx
        addq    %rdx, %rdx
        mulxq   0x20(%rsi), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        mulxq   0x28(%rsi), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        mulxq   0x30(%rsi), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        movq    0x18(%rsi), %rdx
        mulxq   0x18(%rsi), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        addq    %rdx, %rdx
        mulxq   0x20(%rsi), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        mulxq   0x28(%rsi), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        movq    0x40(%rsi), %rdx
        addq    %rdx, %rdx
        mulxq   0x40(%rsi), %rax, %rbx
        addq    %rax, %r10
        adcq    %rbx, %r11
        addq    %rdx, %rdx
        mulxq   0x38(%rsi), %rax, %rbx
        addq    %rax, %r8
        adcq    %rbx, %r9
        movq    0x20(%rsi), %rdx
        mulxq   0x20(%rsi), %rax, %rbx
        addq    %rax, %r12
        adcq    %rbx, %r13
        addq    %rcx, %r8
        adcq    0x720(%rbp), %r9
        bzhi    %r14, %r8, %rax
        shrdq   $58, %r9, %r8
        shrq    $58, %r9
        movq    %rax, 0x30(%rdi)
        addq    %r8, %r10
        adcq    %r9, %r11
        bzhi    %r14, %r10, %rax
        shrdq   $58, %r11, %r10
        shrq    $58, %r11
        movq    %rax, 0x38(%rdi)
        addq    %r10, %r12
        adcq    %r11, %r13
        movq    %r12, %rax
        shlq    $7, %rax
        shrq    $7, %rax
        shrdq   $57, %r13, %r12
        shrq    $57, %r13
        movq    %rax, 0x40(%rdi)
        bzhi    %r14, %r12, %rax
        shrdq   $58, %r13, %r12
        addq    %rax, (%rdi)
        addq    %r12, 0x8(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_ksqr)

// ****************************************************************************
// Local routine: z = a + b with one parallel carry step. Arguments:
// %rdi = z, %rsi = a, %rdx = b.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_ladd)

        .balign 64
Lp521_jscalarmul_ladd:
        CFI_START
        movq    (%rsi), %r8
        addq    (%rdx), %r8
        movq    0x8(%rsi), %r9
        addq    0x8(%rdx), %r9
        movq    0x10(%rsi), %r10
        addq    0x10(%rdx), %r10
        movq    0x18(%rsi), %r11
        addq    0x18(%rdx), %r11
        movq    0x20(%rsi), %r12
        addq    0x20(%rdx), %r12
        movq    0x28(%rsi), %r13
        addq    0x28(%rdx), %r13
        movq    0x30(%rsi), %rax
        addq    0x30(%rdx), %rax
        movq    0x38(%rsi), %rbx
        addq    0x38(%rdx), %rbx
        movq    0x40(%rsi), %rcx
        addq    0x40(%rdx), %rcx
        movq    %rcx, %rdx
        shrq    $57, %rdx
        shlq    $7, %rcx
        shrq    $7, %rcx
        movq    %rbx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rbx, %rbx
        addq    %rsi, %rcx
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rbx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, (%rdi)
        movq    %r9, 0x8(%rdi)
        movq    %r10, 0x10(%rdi)
        movq    %r11, 0x18(%rdi)
        movq    %r12, 0x20(%rdi)
        movq    %r13, 0x28(%rdi)
        movq    %rax, 0x30(%rdi)
        movq    %rbx, 0x38(%rdi)
        movq    %rcx, 0x40(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_ladd)

// ****************************************************************************
// Local routine: z = a - b + 2p (in limb form) with one parallel carry
// step. Arguments: %rdi = z, %rsi = a, %rdx = b.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_lsub)

        .balign 64
Lp521_jscalarmul_lsub:
        CFI_START
        movq    (%rsi), %r8
        addq    (%r15), %r8
        subq    (%rdx), %r8
        movq    0x8(%rsi), %r9
        addq    (%r15), %r9
        subq    0x8(%rdx), %r9
        movq    0x10(%rsi), %r10
        addq    (%r15), %r10
        subq    0x10(%rdx), %r10
        movq    0x18(%rsi), %r11
        addq    (%r15), %r11
        subq    0x18(%rdx), %r11
        movq    0x20(%rsi), %r12
        addq    (%r15), %r12
        subq    0x20(%rdx), %r12
        movq    0x28(%rsi), %r13
        addq    (%r15), %r13
        subq    0x28(%rdx), %r13
        movq    0x30(%rsi), %rax
        addq    (%r15), %rax
        subq    0x30(%rdx), %rax
        movq    0x38(%rsi), %rbx
        addq    (%r15), %rbx
        subq    0x38(%rdx), %rbx
        movq    0x40(%rsi), %rcx
        addq    0x8(%r15), %rcx
        subq    0x40(%rdx), %rcx
        movq    %rcx, %rdx
        shrq    $57, %rdx
        shlq    $7, %rcx
        shrq    $7, %rcx
        movq    %rbx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rbx, %rbx
        addq    %rsi, %rcx
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rbx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, (%rdi)
        movq    %r9, 0x8(%rdi)
        movq    %r10, 0x10(%rdi)
        movq    %r11, 0x18(%rdi)
        movq    %r12, 0x20(%rdi)
        movq    %r13, 0x28(%rdi)
        movq    %rax, 0x30(%rdi)
        movq    %rbx, 0x38(%rdi)
        movq    %rcx, 0x40(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_lsub)

// ****************************************************************************
// Local routine: copy 9 words from %rsi to %rdi.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_copy9)

        .balign 64
Lp521_jscalarmul_copy9:
        CFI_START
        movq    0(%rsi), %rax
        movq    %rax, 0(%rdi)
        movq    8(%rsi), %rax
        movq    %rax, 8(%rdi)
        movq    16(%rsi), %rax
        movq    %rax, 16(%rdi)
        movq    24(%rsi), %rax
        movq    %rax, 24(%rdi)
        movq    32(%rsi), %rax
        movq    %rax, 32(%rdi)
        movq    40(%rsi), %rax
        movq    %rax, 40(%rdi)
        movq    48(%rsi), %rax
        movq    %rax, 48(%rdi)
        movq    56(%rsi), %rax
        movq    %rax, 56(%rdi)
        movq    64(%rsi), %rax
        movq    %rax, 64(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_copy9)

// ****************************************************************************
// Local routine: z = Z * F into %rbp + 2632.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_end)

        .balign 64
Lp521_jscalarmul_end:
        CFI_START
        leaq    0xa48(%rbp), %rdi
        leaq    0x168(%rbp), %rsi
        leaq    0x970(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_end)

// ****************************************************************************
// Local routine: the chain state of the entry (x, y) at %rbp + 432 as
// the Jacobian (4x, 8y, 2) (c = F^2 at %rbp + 2488).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_start)

        .balign 64
Lp521_jscalarmul_start:
        CFI_START
        leaq    0x240(%rbp), %rdi
        leaq    0x1b0(%rbp), %rsi
        leaq    0x9b8(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x288(%rbp), %rdi
        leaq    0x1b0(%rbp), %rsi
        leaq    0x9b8(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_ladd)
        leaq    0x2d0(%rbp), %rdi
        leaq    0x240(%rbp), %rsi
        leaq    0x288(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        movq    -0x28(%r15), %r8
        subq    0x2d0(%rbp), %r8
        subq    0x2d0(%rbp), %r8
        subq    0x2d0(%rbp), %r8
        movq    -0x28(%r15), %r9
        subq    0x2d8(%rbp), %r9
        subq    0x2d8(%rbp), %r9
        subq    0x2d8(%rbp), %r9
        movq    -0x28(%r15), %r10
        subq    0x2e0(%rbp), %r10
        subq    0x2e0(%rbp), %r10
        subq    0x2e0(%rbp), %r10
        movq    -0x28(%r15), %r11
        subq    0x2e8(%rbp), %r11
        subq    0x2e8(%rbp), %r11
        subq    0x2e8(%rbp), %r11
        movq    -0x28(%r15), %r12
        subq    0x2f0(%rbp), %r12
        subq    0x2f0(%rbp), %r12
        subq    0x2f0(%rbp), %r12
        movq    -0x28(%r15), %r13
        subq    0x2f8(%rbp), %r13
        subq    0x2f8(%rbp), %r13
        subq    0x2f8(%rbp), %r13
        movq    -0x28(%r15), %rax
        subq    0x300(%rbp), %rax
        subq    0x300(%rbp), %rax
        subq    0x300(%rbp), %rax
        movq    -0x28(%r15), %rcx
        subq    0x308(%rbp), %rcx
        subq    0x308(%rbp), %rcx
        subq    0x308(%rbp), %rcx
        movq    0x118(%r15), %rdi
        subq    0x310(%rbp), %rdi
        subq    0x310(%rbp), %rdi
        subq    0x310(%rbp), %rdi
        movq    %rdi, %rdx
        shrq    $57, %rdx
        shlq    $7, %rdi
        shrq    $7, %rdi
        movq    %rcx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rcx, %rcx
        addq    %rsi, %rdi
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rcx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, 0x240(%rbp)
        movq    %r9, 0x248(%rbp)
        movq    %r10, 0x250(%rbp)
        movq    %r11, 0x258(%rbp)
        movq    %r12, 0x260(%rbp)
        movq    %r13, 0x268(%rbp)
        movq    %rax, 0x270(%rbp)
        movq    %rcx, 0x278(%rbp)
        movq    %rdi, 0x280(%rbp)
        movq    0x240(%rbp), %r8
        shlq    $3, %r8
        movq    0x248(%rbp), %r9
        shlq    $3, %r9
        movq    0x250(%rbp), %r10
        shlq    $3, %r10
        movq    0x258(%rbp), %r11
        shlq    $3, %r11
        movq    0x260(%rbp), %r12
        shlq    $3, %r12
        movq    0x268(%rbp), %r13
        shlq    $3, %r13
        movq    0x270(%rbp), %rax
        shlq    $3, %rax
        movq    0x278(%rbp), %rcx
        shlq    $3, %rcx
        movq    0x280(%rbp), %rdi
        shlq    $3, %rdi
        movq    %rdi, %rdx
        shrq    $57, %rdx
        shlq    $7, %rdi
        shrq    $7, %rdi
        movq    %rcx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rcx, %rcx
        addq    %rsi, %rdi
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rcx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, (%rbp)
        movq    %r9, 0x8(%rbp)
        movq    %r10, 0x10(%rbp)
        movq    %r11, 0x18(%rbp)
        movq    %r12, 0x20(%rbp)
        movq    %r13, 0x28(%rbp)
        movq    %rax, 0x30(%rbp)
        movq    %rcx, 0x38(%rbp)
        movq    %rdi, 0x40(%rbp)
        leaq    0x48(%rbp), %rdi
        leaq    (%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x240(%rbp), %rdi
        leaq    0x1f8(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        movq    0x240(%rbp), %r8
        shlq    $3, %r8
        movq    0x248(%rbp), %r9
        shlq    $3, %r9
        movq    0x250(%rbp), %r10
        shlq    $3, %r10
        movq    0x258(%rbp), %r11
        shlq    $3, %r11
        movq    0x260(%rbp), %r12
        shlq    $3, %r12
        movq    0x268(%rbp), %r13
        shlq    $3, %r13
        movq    0x270(%rbp), %rax
        shlq    $3, %rax
        movq    0x278(%rbp), %rcx
        shlq    $3, %rcx
        movq    0x280(%rbp), %rdi
        shlq    $3, %rdi
        movq    %rdi, %rdx
        shrq    $57, %rdx
        shlq    $7, %rdi
        shrq    $7, %rdi
        movq    %rcx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rcx, %rcx
        addq    %rsi, %rdi
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rcx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, 0x288(%rbp)
        movq    %r9, 0x290(%rbp)
        movq    %r10, 0x298(%rbp)
        movq    %r11, 0x2a0(%rbp)
        movq    %r12, 0x2a8(%rbp)
        movq    %r13, 0x2b0(%rbp)
        movq    %rax, 0x2b8(%rbp)
        movq    %rcx, 0x2c0(%rbp)
        movq    %rdi, 0x2c8(%rbp)
        movq    0x288(%rbp), %r8
        shlq    $3, %r8
        movq    0x290(%rbp), %r9
        shlq    $3, %r9
        movq    0x298(%rbp), %r10
        shlq    $3, %r10
        movq    0x2a0(%rbp), %r11
        shlq    $3, %r11
        movq    0x2a8(%rbp), %r12
        shlq    $3, %r12
        movq    0x2b0(%rbp), %r13
        shlq    $3, %r13
        movq    0x2b8(%rbp), %rax
        shlq    $3, %rax
        movq    0x2c0(%rbp), %rcx
        shlq    $3, %rcx
        movq    0x2c8(%rbp), %rdi
        shlq    $3, %rdi
        movq    %rdi, %rdx
        shrq    $57, %rdx
        shlq    $7, %rdi
        shrq    $7, %rdi
        movq    %rcx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rcx, %rcx
        addq    %rsi, %rdi
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rcx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, 0xd8(%rbp)
        movq    %r9, 0xe0(%rbp)
        movq    %r10, 0xe8(%rbp)
        movq    %r11, 0xf0(%rbp)
        movq    %r12, 0xf8(%rbp)
        movq    %r13, 0x100(%rbp)
        movq    %rax, 0x108(%rbp)
        movq    %rcx, 0x110(%rbp)
        movq    %rdi, 0x118(%rbp)
        leaq    0x240(%rbp), %rdi
        leaq    0x1b0(%rbp), %rsi
        leaq    0xd8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        imulq   $6, 0x240(%rbp), %r8
        imulq   $6, 0x248(%rbp), %r9
        imulq   $6, 0x250(%rbp), %r10
        imulq   $6, 0x258(%rbp), %r11
        imulq   $6, 0x260(%rbp), %r12
        imulq   $6, 0x268(%rbp), %r13
        imulq   $6, 0x270(%rbp), %rax
        imulq   $6, 0x278(%rbp), %rcx
        imulq   $6, 0x280(%rbp), %rdi
        movq    %rdi, %rdx
        shrq    $57, %rdx
        shlq    $7, %rdi
        shrq    $7, %rdi
        movq    %rcx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rcx, %rcx
        addq    %rsi, %rdi
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rcx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, 0x288(%rbp)
        movq    %r9, 0x290(%rbp)
        movq    %r10, 0x298(%rbp)
        movq    %r11, 0x2a0(%rbp)
        movq    %r12, 0x2a8(%rbp)
        movq    %r13, 0x2b0(%rbp)
        movq    %rax, 0x2b8(%rbp)
        movq    %rcx, 0x2c0(%rbp)
        movq    %rdi, 0x2c8(%rbp)
        movq    0x288(%rbp), %r8
        shlq    $2, %r8
        addq    0x28(%r15), %r8
        subq    0x48(%rbp), %r8
        subq    0x48(%rbp), %r8
        movq    0x290(%rbp), %r9
        shlq    $2, %r9
        addq    0x28(%r15), %r9
        subq    0x50(%rbp), %r9
        subq    0x50(%rbp), %r9
        movq    0x298(%rbp), %r10
        shlq    $2, %r10
        addq    0x28(%r15), %r10
        subq    0x58(%rbp), %r10
        subq    0x58(%rbp), %r10
        movq    0x2a0(%rbp), %r11
        shlq    $2, %r11
        addq    0x28(%r15), %r11
        subq    0x60(%rbp), %r11
        subq    0x60(%rbp), %r11
        movq    0x2a8(%rbp), %r12
        shlq    $2, %r12
        addq    0x28(%r15), %r12
        subq    0x68(%rbp), %r12
        subq    0x68(%rbp), %r12
        movq    0x2b0(%rbp), %r13
        shlq    $2, %r13
        addq    0x28(%r15), %r13
        subq    0x70(%rbp), %r13
        subq    0x70(%rbp), %r13
        movq    0x2b8(%rbp), %rax
        shlq    $2, %rax
        addq    0x28(%r15), %rax
        subq    0x78(%rbp), %rax
        subq    0x78(%rbp), %rax
        movq    0x2c0(%rbp), %rcx
        shlq    $2, %rcx
        addq    0x28(%r15), %rcx
        subq    0x80(%rbp), %rcx
        subq    0x80(%rbp), %rcx
        movq    0x2c8(%rbp), %rdi
        shlq    $2, %rdi
        addq    0xa0(%r15), %rdi
        subq    0x88(%rbp), %rdi
        subq    0x88(%rbp), %rdi
        movq    %rdi, %rdx
        shrq    $57, %rdx
        shlq    $7, %rdi
        shrq    $7, %rdi
        movq    %rcx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rcx, %rcx
        addq    %rsi, %rdi
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rcx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, 0x90(%rbp)
        movq    %r9, 0x98(%rbp)
        movq    %r10, 0xa0(%rbp)
        movq    %r11, 0xa8(%rbp)
        movq    %r12, 0xb0(%rbp)
        movq    %r13, 0xb8(%rbp)
        movq    %rax, 0xc0(%rbp)
        movq    %rcx, 0xc8(%rbp)
        movq    %rdi, 0xd0(%rbp)
        movq    0x1f8(%rbp), %r8
        shlq    $3, %r8
        movq    0x200(%rbp), %r9
        shlq    $3, %r9
        movq    0x208(%rbp), %r10
        shlq    $3, %r10
        movq    0x210(%rbp), %r11
        shlq    $3, %r11
        movq    0x218(%rbp), %r12
        shlq    $3, %r12
        movq    0x220(%rbp), %r13
        shlq    $3, %r13
        movq    0x228(%rbp), %rax
        shlq    $3, %rax
        movq    0x230(%rbp), %rcx
        shlq    $3, %rcx
        movq    0x238(%rbp), %rdi
        shlq    $3, %rdi
        movq    %rdi, %rdx
        shrq    $57, %rdx
        shlq    $7, %rdi
        shrq    $7, %rdi
        movq    %rcx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rcx, %rcx
        addq    %rsi, %rdi
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rcx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, 0x120(%rbp)
        movq    %r9, 0x128(%rbp)
        movq    %r10, 0x130(%rbp)
        movq    %r11, 0x138(%rbp)
        movq    %r12, 0x140(%rbp)
        movq    %r13, 0x148(%rbp)
        movq    %rax, 0x150(%rbp)
        movq    %rcx, 0x158(%rbp)
        movq    %rdi, 0x160(%rbp)
        movq    0xd8(%rbp), %r8
        movq    0xe0(%rbp), %r9
        movq    0xe8(%rbp), %r10
        movq    0xf0(%rbp), %r11
        movq    0xf8(%rbp), %r12
        movq    0x100(%rbp), %r13
        movq    0x108(%rbp), %rax
        movq    0x110(%rbp), %rbx
        movq    0x118(%rbp), %rdx
        movq    %rdx, %rcx
        shrq    $57, %rcx
        shlq    $7, %rdx
        shrq    $7, %rdx
        movq    %rbx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rbx, %rbx
        addq    %rsi, %rdx
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rbx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rcx, %r8
        movq    %r8, 0xd8(%rbp)
        movq    %r9, 0xe0(%rbp)
        movq    %r10, 0xe8(%rbp)
        movq    %r11, 0xf0(%rbp)
        movq    %r12, 0xf8(%rbp)
        movq    %r13, 0x100(%rbp)
        movq    %rax, 0x108(%rbp)
        movq    %rbx, 0x110(%rbp)
        movq    %rdx, 0x118(%rbp)
        movq    0xd8(%rbp), %rax
        movq    %rax, %rdx
        bzhi    %r14, %rax, %rax
        shrq    $58, %rdx
        movq    %rax, %rbx
        movq    0xe0(%rbp), %rax
        addq    %rdx, %rax
        movq    %rax, %rdx
        bzhi    %r14, %rax, %rax
        shrq    $58, %rdx
        movq    %rax, 0xe0(%rbp)
        movq    0xe8(%rbp), %rax
        addq    %rdx, %rax
        movq    %rax, %rdx
        bzhi    %r14, %rax, %rax
        shrq    $58, %rdx
        movq    %rax, 0xe8(%rbp)
        movq    0xf0(%rbp), %rax
        addq    %rdx, %rax
        movq    %rax, %rdx
        bzhi    %r14, %rax, %rax
        shrq    $58, %rdx
        movq    %rax, 0xf0(%rbp)
        movq    0xf8(%rbp), %rax
        addq    %rdx, %rax
        movq    %rax, %rdx
        bzhi    %r14, %rax, %rax
        shrq    $58, %rdx
        movq    %rax, 0xf8(%rbp)
        movq    0x100(%rbp), %rax
        addq    %rdx, %rax
        movq    %rax, %rdx
        bzhi    %r14, %rax, %rax
        shrq    $58, %rdx
        movq    %rax, 0x100(%rbp)
        movq    0x108(%rbp), %rax
        addq    %rdx, %rax
        movq    %rax, %rdx
        bzhi    %r14, %rax, %rax
        shrq    $58, %rdx
        movq    %rax, 0x108(%rbp)
        movq    0x110(%rbp), %rax
        addq    %rdx, %rax
        movq    %rax, %rdx
        bzhi    %r14, %rax, %rax
        shrq    $58, %rdx
        movq    %rax, 0x110(%rbp)
        movq    0x118(%rbp), %rax
        addq    %rdx, %rax
        movq    %rax, %rdx
        shlq    $7, %rax
        shrq    $7, %rax
        shrq    $57, %rdx
        movq    %rax, 0x118(%rbp)
        addq    %rdx, %rbx
        movq    %rbx, %rdx
        bzhi    %r14, %rbx, %rbx
        shrq    $58, %rdx
        movq    %rbx, 0xd8(%rbp)
        addq    %rdx, 0xe0(%rbp)
        movq    $2,  360(%rbp)
        movq    $0,  368(%rbp)
        movq    $0,  376(%rbp)
        movq    $0,  384(%rbp)
        movq    $0,  392(%rbp)
        movq    $0,  400(%rbp)
        movq    $0,  408(%rbp)
        movq    $0,  416(%rbp)
        movq    $0,  424(%rbp)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_start)

// ****************************************************************************
// Local routine: the main part of the table (P, 3P, 5P, 7P at the common
// scale F, the inputs of the 14 levels, F and F^2) from the input point
// in radix 2^58 at %rbp + 7888, + 7960, + 7024.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_tmain)

        .balign 64
Lp521_jscalarmul_tmain:
        CFI_START
        movq    0x1f18(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x240(%rbp)
        movq    0x1f20(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x248(%rbp)
        movq    0x1f28(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x250(%rbp)
        movq    0x1f30(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x258(%rbp)
        movq    0x1f38(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x260(%rbp)
        movq    0x1f40(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x268(%rbp)
        movq    0x1f48(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x270(%rbp)
        movq    0x1f50(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x278(%rbp)
        movq    0x1f58(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x280(%rbp)
        leaq    0x288(%rbp), %rdi
        leaq    0x1b70(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x2d0(%rbp), %rdi
        leaq    0x1ed0(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x318(%rbp), %rdi
        leaq    0x288(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        imulq   $3, 0x2d0(%rbp), %rax
        addq    -0x28(%r15), %rax
        subq    0x318(%rbp), %rax
        subq    0x318(%rbp), %rax
        subq    0x318(%rbp), %rax
        movq    %rax, 0x288(%rbp)
        imulq   $3, 0x2d8(%rbp), %rax
        addq    -0x28(%r15), %rax
        subq    0x320(%rbp), %rax
        subq    0x320(%rbp), %rax
        subq    0x320(%rbp), %rax
        movq    %rax, 0x290(%rbp)
        imulq   $3, 0x2e0(%rbp), %rax
        addq    -0x28(%r15), %rax
        subq    0x328(%rbp), %rax
        subq    0x328(%rbp), %rax
        subq    0x328(%rbp), %rax
        movq    %rax, 0x298(%rbp)
        imulq   $3, 0x2e8(%rbp), %rax
        addq    -0x28(%r15), %rax
        subq    0x330(%rbp), %rax
        subq    0x330(%rbp), %rax
        subq    0x330(%rbp), %rax
        movq    %rax, 0x2a0(%rbp)
        imulq   $3, 0x2f0(%rbp), %rax
        addq    -0x28(%r15), %rax
        subq    0x338(%rbp), %rax
        subq    0x338(%rbp), %rax
        subq    0x338(%rbp), %rax
        movq    %rax, 0x2a8(%rbp)
        imulq   $3, 0x2f8(%rbp), %rax
        addq    -0x28(%r15), %rax
        subq    0x340(%rbp), %rax
        subq    0x340(%rbp), %rax
        subq    0x340(%rbp), %rax
        movq    %rax, 0x2b0(%rbp)
        imulq   $3, 0x300(%rbp), %rax
        addq    -0x28(%r15), %rax
        subq    0x348(%rbp), %rax
        subq    0x348(%rbp), %rax
        subq    0x348(%rbp), %rax
        movq    %rax, 0x2b8(%rbp)
        imulq   $3, 0x308(%rbp), %rax
        addq    -0x28(%r15), %rax
        subq    0x350(%rbp), %rax
        subq    0x350(%rbp), %rax
        subq    0x350(%rbp), %rax
        movq    %rax, 0x2c0(%rbp)
        imulq   $3, 0x310(%rbp), %rax
        addq    0x118(%r15), %rax
        subq    0x358(%rbp), %rax
        subq    0x358(%rbp), %rax
        subq    0x358(%rbp), %rax
        movq    %rax, 0x2c8(%rbp)
        leaq    0x2d0(%rbp), %rdi
        leaq    0x240(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x318(%rbp), %rdi
        leaq    0x1ed0(%rbp), %rsi
        leaq    0x2d0(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x360(%rbp), %rdi
        leaq    0x2d0(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        movq    0x288(%rbp), %r8
        movq    0x290(%rbp), %r9
        movq    0x298(%rbp), %r10
        movq    0x2a0(%rbp), %r11
        movq    0x2a8(%rbp), %r12
        movq    0x2b0(%rbp), %r13
        movq    0x2b8(%rbp), %rax
        movq    0x2c0(%rbp), %rbx
        movq    0x2c8(%rbp), %rdx
        movq    %rdx, %rcx
        shrq    $57, %rcx
        shlq    $7, %rdx
        shrq    $7, %rdx
        movq    %rbx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rbx, %rbx
        addq    %rsi, %rdx
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rbx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rcx, %r8
        movq    %r8, 0x288(%rbp)
        movq    %r9, 0x290(%rbp)
        movq    %r10, 0x298(%rbp)
        movq    %r11, 0x2a0(%rbp)
        movq    %r12, 0x2a8(%rbp)
        movq    %r13, 0x2b0(%rbp)
        movq    %rax, 0x2b8(%rbp)
        movq    %rbx, 0x2c0(%rbp)
        movq    %rdx, 0x2c8(%rbp)
        leaq    0x2d0(%rbp), %rdi
        leaq    0x288(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        movq    0x2d0(%rbp), %r8
        addq    -0x28(%r15), %r8
        subq    0x318(%rbp), %r8
        subq    0x318(%rbp), %r8
        subq    0x318(%rbp), %r8
        movq    0x2d8(%rbp), %r9
        addq    -0x28(%r15), %r9
        subq    0x320(%rbp), %r9
        subq    0x320(%rbp), %r9
        subq    0x320(%rbp), %r9
        movq    0x2e0(%rbp), %r10
        addq    -0x28(%r15), %r10
        subq    0x328(%rbp), %r10
        subq    0x328(%rbp), %r10
        subq    0x328(%rbp), %r10
        movq    0x2e8(%rbp), %r11
        addq    -0x28(%r15), %r11
        subq    0x330(%rbp), %r11
        subq    0x330(%rbp), %r11
        subq    0x330(%rbp), %r11
        movq    0x2f0(%rbp), %r12
        addq    -0x28(%r15), %r12
        subq    0x338(%rbp), %r12
        subq    0x338(%rbp), %r12
        subq    0x338(%rbp), %r12
        movq    0x2f8(%rbp), %r13
        addq    -0x28(%r15), %r13
        subq    0x340(%rbp), %r13
        subq    0x340(%rbp), %r13
        subq    0x340(%rbp), %r13
        movq    0x300(%rbp), %rax
        addq    -0x28(%r15), %rax
        subq    0x348(%rbp), %rax
        subq    0x348(%rbp), %rax
        subq    0x348(%rbp), %rax
        movq    0x308(%rbp), %rcx
        addq    -0x28(%r15), %rcx
        subq    0x350(%rbp), %rcx
        subq    0x350(%rbp), %rcx
        subq    0x350(%rbp), %rcx
        movq    0x310(%rbp), %rdi
        addq    0x118(%r15), %rdi
        subq    0x358(%rbp), %rdi
        subq    0x358(%rbp), %rdi
        subq    0x358(%rbp), %rdi
        movq    %rdi, %rdx
        shrq    $57, %rdx
        shlq    $7, %rdi
        shrq    $7, %rdi
        movq    %rcx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rcx, %rcx
        addq    %rsi, %rdi
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rcx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, 0x2d0(%rbp)
        movq    %r9, 0x2d8(%rbp)
        movq    %r10, 0x2e0(%rbp)
        movq    %r11, 0x2e8(%rbp)
        movq    %r12, 0x2f0(%rbp)
        movq    %r13, 0x2f8(%rbp)
        movq    %rax, 0x300(%rbp)
        movq    %rcx, 0x308(%rbp)
        movq    %rdi, 0x310(%rbp)
        leaq    0x3a8(%rbp), %rdi
        leaq    0x288(%rbp), %rsi
        leaq    0x2d0(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        movq    0x3a8(%rbp), %r8
        shlq    $1, %r8
        movq    0x360(%rbp), %rbx
        leaq    (%r8,%rbx,2), %r8
        movq    0x3b0(%rbp), %r9
        shlq    $1, %r9
        movq    0x368(%rbp), %rbx
        leaq    (%r9,%rbx,2), %r9
        movq    0x3b8(%rbp), %r10
        shlq    $1, %r10
        movq    0x370(%rbp), %rbx
        leaq    (%r10,%rbx,2), %r10
        movq    0x3c0(%rbp), %r11
        shlq    $1, %r11
        movq    0x378(%rbp), %rbx
        leaq    (%r11,%rbx,2), %r11
        movq    0x3c8(%rbp), %r12
        shlq    $1, %r12
        movq    0x380(%rbp), %rbx
        leaq    (%r12,%rbx,2), %r12
        movq    0x3d0(%rbp), %r13
        shlq    $1, %r13
        movq    0x388(%rbp), %rbx
        leaq    (%r13,%rbx,2), %r13
        movq    0x3d8(%rbp), %rax
        shlq    $1, %rax
        movq    0x390(%rbp), %rbx
        leaq    (%rax,%rbx,2), %rax
        movq    0x3e0(%rbp), %rcx
        shlq    $1, %rcx
        movq    0x398(%rbp), %rbx
        leaq    (%rcx,%rbx,2), %rcx
        movq    0x3e8(%rbp), %rdi
        shlq    $1, %rdi
        movq    0x3a0(%rbp), %rbx
        leaq    (%rdi,%rbx,2), %rdi
        movq    %rdi, %rdx
        shrq    $57, %rdx
        shlq    $7, %rdi
        shrq    $7, %rdi
        movq    %rcx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rcx, %rcx
        addq    %rsi, %rdi
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rcx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, 0x3a8(%rbp)
        movq    %r9, 0x3b0(%rbp)
        movq    %r10, 0x3b8(%rbp)
        movq    %r11, 0x3c0(%rbp)
        movq    %r12, 0x3c8(%rbp)
        movq    %r13, 0x3d0(%rbp)
        movq    %rax, 0x3d8(%rbp)
        movq    %rcx, 0x3e0(%rbp)
        movq    %rdi, 0x3e8(%rbp)
        leaq    0x288(%rbp), %rdi
        leaq    0x2d0(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x3f0(%rbp), %rdi
        leaq    0x2d0(%rbp), %rsi
        leaq    0x288(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x438(%rbp), %rdi
        leaq    0x240(%rbp), %rsi
        leaq    0x2d0(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        movq    0x438(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x438(%rbp)
        movq    0x440(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x440(%rbp)
        movq    0x448(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x448(%rbp)
        movq    0x450(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x450(%rbp)
        movq    0x458(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x458(%rbp)
        movq    0x460(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x460(%rbp)
        movq    0x468(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x468(%rbp)
        movq    0x470(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x470(%rbp)
        movq    0x478(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x478(%rbp)
        movq    0x318(%rbp), %rax
        shlq    $2, %rax
        movq    %rax, 0x240(%rbp)
        movq    0x320(%rbp), %rax
        shlq    $2, %rax
        movq    %rax, 0x248(%rbp)
        movq    0x328(%rbp), %rax
        shlq    $2, %rax
        movq    %rax, 0x250(%rbp)
        movq    0x330(%rbp), %rax
        shlq    $2, %rax
        movq    %rax, 0x258(%rbp)
        movq    0x338(%rbp), %rax
        shlq    $2, %rax
        movq    %rax, 0x260(%rbp)
        movq    0x340(%rbp), %rax
        shlq    $2, %rax
        movq    %rax, 0x268(%rbp)
        movq    0x348(%rbp), %rax
        shlq    $2, %rax
        movq    %rax, 0x270(%rbp)
        movq    0x350(%rbp), %rax
        shlq    $2, %rax
        movq    %rax, 0x278(%rbp)
        movq    0x358(%rbp), %rax
        shlq    $2, %rax
        movq    %rax, 0x280(%rbp)
        movq    0x240(%rbp), %r8
        movq    0x248(%rbp), %r9
        movq    0x250(%rbp), %r10
        movq    0x258(%rbp), %r11
        movq    0x260(%rbp), %r12
        movq    0x268(%rbp), %r13
        movq    0x270(%rbp), %rax
        movq    0x278(%rbp), %rbx
        movq    0x280(%rbp), %rdx
        movq    %rdx, %rcx
        shrq    $57, %rcx
        shlq    $7, %rdx
        shrq    $7, %rdx
        movq    %rbx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rbx, %rbx
        addq    %rsi, %rdx
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rbx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rcx, %r8
        movq    %r8, 0x240(%rbp)
        movq    %r9, 0x248(%rbp)
        movq    %r10, 0x250(%rbp)
        movq    %r11, 0x258(%rbp)
        movq    %r12, 0x260(%rbp)
        movq    %r13, 0x268(%rbp)
        movq    %rax, 0x270(%rbp)
        movq    %rbx, 0x278(%rbp)
        movq    %rdx, 0x280(%rbp)
        leaq    0x2d0(%rbp), %rdi
        leaq    0x288(%rbp), %rsi
        leaq    0x240(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        movq    0x360(%rbp), %rax
        shlq    $3, %rax
        movq    %rax, 0x240(%rbp)
        movq    0x368(%rbp), %rax
        shlq    $3, %rax
        movq    %rax, 0x248(%rbp)
        movq    0x370(%rbp), %rax
        shlq    $3, %rax
        movq    %rax, 0x250(%rbp)
        movq    0x378(%rbp), %rax
        shlq    $3, %rax
        movq    %rax, 0x258(%rbp)
        movq    0x380(%rbp), %rax
        shlq    $3, %rax
        movq    %rax, 0x260(%rbp)
        movq    0x388(%rbp), %rax
        shlq    $3, %rax
        movq    %rax, 0x268(%rbp)
        movq    0x390(%rbp), %rax
        shlq    $3, %rax
        movq    %rax, 0x270(%rbp)
        movq    0x398(%rbp), %rax
        shlq    $3, %rax
        movq    %rax, 0x278(%rbp)
        movq    0x3a0(%rbp), %rax
        shlq    $3, %rax
        movq    %rax, 0x280(%rbp)
        movq    0x240(%rbp), %r8
        movq    0x248(%rbp), %r9
        movq    0x250(%rbp), %r10
        movq    0x258(%rbp), %r11
        movq    0x260(%rbp), %r12
        movq    0x268(%rbp), %r13
        movq    0x270(%rbp), %rax
        movq    0x278(%rbp), %rbx
        movq    0x280(%rbp), %rdx
        movq    %rdx, %rcx
        shrq    $57, %rcx
        shlq    $7, %rdx
        shrq    $7, %rdx
        movq    %rbx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rbx, %rbx
        addq    %rsi, %rdx
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rbx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rcx, %r8
        movq    %r8, 0x240(%rbp)
        movq    %r9, 0x248(%rbp)
        movq    %r10, 0x250(%rbp)
        movq    %r11, 0x258(%rbp)
        movq    %r12, 0x260(%rbp)
        movq    %r13, 0x268(%rbp)
        movq    %rax, 0x270(%rbp)
        movq    %rbx, 0x278(%rbp)
        movq    %rdx, 0x280(%rbp)
        leaq    0x288(%rbp), %rdi
        leaq    0x3f0(%rbp), %rsi
        leaq    0x240(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x240(%rbp), %rdi
        leaq    0x3a8(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        movq    0x240(%rbp), %r8
        addq    0x78(%r15), %r8
        imulq   $-4, 0x3f0(%rbp), %rbx
        addq    %rbx, %r8
        subq    0x2d0(%rbp), %r8
        subq    0x2d0(%rbp), %r8
        movq    0x248(%rbp), %r9
        addq    0x78(%r15), %r9
        imulq   $-4, 0x3f8(%rbp), %rbx
        addq    %rbx, %r9
        subq    0x2d8(%rbp), %r9
        subq    0x2d8(%rbp), %r9
        movq    0x250(%rbp), %r10
        addq    0x78(%r15), %r10
        imulq   $-4, 0x400(%rbp), %rbx
        addq    %rbx, %r10
        subq    0x2e0(%rbp), %r10
        subq    0x2e0(%rbp), %r10
        movq    0x258(%rbp), %r11
        addq    0x78(%r15), %r11
        imulq   $-4, 0x408(%rbp), %rbx
        addq    %rbx, %r11
        subq    0x2e8(%rbp), %r11
        subq    0x2e8(%rbp), %r11
        movq    0x260(%rbp), %r12
        addq    0x78(%r15), %r12
        imulq   $-4, 0x410(%rbp), %rbx
        addq    %rbx, %r12
        subq    0x2f0(%rbp), %r12
        subq    0x2f0(%rbp), %r12
        movq    0x268(%rbp), %r13
        addq    0x78(%r15), %r13
        imulq   $-4, 0x418(%rbp), %rbx
        addq    %rbx, %r13
        subq    0x2f8(%rbp), %r13
        subq    0x2f8(%rbp), %r13
        movq    0x270(%rbp), %rax
        addq    0x78(%r15), %rax
        imulq   $-4, 0x420(%rbp), %rbx
        addq    %rbx, %rax
        subq    0x300(%rbp), %rax
        subq    0x300(%rbp), %rax
        movq    0x278(%rbp), %rcx
        addq    0x78(%r15), %rcx
        imulq   $-4, 0x428(%rbp), %rbx
        addq    %rbx, %rcx
        subq    0x308(%rbp), %rcx
        subq    0x308(%rbp), %rcx
        movq    0x280(%rbp), %rdi
        addq    0x120(%r15), %rdi
        imulq   $-4, 0x430(%rbp), %rbx
        addq    %rbx, %rdi
        subq    0x310(%rbp), %rdi
        subq    0x310(%rbp), %rdi
        movq    %rdi, %rdx
        shrq    $57, %rdx
        shlq    $7, %rdi
        shrq    $7, %rdi
        movq    %rcx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rcx, %rcx
        addq    %rsi, %rdi
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rcx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, 0x240(%rbp)
        movq    %r9, 0x248(%rbp)
        movq    %r10, 0x250(%rbp)
        movq    %r11, 0x258(%rbp)
        movq    %r12, 0x260(%rbp)
        movq    %r13, 0x268(%rbp)
        movq    %rax, 0x270(%rbp)
        movq    %rcx, 0x278(%rbp)
        movq    %rdi, 0x280(%rbp)
        leaq    0x318(%rbp), %rdi
        leaq    0x2d0(%rbp), %rsi
        leaq    0x240(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x360(%rbp), %rdi
        leaq    0x3a8(%rbp), %rsi
        leaq    0x318(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        movq    0x360(%rbp), %r8
        shlq    $1, %r8
        addq    0x288(%rbp), %r8
        movq    0x368(%rbp), %r9
        shlq    $1, %r9
        addq    0x290(%rbp), %r9
        movq    0x370(%rbp), %r10
        shlq    $1, %r10
        addq    0x298(%rbp), %r10
        movq    0x378(%rbp), %r11
        shlq    $1, %r11
        addq    0x2a0(%rbp), %r11
        movq    0x380(%rbp), %r12
        shlq    $1, %r12
        addq    0x2a8(%rbp), %r12
        movq    0x388(%rbp), %r13
        shlq    $1, %r13
        addq    0x2b0(%rbp), %r13
        movq    0x390(%rbp), %rax
        shlq    $1, %rax
        addq    0x2b8(%rbp), %rax
        movq    0x398(%rbp), %rcx
        shlq    $1, %rcx
        addq    0x2c0(%rbp), %rcx
        movq    0x3a0(%rbp), %rdi
        shlq    $1, %rdi
        addq    0x2c8(%rbp), %rdi
        movq    %rdi, %rdx
        shrq    $57, %rdx
        shlq    $7, %rdi
        shrq    $7, %rdi
        movq    %rcx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rcx, %rcx
        addq    %rsi, %rdi
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rcx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, 0x360(%rbp)
        movq    %r9, 0x368(%rbp)
        movq    %r10, 0x370(%rbp)
        movq    %r11, 0x378(%rbp)
        movq    %r12, 0x380(%rbp)
        movq    %r13, 0x388(%rbp)
        movq    %rax, 0x390(%rbp)
        movq    %rcx, 0x398(%rbp)
        movq    %rdi, 0x3a0(%rbp)
        movq    0x318(%rbp), %rax
        movq    0x3f0(%rbp), %rbx
        leaq    (%rax,%rbx,4), %rax
        movq    %rax, 0x480(%rbp)
        movq    0x320(%rbp), %rax
        movq    0x3f8(%rbp), %rbx
        leaq    (%rax,%rbx,4), %rax
        movq    %rax, 0x488(%rbp)
        movq    0x328(%rbp), %rax
        movq    0x400(%rbp), %rbx
        leaq    (%rax,%rbx,4), %rax
        movq    %rax, 0x490(%rbp)
        movq    0x330(%rbp), %rax
        movq    0x408(%rbp), %rbx
        leaq    (%rax,%rbx,4), %rax
        movq    %rax, 0x498(%rbp)
        movq    0x338(%rbp), %rax
        movq    0x410(%rbp), %rbx
        leaq    (%rax,%rbx,4), %rax
        movq    %rax, 0x4a0(%rbp)
        movq    0x340(%rbp), %rax
        movq    0x418(%rbp), %rbx
        leaq    (%rax,%rbx,4), %rax
        movq    %rax, 0x4a8(%rbp)
        movq    0x348(%rbp), %rax
        movq    0x420(%rbp), %rbx
        leaq    (%rax,%rbx,4), %rax
        movq    %rax, 0x4b0(%rbp)
        movq    0x350(%rbp), %rax
        movq    0x428(%rbp), %rbx
        leaq    (%rax,%rbx,4), %rax
        movq    %rax, 0x4b8(%rbp)
        movq    0x358(%rbp), %rax
        movq    0x430(%rbp), %rbx
        leaq    (%rax,%rbx,4), %rax
        movq    %rax, 0x4c0(%rbp)
        leaq    0x3f0(%rbp), %rdi
        leaq    0x3a8(%rbp), %rsi
        leaq    0x360(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        movq    0x480(%rbp), %r8
        movq    0x488(%rbp), %r9
        movq    0x490(%rbp), %r10
        movq    0x498(%rbp), %r11
        movq    0x4a0(%rbp), %r12
        movq    0x4a8(%rbp), %r13
        movq    0x4b0(%rbp), %rax
        movq    0x4b8(%rbp), %rbx
        movq    0x4c0(%rbp), %rdx
        movq    %rdx, %rcx
        shrq    $57, %rcx
        shlq    $7, %rdx
        shrq    $7, %rdx
        movq    %rbx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rbx, %rbx
        addq    %rsi, %rdx
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rbx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rcx, %r8
        movq    %r8, 0x480(%rbp)
        movq    %r9, 0x488(%rbp)
        movq    %r10, 0x490(%rbp)
        movq    %r11, 0x498(%rbp)
        movq    %r12, 0x4a0(%rbp)
        movq    %r13, 0x4a8(%rbp)
        movq    %rax, 0x4b0(%rbp)
        movq    %rbx, 0x4b8(%rbp)
        movq    %rdx, 0x4c0(%rbp)
        leaq    0x3a8(%rbp), %rdi
        leaq    0x318(%rbp), %rsi
        leaq    0x480(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x3a8(%rbp), %rdi
        leaq    0x3a8(%rbp), %rsi
        leaq    0x3f0(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x318(%rbp), %rdi
        leaq    0x360(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x3f0(%rbp), %rdi
        leaq    0x240(%rbp), %rsi
        leaq    0x318(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x240(%rbp), %rdi
        leaq    0x318(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x480(%rbp), %rdi
        leaq    0x3a8(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        movq    0x480(%rbp), %r8
        addq    0x28(%r15), %r8
        subq    0x3f0(%rbp), %r8
        subq    0x3f0(%rbp), %r8
        movq    0x488(%rbp), %r9
        addq    0x28(%r15), %r9
        subq    0x3f8(%rbp), %r9
        subq    0x3f8(%rbp), %r9
        movq    0x490(%rbp), %r10
        addq    0x28(%r15), %r10
        subq    0x400(%rbp), %r10
        subq    0x400(%rbp), %r10
        movq    0x498(%rbp), %r11
        addq    0x28(%r15), %r11
        subq    0x408(%rbp), %r11
        subq    0x408(%rbp), %r11
        movq    0x4a0(%rbp), %r12
        addq    0x28(%r15), %r12
        subq    0x410(%rbp), %r12
        subq    0x410(%rbp), %r12
        movq    0x4a8(%rbp), %r13
        addq    0x28(%r15), %r13
        subq    0x418(%rbp), %r13
        subq    0x418(%rbp), %r13
        movq    0x4b0(%rbp), %rax
        addq    0x28(%r15), %rax
        subq    0x420(%rbp), %rax
        subq    0x420(%rbp), %rax
        movq    0x4b8(%rbp), %rcx
        addq    0x28(%r15), %rcx
        subq    0x428(%rbp), %rcx
        subq    0x428(%rbp), %rcx
        movq    0x4c0(%rbp), %rdi
        addq    0xa0(%r15), %rdi
        subq    0x430(%rbp), %rdi
        subq    0x430(%rbp), %rdi
        movq    %rdi, %rdx
        shrq    $57, %rdx
        shlq    $7, %rdi
        shrq    $7, %rdi
        movq    %rcx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rcx, %rcx
        addq    %rsi, %rdi
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rcx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, 0x480(%rbp)
        movq    %r9, 0x488(%rbp)
        movq    %r10, 0x490(%rbp)
        movq    %r11, 0x498(%rbp)
        movq    %r12, 0x4a0(%rbp)
        movq    %r13, 0x4a8(%rbp)
        movq    %rax, 0x4b0(%rbp)
        movq    %rcx, 0x4b8(%rbp)
        movq    %rdi, 0x4c0(%rbp)
        leaq    0x4c8(%rbp), %rdi
        leaq    0x480(%rbp), %rsi
        leaq    0x3f0(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x510(%rbp), %rdi
        leaq    0x3a8(%rbp), %rsi
        leaq    0x4c8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        movq    0x510(%rbp), %r8
        shlq    $1, %r8
        addq    0x240(%rbp), %r8
        movq    0x518(%rbp), %r9
        shlq    $1, %r9
        addq    0x248(%rbp), %r9
        movq    0x520(%rbp), %r10
        shlq    $1, %r10
        addq    0x250(%rbp), %r10
        movq    0x528(%rbp), %r11
        shlq    $1, %r11
        addq    0x258(%rbp), %r11
        movq    0x530(%rbp), %r12
        shlq    $1, %r12
        addq    0x260(%rbp), %r12
        movq    0x538(%rbp), %r13
        shlq    $1, %r13
        addq    0x268(%rbp), %r13
        movq    0x540(%rbp), %rax
        shlq    $1, %rax
        addq    0x270(%rbp), %rax
        movq    0x548(%rbp), %rcx
        shlq    $1, %rcx
        addq    0x278(%rbp), %rcx
        movq    0x550(%rbp), %rdi
        shlq    $1, %rdi
        addq    0x280(%rbp), %rdi
        movq    %rdi, %rdx
        shrq    $57, %rdx
        shlq    $7, %rdi
        shrq    $7, %rdi
        movq    %rcx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rcx, %rcx
        addq    %rsi, %rdi
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rcx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, 0x510(%rbp)
        movq    %r9, 0x518(%rbp)
        movq    %r10, 0x520(%rbp)
        movq    %r11, 0x528(%rbp)
        movq    %r12, 0x530(%rbp)
        movq    %r13, 0x538(%rbp)
        movq    %rax, 0x540(%rbp)
        movq    %rcx, 0x548(%rbp)
        movq    %rdi, 0x550(%rbp)
        leaq    0x558(%rbp), %rdi
        leaq    0x4c8(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x4c8(%rbp), %rdi
        leaq    0x3a8(%rbp), %rsi
        leaq    0x510(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x4c8(%rbp), %rdi
        leaq    0x4c8(%rbp), %rsi
        leaq    0x558(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_ladd)
        leaq    0x3a8(%rbp), %rdi
        leaq    0x510(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x558(%rbp), %rdi
        leaq    0x480(%rbp), %rsi
        leaq    0x3a8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x5a0(%rbp), %rdi
        leaq    0x3a8(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x3a8(%rbp), %rdi
        leaq    0x4c8(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        movq    0x3a8(%rbp), %r8
        addq    0x28(%r15), %r8
        subq    0x558(%rbp), %r8
        subq    0x558(%rbp), %r8
        movq    0x3b0(%rbp), %r9
        addq    0x28(%r15), %r9
        subq    0x560(%rbp), %r9
        subq    0x560(%rbp), %r9
        movq    0x3b8(%rbp), %r10
        addq    0x28(%r15), %r10
        subq    0x568(%rbp), %r10
        subq    0x568(%rbp), %r10
        movq    0x3c0(%rbp), %r11
        addq    0x28(%r15), %r11
        subq    0x570(%rbp), %r11
        subq    0x570(%rbp), %r11
        movq    0x3c8(%rbp), %r12
        addq    0x28(%r15), %r12
        subq    0x578(%rbp), %r12
        subq    0x578(%rbp), %r12
        movq    0x3d0(%rbp), %r13
        addq    0x28(%r15), %r13
        subq    0x580(%rbp), %r13
        subq    0x580(%rbp), %r13
        movq    0x3d8(%rbp), %rax
        addq    0x28(%r15), %rax
        subq    0x588(%rbp), %rax
        subq    0x588(%rbp), %rax
        movq    0x3e0(%rbp), %rcx
        addq    0x28(%r15), %rcx
        subq    0x590(%rbp), %rcx
        subq    0x590(%rbp), %rcx
        movq    0x3e8(%rbp), %rdi
        addq    0xa0(%r15), %rdi
        subq    0x598(%rbp), %rdi
        subq    0x598(%rbp), %rdi
        movq    %rdi, %rdx
        shrq    $57, %rdx
        shlq    $7, %rdi
        shrq    $7, %rdi
        movq    %rcx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rcx, %rcx
        addq    %rsi, %rdi
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rcx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, 0x3a8(%rbp)
        movq    %r9, 0x3b0(%rbp)
        movq    %r10, 0x3b8(%rbp)
        movq    %r11, 0x3c0(%rbp)
        movq    %r12, 0x3c8(%rbp)
        movq    %r13, 0x3d0(%rbp)
        movq    %rax, 0x3d8(%rbp)
        movq    %rcx, 0x3e0(%rbp)
        movq    %rdi, 0x3e8(%rbp)
        leaq    0x5e8(%rbp), %rdi
        leaq    0x3a8(%rbp), %rsi
        leaq    0x558(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x558(%rbp), %rdi
        leaq    0x4c8(%rbp), %rsi
        leaq    0x5e8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        movq    0x558(%rbp), %r8
        shlq    $1, %r8
        addq    0x5a0(%rbp), %r8
        movq    0x560(%rbp), %r9
        shlq    $1, %r9
        addq    0x5a8(%rbp), %r9
        movq    0x568(%rbp), %r10
        shlq    $1, %r10
        addq    0x5b0(%rbp), %r10
        movq    0x570(%rbp), %r11
        shlq    $1, %r11
        addq    0x5b8(%rbp), %r11
        movq    0x578(%rbp), %r12
        shlq    $1, %r12
        addq    0x5c0(%rbp), %r12
        movq    0x580(%rbp), %r13
        shlq    $1, %r13
        addq    0x5c8(%rbp), %r13
        movq    0x588(%rbp), %rax
        shlq    $1, %rax
        addq    0x5d0(%rbp), %rax
        movq    0x590(%rbp), %rcx
        shlq    $1, %rcx
        addq    0x5d8(%rbp), %rcx
        movq    0x598(%rbp), %rdi
        shlq    $1, %rdi
        addq    0x5e0(%rbp), %rdi
        movq    %rdi, %rdx
        shrq    $57, %rdx
        shlq    $7, %rdi
        shrq    $7, %rdi
        movq    %rcx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rcx, %rcx
        addq    %rsi, %rdi
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rcx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, 0x558(%rbp)
        movq    %r9, 0x560(%rbp)
        movq    %r10, 0x568(%rbp)
        movq    %r11, 0x570(%rbp)
        movq    %r12, 0x578(%rbp)
        movq    %r13, 0x580(%rbp)
        movq    %rax, 0x588(%rbp)
        movq    %rcx, 0x590(%rbp)
        movq    %rdi, 0x598(%rbp)
        leaq    0x5a0(%rbp), %rdi
        leaq    0x5e8(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x5e8(%rbp), %rdi
        leaq    0x4c8(%rbp), %rsi
        leaq    0x558(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x5e8(%rbp), %rdi
        leaq    0x5e8(%rbp), %rsi
        leaq    0x5a0(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_ladd)
        leaq    0x4c8(%rbp), %rdi
        leaq    0x558(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x5a0(%rbp), %rdi
        leaq    0x3a8(%rbp), %rsi
        leaq    0x4c8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x3a8(%rbp), %rdi
        leaq    0x4c8(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x4c8(%rbp), %rdi
        leaq    0x5e8(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        movq    0x4c8(%rbp), %r8
        addq    0x28(%r15), %r8
        subq    0x5a0(%rbp), %r8
        subq    0x5a0(%rbp), %r8
        movq    0x4d0(%rbp), %r9
        addq    0x28(%r15), %r9
        subq    0x5a8(%rbp), %r9
        subq    0x5a8(%rbp), %r9
        movq    0x4d8(%rbp), %r10
        addq    0x28(%r15), %r10
        subq    0x5b0(%rbp), %r10
        subq    0x5b0(%rbp), %r10
        movq    0x4e0(%rbp), %r11
        addq    0x28(%r15), %r11
        subq    0x5b8(%rbp), %r11
        subq    0x5b8(%rbp), %r11
        movq    0x4e8(%rbp), %r12
        addq    0x28(%r15), %r12
        subq    0x5c0(%rbp), %r12
        subq    0x5c0(%rbp), %r12
        movq    0x4f0(%rbp), %r13
        addq    0x28(%r15), %r13
        subq    0x5c8(%rbp), %r13
        subq    0x5c8(%rbp), %r13
        movq    0x4f8(%rbp), %rax
        addq    0x28(%r15), %rax
        subq    0x5d0(%rbp), %rax
        subq    0x5d0(%rbp), %rax
        movq    0x500(%rbp), %rcx
        addq    0x28(%r15), %rcx
        subq    0x5d8(%rbp), %rcx
        subq    0x5d8(%rbp), %rcx
        movq    0x508(%rbp), %rdi
        addq    0xa0(%r15), %rdi
        subq    0x5e0(%rbp), %rdi
        subq    0x5e0(%rbp), %rdi
        movq    %rdi, %rdx
        shrq    $57, %rdx
        shlq    $7, %rdi
        shrq    $7, %rdi
        movq    %rcx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rcx, %rcx
        addq    %rsi, %rdi
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rcx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, 0x4c8(%rbp)
        movq    %r9, 0x4d0(%rbp)
        movq    %r10, 0x4d8(%rbp)
        movq    %r11, 0x4e0(%rbp)
        movq    %r12, 0x4e8(%rbp)
        movq    %r13, 0x4f0(%rbp)
        movq    %rax, 0x4f8(%rbp)
        movq    %rcx, 0x500(%rbp)
        movq    %rdi, 0x508(%rbp)
        leaq    0x1108(%rbp), %rdi
        leaq    0x4c8(%rbp), %rsi
        leaq    0x5a0(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x1150(%rbp), %rdi
        leaq    0x5e8(%rbp), %rsi
        leaq    0x1108(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        movq    0x1150(%rbp), %r8
        shlq    $1, %r8
        addq    0x3a8(%rbp), %r8
        movq    0x1158(%rbp), %r9
        shlq    $1, %r9
        addq    0x3b0(%rbp), %r9
        movq    0x1160(%rbp), %r10
        shlq    $1, %r10
        addq    0x3b8(%rbp), %r10
        movq    0x1168(%rbp), %r11
        shlq    $1, %r11
        addq    0x3c0(%rbp), %r11
        movq    0x1170(%rbp), %r12
        shlq    $1, %r12
        addq    0x3c8(%rbp), %r12
        movq    0x1178(%rbp), %r13
        shlq    $1, %r13
        addq    0x3d0(%rbp), %r13
        movq    0x1180(%rbp), %rax
        shlq    $1, %rax
        addq    0x3d8(%rbp), %rax
        movq    0x1188(%rbp), %rcx
        shlq    $1, %rcx
        addq    0x3e0(%rbp), %rcx
        movq    0x1190(%rbp), %rdi
        shlq    $1, %rdi
        addq    0x3e8(%rbp), %rdi
        movq    %rdi, %rdx
        shrq    $57, %rdx
        shlq    $7, %rdi
        shrq    $7, %rdi
        movq    %rcx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rcx, %rcx
        addq    %rsi, %rdi
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rcx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, 0x1150(%rbp)
        movq    %r9, 0x1158(%rbp)
        movq    %r10, 0x1160(%rbp)
        movq    %r11, 0x1168(%rbp)
        movq    %r12, 0x1170(%rbp)
        movq    %r13, 0x1178(%rbp)
        movq    %rax, 0x1180(%rbp)
        movq    %rcx, 0x1188(%rbp)
        movq    %rdi, 0x1190(%rbp)
        leaq    0x1198(%rbp), %rdi
        leaq    0x1108(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x1108(%rbp), %rdi
        leaq    0x5e8(%rbp), %rsi
        leaq    0x1150(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1108(%rbp), %rdi
        leaq    0x1108(%rbp), %rsi
        leaq    0x1198(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_ladd)
        leaq    0x5e8(%rbp), %rdi
        leaq    0x1150(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x1198(%rbp), %rdi
        leaq    0x4c8(%rbp), %rsi
        leaq    0x5e8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x4c8(%rbp), %rdi
        leaq    0x5e8(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x1228(%rbp), %rdi
        leaq    0x1108(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        movq    0x1228(%rbp), %r8
        addq    0x28(%r15), %r8
        subq    0x1198(%rbp), %r8
        subq    0x1198(%rbp), %r8
        movq    0x1230(%rbp), %r9
        addq    0x28(%r15), %r9
        subq    0x11a0(%rbp), %r9
        subq    0x11a0(%rbp), %r9
        movq    0x1238(%rbp), %r10
        addq    0x28(%r15), %r10
        subq    0x11a8(%rbp), %r10
        subq    0x11a8(%rbp), %r10
        movq    0x1240(%rbp), %r11
        addq    0x28(%r15), %r11
        subq    0x11b0(%rbp), %r11
        subq    0x11b0(%rbp), %r11
        movq    0x1248(%rbp), %r12
        addq    0x28(%r15), %r12
        subq    0x11b8(%rbp), %r12
        subq    0x11b8(%rbp), %r12
        movq    0x1250(%rbp), %r13
        addq    0x28(%r15), %r13
        subq    0x11c0(%rbp), %r13
        subq    0x11c0(%rbp), %r13
        movq    0x1258(%rbp), %rax
        addq    0x28(%r15), %rax
        subq    0x11c8(%rbp), %rax
        subq    0x11c8(%rbp), %rax
        movq    0x1260(%rbp), %rcx
        addq    0x28(%r15), %rcx
        subq    0x11d0(%rbp), %rcx
        subq    0x11d0(%rbp), %rcx
        movq    0x1268(%rbp), %rdi
        addq    0xa0(%r15), %rdi
        subq    0x11d8(%rbp), %rdi
        subq    0x11d8(%rbp), %rdi
        movq    %rdi, %rdx
        shrq    $57, %rdx
        shlq    $7, %rdi
        shrq    $7, %rdi
        movq    %rcx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rcx, %rcx
        addq    %rsi, %rdi
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rcx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, 0x1228(%rbp)
        movq    %r9, 0x1230(%rbp)
        movq    %r10, 0x1238(%rbp)
        movq    %r11, 0x1240(%rbp)
        movq    %r12, 0x1248(%rbp)
        movq    %r13, 0x1250(%rbp)
        movq    %rax, 0x1258(%rbp)
        movq    %rcx, 0x1260(%rbp)
        movq    %rdi, 0x1268(%rbp)
        leaq    0x1348(%rbp), %rdi
        leaq    0x1228(%rbp), %rsi
        leaq    0x1198(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x1390(%rbp), %rdi
        leaq    0x1108(%rbp), %rsi
        leaq    0x1348(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        movq    0x1390(%rbp), %r8
        shlq    $1, %r8
        addq    0x4c8(%rbp), %r8
        movq    0x1398(%rbp), %r9
        shlq    $1, %r9
        addq    0x4d0(%rbp), %r9
        movq    0x13a0(%rbp), %r10
        shlq    $1, %r10
        addq    0x4d8(%rbp), %r10
        movq    0x13a8(%rbp), %r11
        shlq    $1, %r11
        addq    0x4e0(%rbp), %r11
        movq    0x13b0(%rbp), %r12
        shlq    $1, %r12
        addq    0x4e8(%rbp), %r12
        movq    0x13b8(%rbp), %r13
        shlq    $1, %r13
        addq    0x4f0(%rbp), %r13
        movq    0x13c0(%rbp), %rax
        shlq    $1, %rax
        addq    0x4f8(%rbp), %rax
        movq    0x13c8(%rbp), %rcx
        shlq    $1, %rcx
        addq    0x500(%rbp), %rcx
        movq    0x13d0(%rbp), %rdi
        shlq    $1, %rdi
        addq    0x508(%rbp), %rdi
        movq    %rdi, %rdx
        shrq    $57, %rdx
        shlq    $7, %rdi
        shrq    $7, %rdi
        movq    %rcx, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rcx, %rcx
        addq    %rsi, %rdi
        movq    %rax, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %rax, %rax
        addq    %rsi, %rcx
        movq    %r13, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r13, %r13
        addq    %rsi, %rax
        movq    %r12, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r12, %r12
        addq    %rsi, %r13
        movq    %r11, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r11, %r11
        addq    %rsi, %r12
        movq    %r10, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r10, %r10
        addq    %rsi, %r11
        movq    %r9, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r9, %r9
        addq    %rsi, %r10
        movq    %r8, %rsi
        shrq    $58, %rsi
        bzhi    %r14, %r8, %r8
        addq    %rsi, %r9
        addq    %rdx, %r8
        movq    %r8, 0x1390(%rbp)
        movq    %r9, 0x1398(%rbp)
        movq    %r10, 0x13a0(%rbp)
        movq    %r11, 0x13a8(%rbp)
        movq    %r12, 0x13b0(%rbp)
        movq    %r13, 0x13b8(%rbp)
        movq    %rax, 0x13c0(%rbp)
        movq    %rcx, 0x13c8(%rbp)
        movq    %rdi, 0x13d0(%rbp)
        leaq    0x1108(%rbp), %rdi
        leaq    0x318(%rbp), %rsi
        leaq    0x360(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1348(%rbp), %rdi
        leaq    0x2d0(%rbp), %rsi
        leaq    0x318(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x2d0(%rbp), %rdi
        leaq    0x288(%rbp), %rsi
        leaq    0x1108(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x288(%rbp), %rdi
        leaq    0x5e8(%rbp), %rsi
        leaq    0x1150(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x318(%rbp), %rdi
        leaq    0x5a0(%rbp), %rsi
        leaq    0x5e8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x5a0(%rbp), %rdi
        leaq    0x3a8(%rbp), %rsi
        leaq    0x288(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x288(%rbp), %rdi
        leaq    0x510(%rbp), %rsi
        leaq    0x558(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        movq    0x10(%r15), %rax
        subq    0x5a0(%rbp), %rax
        movq    %rax, 0x3a8(%rbp)
        movq    0x10(%r15), %rax
        subq    0x5a8(%rbp), %rax
        movq    %rax, 0x3b0(%rbp)
        movq    0x10(%r15), %rax
        subq    0x5b0(%rbp), %rax
        movq    %rax, 0x3b8(%rbp)
        movq    0x10(%r15), %rax
        subq    0x5b8(%rbp), %rax
        movq    %rax, 0x3c0(%rbp)
        movq    0x10(%r15), %rax
        subq    0x5c0(%rbp), %rax
        movq    %rax, 0x3c8(%rbp)
        movq    0x10(%r15), %rax
        subq    0x5c8(%rbp), %rax
        movq    %rax, 0x3d0(%rbp)
        movq    0x10(%r15), %rax
        subq    0x5d0(%rbp), %rax
        movq    %rax, 0x3d8(%rbp)
        movq    0x10(%r15), %rax
        subq    0x5d8(%rbp), %rax
        movq    %rax, 0x3e0(%rbp)
        movq    0x38(%r15), %rax
        subq    0x5e0(%rbp), %rax
        movq    %rax, 0x3e8(%rbp)
        movq    0x10(%r15), %rax
        subq    0x1390(%rbp), %rax
        movq    %rax, 0x558(%rbp)
        movq    0x10(%r15), %rax
        subq    0x1398(%rbp), %rax
        movq    %rax, 0x560(%rbp)
        movq    0x10(%r15), %rax
        subq    0x13a0(%rbp), %rax
        movq    %rax, 0x568(%rbp)
        movq    0x10(%r15), %rax
        subq    0x13a8(%rbp), %rax
        movq    %rax, 0x570(%rbp)
        movq    0x10(%r15), %rax
        subq    0x13b0(%rbp), %rax
        movq    %rax, 0x578(%rbp)
        movq    0x10(%r15), %rax
        subq    0x13b8(%rbp), %rax
        movq    %rax, 0x580(%rbp)
        movq    0x10(%r15), %rax
        subq    0x13c0(%rbp), %rax
        movq    %rax, 0x588(%rbp)
        movq    0x10(%r15), %rax
        subq    0x13c8(%rbp), %rax
        movq    %rax, 0x590(%rbp)
        movq    0x38(%r15), %rax
        subq    0x13d0(%rbp), %rax
        movq    %rax, 0x598(%rbp)
        leaq    0x5a0(%rbp), %rdi
        leaq    0x288(%rbp), %rsi
        leaq    0x1150(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x288(%rbp), %rdi
        leaq    0x480(%rbp), %rsi
        leaq    0x1348(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x5e8(%rbp), %rdi
        leaq    0x1228(%rbp), %rsi
        leaq    0x318(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x1108(%rbp), %rdi
        leaq    0x5a0(%rbp), %rsi
        leaq    0x5e8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x5a0(%rbp), %rdi
        leaq    0x1108(%rbp), %rsi
        leaq    0x288(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1150(%rbp), %rdi
        leaq    0x288(%rbp), %rsi
        leaq    0x5e8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        movq    0x5a0(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x5e8(%rbp)
        movq    0x5a8(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x5f0(%rbp)
        movq    0x5b0(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x5f8(%rbp)
        movq    0x5b8(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x600(%rbp)
        movq    0x5c0(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x608(%rbp)
        movq    0x5c8(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x610(%rbp)
        movq    0x5d0(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x618(%rbp)
        movq    0x5d8(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x620(%rbp)
        movq    0x5e0(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x628(%rbp)
        movq    0x1150(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x1390(%rbp)
        movq    0x1158(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x1398(%rbp)
        movq    0x1160(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x13a0(%rbp)
        movq    0x1168(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x13a8(%rbp)
        movq    0x1170(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x13b0(%rbp)
        movq    0x1178(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x13b8(%rbp)
        movq    0x1180(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x13c0(%rbp)
        movq    0x1188(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x13c8(%rbp)
        movq    0x1190(%rbp), %rax
        shlq    $1, %rax
        movq    %rax, 0x13d0(%rbp)
        leaq    0x13d8(%rbp), %rdi
        leaq    0x438(%rbp), %rsi
        leaq    0x360(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x360(%rbp), %rdi
        leaq    0x5e8(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x438(%rbp), %rdi
        leaq    0x1390(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x1390(%rbp), %rdi
        leaq    0x5a0(%rbp), %rsi
        leaq    0x360(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x5a0(%rbp), %rdi
        leaq    0x1150(%rbp), %rsi
        leaq    0x438(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1150(%rbp), %rdi
        leaq    0x13d8(%rbp), %rsi
        leaq    0x5e8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x5e8(%rbp), %rdi
        leaq    0x1150(%rbp), %rsi
        leaq    0x1b70(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        movq    0x10(%r15), %rax
        subq    0x240(%rbp), %rax
        movq    %rax, 0x1150(%rbp)
        movq    0x10(%r15), %rax
        subq    0x248(%rbp), %rax
        movq    %rax, 0x1158(%rbp)
        movq    0x10(%r15), %rax
        subq    0x250(%rbp), %rax
        movq    %rax, 0x1160(%rbp)
        movq    0x10(%r15), %rax
        subq    0x258(%rbp), %rax
        movq    %rax, 0x1168(%rbp)
        movq    0x10(%r15), %rax
        subq    0x260(%rbp), %rax
        movq    %rax, 0x1170(%rbp)
        movq    0x10(%r15), %rax
        subq    0x268(%rbp), %rax
        movq    %rax, 0x1178(%rbp)
        movq    0x10(%r15), %rax
        subq    0x270(%rbp), %rax
        movq    %rax, 0x1180(%rbp)
        movq    0x10(%r15), %rax
        subq    0x278(%rbp), %rax
        movq    %rax, 0x1188(%rbp)
        movq    0x38(%r15), %rax
        subq    0x280(%rbp), %rax
        movq    %rax, 0x1190(%rbp)
        leaq    0x240(%rbp), %rdi
        leaq    0x480(%rbp), %rsi
        leaq    0x360(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x480(%rbp), %rdi
        leaq    0x1348(%rbp), %rsi
        leaq    0x360(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1fa8(%rbp), %rdi
        leaq    0x2d0(%rbp), %rsi
        leaq    0x1390(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1348(%rbp), %rdi
        leaq    0x3f0(%rbp), %rsi
        leaq    0x360(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x2038(%rbp), %rdi
        leaq    0x1390(%rbp), %rsi
        leaq    0x1150(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x360(%rbp), %rdi
        leaq    0x318(%rbp), %rsi
        leaq    0x438(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x12b8(%rbp), %rdi
        leaq    0x3a8(%rbp), %rsi
        leaq    0x5a0(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x318(%rbp), %rdi
        leaq    0x1198(%rbp), %rsi
        leaq    0x438(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1738(%rbp), %rdi
        leaq    0x4c8(%rbp), %rsi
        leaq    0x5a0(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x3f0(%rbp), %rdi
        leaq    0x1228(%rbp), %rsi
        leaq    0x438(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x19c0(%rbp), %rdi
        leaq    0x558(%rbp), %rsi
        leaq    0x5a0(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x438(%rbp), %rdi
        leaq    0x510(%rbp), %rsi
        leaq    0x2d0(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x4c8(%rbp), %rdi
        leaq    0x510(%rbp), %rsi
        leaq    0x2d0(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_ladd)
        leaq    0x2d0(%rbp), %rdi
        leaq    0x1108(%rbp), %rsi
        leaq    0x438(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x438(%rbp), %rdi
        leaq    0x1108(%rbp), %rsi
        leaq    0x4c8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x4c8(%rbp), %rdi
        leaq    0x240(%rbp), %rsi
        leaq    0x480(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_ladd)
        leaq    0x240(%rbp), %rdi
        leaq    0x2d0(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x240(%rbp), %rdi
        leaq    0x240(%rbp), %rsi
        leaq    0x4c8(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x510(%rbp), %rdi
        leaq    0x438(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x510(%rbp), %rdi
        leaq    0x510(%rbp), %rsi
        leaq    0x4c8(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x4c8(%rbp), %rdi
        leaq    0x480(%rbp), %rsi
        leaq    0x240(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x5a0(%rbp), %rdi
        leaq    0x480(%rbp), %rsi
        leaq    0x510(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x1df8(%rbp), %rdi
        leaq    0x2d0(%rbp), %rsi
        leaq    0x4c8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1df8(%rbp), %rdi
        leaq    0x1df8(%rbp), %rsi
        leaq    0x1fa8(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x1d68(%rbp), %rdi
        leaq    0x438(%rbp), %rsi
        leaq    0x5a0(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1d68(%rbp), %rdi
        leaq    0x1d68(%rbp), %rsi
        leaq    0x1fa8(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_ladd)
        leaq    0x2d0(%rbp), %rdi
        leaq    0x558(%rbp), %rsi
        leaq    0x3a8(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x438(%rbp), %rdi
        leaq    0x558(%rbp), %rsi
        leaq    0x3a8(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_ladd)
        leaq    0x3a8(%rbp), %rdi
        leaq    0x2d0(%rbp), %rsi
        leaq    0x288(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x2d0(%rbp), %rdi
        leaq    0x438(%rbp), %rsi
        leaq    0x288(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x288(%rbp), %rdi
        leaq    0x3f0(%rbp), %rsi
        leaq    0x360(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_ladd)
        leaq    0x438(%rbp), %rdi
        leaq    0x3a8(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x438(%rbp), %rdi
        leaq    0x438(%rbp), %rsi
        leaq    0x288(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x4c8(%rbp), %rdi
        leaq    0x2d0(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x4c8(%rbp), %rdi
        leaq    0x4c8(%rbp), %rsi
        leaq    0x288(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x288(%rbp), %rdi
        leaq    0x360(%rbp), %rsi
        leaq    0x438(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x558(%rbp), %rdi
        leaq    0x360(%rbp), %rsi
        leaq    0x4c8(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x1e40(%rbp), %rdi
        leaq    0x3a8(%rbp), %rsi
        leaq    0x288(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1e40(%rbp), %rdi
        leaq    0x1e40(%rbp), %rsi
        leaq    0x12b8(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x1978(%rbp), %rdi
        leaq    0x2d0(%rbp), %rsi
        leaq    0x558(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1978(%rbp), %rdi
        leaq    0x1978(%rbp), %rsi
        leaq    0x12b8(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_ladd)
        leaq    0x288(%rbp), %rdi
        leaq    0x318(%rbp), %rsi
        leaq    0x480(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x2d0(%rbp), %rdi
        leaq    0x318(%rbp), %rsi
        leaq    0x1348(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x3a8(%rbp), %rdi
        leaq    0x318(%rbp), %rsi
        leaq    0x510(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x558(%rbp), %rdi
        leaq    0x318(%rbp), %rsi
        leaq    0x240(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x5a0(%rbp), %rdi
        leaq    0x3f0(%rbp), %rsi
        leaq    0x480(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x1108(%rbp), %rdi
        leaq    0x3f0(%rbp), %rsi
        leaq    0x1348(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x1150(%rbp), %rdi
        leaq    0x3f0(%rbp), %rsi
        leaq    0x510(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x1198(%rbp), %rdi
        leaq    0x3f0(%rbp), %rsi
        leaq    0x240(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x1228(%rbp), %rdi
        leaq    0x360(%rbp), %rsi
        leaq    0x480(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x1390(%rbp), %rdi
        leaq    0x360(%rbp), %rsi
        leaq    0x1348(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x13d8(%rbp), %rdi
        leaq    0x4c8(%rbp), %rsi
        leaq    0x480(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x1420(%rbp), %rdi
        leaq    0x4c8(%rbp), %rsi
        leaq    0x1348(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x1468(%rbp), %rdi
        leaq    0x438(%rbp), %rsi
        leaq    0x480(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x14b0(%rbp), %rdi
        leaq    0x438(%rbp), %rsi
        leaq    0x1348(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        movq    0x288(%rbp), %rax
        movq    %rax, 0x14f8(%rbp)
        movq    0x290(%rbp), %rax
        movq    %rax, 0x1500(%rbp)
        movq    0x298(%rbp), %rax
        movq    %rax, 0x1508(%rbp)
        movq    0x2a0(%rbp), %rax
        movq    %rax, 0x1510(%rbp)
        movq    0x2a8(%rbp), %rax
        movq    %rax, 0x1518(%rbp)
        movq    0x2b0(%rbp), %rax
        movq    %rax, 0x1520(%rbp)
        movq    0x2b8(%rbp), %rax
        movq    %rax, 0x1528(%rbp)
        movq    0x2c0(%rbp), %rax
        movq    %rax, 0x1530(%rbp)
        movq    0x2c8(%rbp), %rax
        movq    %rax, 0x1538(%rbp)
        movq    0x14b0(%rbp), %rax
        movq    %rax, 0x1588(%rbp)
        movq    0x14b8(%rbp), %rax
        movq    %rax, 0x1590(%rbp)
        movq    0x14c0(%rbp), %rax
        movq    %rax, 0x1598(%rbp)
        movq    0x14c8(%rbp), %rax
        movq    %rax, 0x15a0(%rbp)
        movq    0x14d0(%rbp), %rax
        movq    %rax, 0x15a8(%rbp)
        movq    0x14d8(%rbp), %rax
        movq    %rax, 0x15b0(%rbp)
        movq    0x14e0(%rbp), %rax
        movq    %rax, 0x15b8(%rbp)
        movq    0x14e8(%rbp), %rax
        movq    %rax, 0x15c0(%rbp)
        movq    0x14f0(%rbp), %rax
        movq    %rax, 0x15c8(%rbp)
        leaq    0x14b0(%rbp), %rdi
        leaq    0x14f8(%rbp), %rsi
        leaq    0x2d0(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1618(%rbp), %rdi
        leaq    0x1588(%rbp), %rsi
        leaq    0x1468(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x16a8(%rbp), %rdi
        leaq    0x14b0(%rbp), %rsi
        leaq    0x3a8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x17c8(%rbp), %rdi
        leaq    0x1618(%rbp), %rsi
        leaq    0x1420(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1810(%rbp), %rdi
        leaq    0x16a8(%rbp), %rsi
        leaq    0x558(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1858(%rbp), %rdi
        leaq    0x17c8(%rbp), %rsi
        leaq    0x13d8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x18e8(%rbp), %rdi
        leaq    0x1810(%rbp), %rsi
        leaq    0x5a0(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1a50(%rbp), %rdi
        leaq    0x1858(%rbp), %rsi
        leaq    0x1390(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1a98(%rbp), %rdi
        leaq    0x18e8(%rbp), %rsi
        leaq    0x1108(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1ae0(%rbp), %rdi
        leaq    0x1a50(%rbp), %rsi
        leaq    0x1228(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1b28(%rbp), %rdi
        leaq    0x1a98(%rbp), %rsi
        leaq    0x1150(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1b70(%rbp), %rdi
        leaq    0x1ae0(%rbp), %rsi
        leaq    0x1198(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1bb8(%rbp), %rdi
        leaq    0x1b28(%rbp), %rsi
        leaq    0x1198(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1198(%rbp), %rdi
        leaq    0x1b70(%rbp), %rsi
        leaq    0x1150(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1150(%rbp), %rdi
        leaq    0x1bb8(%rbp), %rsi
        leaq    0x1228(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1228(%rbp), %rdi
        leaq    0x1198(%rbp), %rsi
        leaq    0x1108(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1108(%rbp), %rdi
        leaq    0x1150(%rbp), %rsi
        leaq    0x1390(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1390(%rbp), %rdi
        leaq    0x1228(%rbp), %rsi
        leaq    0x5a0(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x5a0(%rbp), %rdi
        leaq    0x1108(%rbp), %rsi
        leaq    0x13d8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x13d8(%rbp), %rdi
        leaq    0x1390(%rbp), %rsi
        leaq    0x558(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x558(%rbp), %rdi
        leaq    0x5a0(%rbp), %rsi
        leaq    0x1420(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1420(%rbp), %rdi
        leaq    0x13d8(%rbp), %rsi
        leaq    0x3a8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x3a8(%rbp), %rdi
        leaq    0x558(%rbp), %rsi
        leaq    0x1468(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1468(%rbp), %rdi
        leaq    0x1420(%rbp), %rsi
        leaq    0x2d0(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x2d0(%rbp), %rdi
        leaq    0x1468(%rbp), %rsi
        leaq    0x288(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        movq    0x1468(%rbp), %rax
        movq    %rax, 0x1540(%rbp)
        movq    0x1470(%rbp), %rax
        movq    %rax, 0x1548(%rbp)
        movq    0x1478(%rbp), %rax
        movq    %rax, 0x1550(%rbp)
        movq    0x1480(%rbp), %rax
        movq    %rax, 0x1558(%rbp)
        movq    0x1488(%rbp), %rax
        movq    %rax, 0x1560(%rbp)
        movq    0x1490(%rbp), %rax
        movq    %rax, 0x1568(%rbp)
        movq    0x1498(%rbp), %rax
        movq    %rax, 0x1570(%rbp)
        movq    0x14a0(%rbp), %rax
        movq    %rax, 0x1578(%rbp)
        movq    0x14a8(%rbp), %rax
        movq    %rax, 0x1580(%rbp)
        movq    0x3a8(%rbp), %rax
        movq    %rax, 0x1ff0(%rbp)
        movq    0x3b0(%rbp), %rax
        movq    %rax, 0x1ff8(%rbp)
        movq    0x3b8(%rbp), %rax
        movq    %rax, 0x2000(%rbp)
        movq    0x3c0(%rbp), %rax
        movq    %rax, 0x2008(%rbp)
        movq    0x3c8(%rbp), %rax
        movq    %rax, 0x2010(%rbp)
        movq    0x3d0(%rbp), %rax
        movq    %rax, 0x2018(%rbp)
        movq    0x3d8(%rbp), %rax
        movq    %rax, 0x2020(%rbp)
        movq    0x3e0(%rbp), %rax
        movq    %rax, 0x2028(%rbp)
        movq    0x3e8(%rbp), %rax
        movq    %rax, 0x2030(%rbp)
        leaq    0x288(%rbp), %rdi
        leaq    0x2d0(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x970(%rbp), %rdi
        leaq    0x5e8(%rbp), %rsi
        leaq    0x2d0(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x3a8(%rbp), %rdi
        leaq    0x2d0(%rbp), %rsi
        leaq    0x288(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x15d0(%rbp), %rdi
        leaq    0x1420(%rbp), %rsi
        leaq    0x14f8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1660(%rbp), %rdi
        leaq    0x14b0(%rbp), %rsi
        leaq    0x13d8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x16f0(%rbp), %rdi
        leaq    0x16a8(%rbp), %rsi
        leaq    0x1390(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1c00(%rbp), %rdi
        leaq    0x1810(%rbp), %rsi
        leaq    0x1228(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1c90(%rbp), %rdi
        leaq    0x18e8(%rbp), %rsi
        leaq    0x1198(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1d20(%rbp), %rdi
        leaq    0x1a98(%rbp), %rsi
        leaq    0x1b70(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1db0(%rbp), %rdi
        leaq    0x1b28(%rbp), %rsi
        leaq    0x1ae0(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x11e0(%rbp), %rdi
        leaq    0x1bb8(%rbp), %rsi
        leaq    0x1a50(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1270(%rbp), %rdi
        leaq    0x1150(%rbp), %rsi
        leaq    0x1858(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x18a0(%rbp), %rdi
        leaq    0x1108(%rbp), %rsi
        leaq    0x17c8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1930(%rbp), %rdi
        leaq    0x5a0(%rbp), %rsi
        leaq    0x1618(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1f60(%rbp), %rdi
        leaq    0x558(%rbp), %rsi
        leaq    0x1588(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1300(%rbp), %rdi
        leaq    0x318(%rbp), %rsi
        leaq    0x288(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1a08(%rbp), %rdi
        leaq    0x3f0(%rbp), %rsi
        leaq    0x288(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x10c0(%rbp), %rdi
        leaq    0x360(%rbp), %rsi
        leaq    0x288(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1780(%rbp), %rdi
        leaq    0x4c8(%rbp), %rsi
        leaq    0x288(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1e88(%rbp), %rdi
        leaq    0x438(%rbp), %rsi
        leaq    0x288(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0xe80(%rbp), %rdi
        leaq    0x480(%rbp), %rsi
        leaq    0x288(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0xec8(%rbp), %rdi
        leaq    0x1fa8(%rbp), %rsi
        leaq    0x3a8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0xf10(%rbp), %rdi
        leaq    0x1348(%rbp), %rsi
        leaq    0x288(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0xf58(%rbp), %rdi
        leaq    0x2038(%rbp), %rsi
        leaq    0x3a8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0xfa0(%rbp), %rdi
        leaq    0x510(%rbp), %rsi
        leaq    0x288(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0xfe8(%rbp), %rdi
        leaq    0x1d68(%rbp), %rsi
        leaq    0x3a8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1030(%rbp), %rdi
        leaq    0x240(%rbp), %rsi
        leaq    0x288(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x1078(%rbp), %rdi
        leaq    0x1df8(%rbp), %rsi
        leaq    0x3a8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x9b8(%rbp), %rdi
        leaq    0x970(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_tmain)

// ****************************************************************************
// Local routine: one level of the table: from xc, vc, xo, yo, vo, l at
// %rbp + 576, ... (6 x 72 bytes) the entries C + O and C - O
// (4 x 72 bytes at %rbp + 1008).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_level)

        .balign 64
Lp521_jscalarmul_level:
        CFI_START
        leaq    0x510(%rbp), %rdi
        leaq    0x288(%rbp), %rsi
        leaq    0x360(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x558(%rbp), %rdi
        leaq    0x288(%rbp), %rsi
        leaq    0x360(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_ladd)
        leaq    0x5a0(%rbp), %rdi
        leaq    0x3a8(%rbp), %rsi
        leaq    0x510(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x510(%rbp), %rdi
        leaq    0x3a8(%rbp), %rsi
        leaq    0x558(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x558(%rbp), %rdi
        leaq    0x240(%rbp), %rsi
        leaq    0x2d0(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_ladd)
        leaq    0x3f0(%rbp), %rdi
        leaq    0x5a0(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x3f0(%rbp), %rdi
        leaq    0x3f0(%rbp), %rsi
        leaq    0x558(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x480(%rbp), %rdi
        leaq    0x510(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_ksqr)
        leaq    0x480(%rbp), %rdi
        leaq    0x480(%rbp), %rsi
        leaq    0x558(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x558(%rbp), %rdi
        leaq    0x2d0(%rbp), %rsi
        leaq    0x3f0(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x5e8(%rbp), %rdi
        leaq    0x2d0(%rbp), %rsi
        leaq    0x480(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x438(%rbp), %rdi
        leaq    0x5a0(%rbp), %rsi
        leaq    0x558(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x438(%rbp), %rdi
        leaq    0x438(%rbp), %rsi
        leaq    0x318(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_lsub)
        leaq    0x4c8(%rbp), %rdi
        leaq    0x510(%rbp), %rsi
        leaq    0x5e8(%rbp), %rcx
        CFI_CALL(Lp521_jscalarmul_kmul)
        leaq    0x4c8(%rbp), %rdi
        leaq    0x4c8(%rbp), %rsi
        leaq    0x318(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmul_ladd)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_level)

// ****************************************************************************
// Local routine: the table of P, 3P, ..., 63P at the common scale F
// (entry j at %rbp + 3712 + 144 j: x then y), F and F^2: the main part,
// then the 14 levels (inputs copied to the level slots, outputs copied
// to the entries).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_table)

        .balign 64
Lp521_jscalarmul_table:
        CFI_START
        CFI_CALL(Lp521_jscalarmul_tmain)
        leaq    576(%rbp), %rdi
        leaq    4864(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    648(%rbp), %rdi
        leaq    5944(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    720(%rbp), %rdi
        leaq    3712(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    792(%rbp), %rdi
        leaq    3784(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    864(%rbp), %rdi
        leaq    8104(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    936(%rbp), %rdi
        leaq    5440(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        leaq    5440(%rbp), %rdi
        leaq    1008(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    5512(%rbp), %rdi
        leaq    1080(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    5296(%rbp), %rdi
        leaq    1152(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    5368(%rbp), %rdi
        leaq    1224(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    576(%rbp), %rdi
        leaq    4864(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    648(%rbp), %rdi
        leaq    5944(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    720(%rbp), %rdi
        leaq    3856(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    792(%rbp), %rdi
        leaq    3928(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    864(%rbp), %rdi
        leaq    8248(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    936(%rbp), %rdi
        leaq    5584(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        leaq    5584(%rbp), %rdi
        leaq    1008(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    5656(%rbp), %rdi
        leaq    1080(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    5152(%rbp), %rdi
        leaq    1152(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    5224(%rbp), %rdi
        leaq    1224(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    576(%rbp), %rdi
        leaq    4864(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    648(%rbp), %rdi
        leaq    5944(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    720(%rbp), %rdi
        leaq    4000(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    792(%rbp), %rdi
        leaq    4072(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    864(%rbp), %rdi
        leaq    7528(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    936(%rbp), %rdi
        leaq    5728(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        leaq    5728(%rbp), %rdi
        leaq    1008(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    5800(%rbp), %rdi
        leaq    1080(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    5008(%rbp), %rdi
        leaq    1152(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    5080(%rbp), %rdi
        leaq    1224(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    576(%rbp), %rdi
        leaq    4864(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    648(%rbp), %rdi
        leaq    5944(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    720(%rbp), %rdi
        leaq    4144(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    792(%rbp), %rdi
        leaq    4216(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    864(%rbp), %rdi
        leaq    7672(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    936(%rbp), %rdi
        leaq    5872(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        leaq    5872(%rbp), %rdi
        leaq    1008(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    5944(%rbp), %rdi
        leaq    1080(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    4864(%rbp), %rdi
        leaq    1152(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    4936(%rbp), %rdi
        leaq    1224(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    576(%rbp), %rdi
        leaq    6664(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    648(%rbp), %rdi
        leaq    6592(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    720(%rbp), %rdi
        leaq    3712(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    792(%rbp), %rdi
        leaq    3784(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    864(%rbp), %rdi
        leaq    8104(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    936(%rbp), %rdi
        leaq    7168(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        leaq    7168(%rbp), %rdi
        leaq    1008(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    7240(%rbp), %rdi
        leaq    1080(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    7024(%rbp), %rdi
        leaq    1152(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    7096(%rbp), %rdi
        leaq    1224(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    576(%rbp), %rdi
        leaq    6664(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    648(%rbp), %rdi
        leaq    6592(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    720(%rbp), %rdi
        leaq    3856(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    792(%rbp), %rdi
        leaq    3928(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    864(%rbp), %rdi
        leaq    8248(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    936(%rbp), %rdi
        leaq    7312(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        leaq    7312(%rbp), %rdi
        leaq    1008(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    7384(%rbp), %rdi
        leaq    1080(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    6880(%rbp), %rdi
        leaq    1152(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    6952(%rbp), %rdi
        leaq    1224(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    576(%rbp), %rdi
        leaq    6664(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    648(%rbp), %rdi
        leaq    6592(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    720(%rbp), %rdi
        leaq    4000(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    792(%rbp), %rdi
        leaq    4072(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    864(%rbp), %rdi
        leaq    7528(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    936(%rbp), %rdi
        leaq    7456(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        leaq    7456(%rbp), %rdi
        leaq    1008(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    7528(%rbp), %rdi
        leaq    1080(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    6736(%rbp), %rdi
        leaq    1152(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    6808(%rbp), %rdi
        leaq    1224(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    576(%rbp), %rdi
        leaq    6664(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    648(%rbp), %rdi
        leaq    6592(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    720(%rbp), %rdi
        leaq    4144(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    792(%rbp), %rdi
        leaq    4216(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    864(%rbp), %rdi
        leaq    7672(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    936(%rbp), %rdi
        leaq    7600(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        leaq    7600(%rbp), %rdi
        leaq    1008(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    7672(%rbp), %rdi
        leaq    1080(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    6592(%rbp), %rdi
        leaq    1152(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    6664(%rbp), %rdi
        leaq    1224(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    576(%rbp), %rdi
        leaq    4288(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    648(%rbp), %rdi
        leaq    4792(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    720(%rbp), %rdi
        leaq    3712(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    792(%rbp), %rdi
        leaq    3784(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    864(%rbp), %rdi
        leaq    8104(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    936(%rbp), %rdi
        leaq    4576(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        leaq    4576(%rbp), %rdi
        leaq    1008(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    4648(%rbp), %rdi
        leaq    1080(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    4432(%rbp), %rdi
        leaq    1152(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    4504(%rbp), %rdi
        leaq    1224(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    576(%rbp), %rdi
        leaq    4288(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    648(%rbp), %rdi
        leaq    4792(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    720(%rbp), %rdi
        leaq    3856(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    792(%rbp), %rdi
        leaq    3928(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    864(%rbp), %rdi
        leaq    8248(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    936(%rbp), %rdi
        leaq    4720(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        leaq    4720(%rbp), %rdi
        leaq    1008(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    4792(%rbp), %rdi
        leaq    1080(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    4288(%rbp), %rdi
        leaq    1152(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    4360(%rbp), %rdi
        leaq    1224(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    576(%rbp), %rdi
        leaq    6016(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    648(%rbp), %rdi
        leaq    6520(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    720(%rbp), %rdi
        leaq    3712(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    792(%rbp), %rdi
        leaq    3784(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    864(%rbp), %rdi
        leaq    8104(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    936(%rbp), %rdi
        leaq    6304(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        leaq    6304(%rbp), %rdi
        leaq    1008(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    6376(%rbp), %rdi
        leaq    1080(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    6160(%rbp), %rdi
        leaq    1152(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    6232(%rbp), %rdi
        leaq    1224(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    576(%rbp), %rdi
        leaq    6016(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    648(%rbp), %rdi
        leaq    6520(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    720(%rbp), %rdi
        leaq    3856(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    792(%rbp), %rdi
        leaq    3928(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    864(%rbp), %rdi
        leaq    8248(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    936(%rbp), %rdi
        leaq    6448(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        leaq    6448(%rbp), %rdi
        leaq    1008(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    6520(%rbp), %rdi
        leaq    1080(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    6016(%rbp), %rdi
        leaq    1152(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    6088(%rbp), %rdi
        leaq    1224(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    576(%rbp), %rdi
        leaq    7816(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    648(%rbp), %rdi
        leaq    7744(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    720(%rbp), %rdi
        leaq    3712(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    792(%rbp), %rdi
        leaq    3784(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    864(%rbp), %rdi
        leaq    8104(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    936(%rbp), %rdi
        leaq    8032(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        leaq    8032(%rbp), %rdi
        leaq    1008(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    8104(%rbp), %rdi
        leaq    1080(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    7888(%rbp), %rdi
        leaq    1152(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    7960(%rbp), %rdi
        leaq    1224(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    576(%rbp), %rdi
        leaq    7816(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    648(%rbp), %rdi
        leaq    7744(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    720(%rbp), %rdi
        leaq    3856(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    792(%rbp), %rdi
        leaq    3928(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    864(%rbp), %rdi
        leaq    8248(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    936(%rbp), %rdi
        leaq    8176(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        CFI_CALL(Lp521_jscalarmul_level)
        leaq    8176(%rbp), %rdi
        leaq    1008(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    8248(%rbp), %rdi
        leaq    1080(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    7744(%rbp), %rdi
        leaq    1152(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_copy9)
        leaq    7816(%rbp), %rdi
        leaq    1224(%rbp), %rsi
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
        leaq    3712(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_planeg)
        leaq    4864(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_planeg)
        leaq    6016(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_planeg)
        leaq    7168(%rbp), %rsi
        CFI_CALL(Lp521_jscalarmul_planeg)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_planes)

// ****************************************************************************
// Local routine: the 8 entries (1152 bytes) of a group at %rsi to their 36
// dword planes (plane q = dword q of the 8 entries, at %rsi + 32 q), through
// the buffer at %rbp + 2560.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_planeg)

        .balign 64
Lp521_jscalarmul_planeg:
        CFI_START
        vmovdqu 0(%rsi), %ymm0
        vmovdqu %ymm0, 2560(%rbp)
        vmovdqu 32(%rsi), %ymm0
        vmovdqu %ymm0, 2592(%rbp)
        vmovdqu 64(%rsi), %ymm0
        vmovdqu %ymm0, 2624(%rbp)
        vmovdqu 96(%rsi), %ymm0
        vmovdqu %ymm0, 2656(%rbp)
        vmovdqu 128(%rsi), %ymm0
        vmovdqu %ymm0, 2688(%rbp)
        vmovdqu 160(%rsi), %ymm0
        vmovdqu %ymm0, 2720(%rbp)
        vmovdqu 192(%rsi), %ymm0
        vmovdqu %ymm0, 2752(%rbp)
        vmovdqu 224(%rsi), %ymm0
        vmovdqu %ymm0, 2784(%rbp)
        vmovdqu 256(%rsi), %ymm0
        vmovdqu %ymm0, 2816(%rbp)
        vmovdqu 288(%rsi), %ymm0
        vmovdqu %ymm0, 2848(%rbp)
        vmovdqu 320(%rsi), %ymm0
        vmovdqu %ymm0, 2880(%rbp)
        vmovdqu 352(%rsi), %ymm0
        vmovdqu %ymm0, 2912(%rbp)
        vmovdqu 384(%rsi), %ymm0
        vmovdqu %ymm0, 2944(%rbp)
        vmovdqu 416(%rsi), %ymm0
        vmovdqu %ymm0, 2976(%rbp)
        vmovdqu 448(%rsi), %ymm0
        vmovdqu %ymm0, 3008(%rbp)
        vmovdqu 480(%rsi), %ymm0
        vmovdqu %ymm0, 3040(%rbp)
        vmovdqu 512(%rsi), %ymm0
        vmovdqu %ymm0, 3072(%rbp)
        vmovdqu 544(%rsi), %ymm0
        vmovdqu %ymm0, 3104(%rbp)
        vmovdqu 576(%rsi), %ymm0
        vmovdqu %ymm0, 3136(%rbp)
        vmovdqu 608(%rsi), %ymm0
        vmovdqu %ymm0, 3168(%rbp)
        vmovdqu 640(%rsi), %ymm0
        vmovdqu %ymm0, 3200(%rbp)
        vmovdqu 672(%rsi), %ymm0
        vmovdqu %ymm0, 3232(%rbp)
        vmovdqu 704(%rsi), %ymm0
        vmovdqu %ymm0, 3264(%rbp)
        vmovdqu 736(%rsi), %ymm0
        vmovdqu %ymm0, 3296(%rbp)
        vmovdqu 768(%rsi), %ymm0
        vmovdqu %ymm0, 3328(%rbp)
        vmovdqu 800(%rsi), %ymm0
        vmovdqu %ymm0, 3360(%rbp)
        vmovdqu 832(%rsi), %ymm0
        vmovdqu %ymm0, 3392(%rbp)
        vmovdqu 864(%rsi), %ymm0
        vmovdqu %ymm0, 3424(%rbp)
        vmovdqu 896(%rsi), %ymm0
        vmovdqu %ymm0, 3456(%rbp)
        vmovdqu 928(%rsi), %ymm0
        vmovdqu %ymm0, 3488(%rbp)
        vmovdqu 960(%rsi), %ymm0
        vmovdqu %ymm0, 3520(%rbp)
        vmovdqu 992(%rsi), %ymm0
        vmovdqu %ymm0, 3552(%rbp)
        vmovdqu 1024(%rsi), %ymm0
        vmovdqu %ymm0, 3584(%rbp)
        vmovdqu 1056(%rsi), %ymm0
        vmovdqu %ymm0, 3616(%rbp)
        vmovdqu 1088(%rsi), %ymm0
        vmovdqu %ymm0, 3648(%rbp)
        vmovdqu 1120(%rsi), %ymm0
        vmovdqu %ymm0, 3680(%rbp)
        vmovdqu 2560(%rbp), %ymm0
        vmovdqu 2704(%rbp), %ymm1
        vmovdqu 2848(%rbp), %ymm2
        vmovdqu 2992(%rbp), %ymm3
        vmovdqu 3136(%rbp), %ymm4
        vmovdqu 3280(%rbp), %ymm5
        vmovdqu 3424(%rbp), %ymm6
        vmovdqu 3568(%rbp), %ymm7
        vpshufd $0xb1, %ymm1, %ymm8
        vpshufd $0xb1, %ymm0, %ymm9
        vpblendd $0xaa, %ymm8, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm9, %ymm1
        vpshufd $0xb1, %ymm3, %ymm8
        vpshufd $0xb1, %ymm2, %ymm9
        vpblendd $0xaa, %ymm8, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm9, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm8
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm9
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm8, %ymm0
        vmovdqa %ymm9, %ymm1
        vpshufd $0xb1, %ymm5, %ymm8
        vpshufd $0xb1, %ymm4, %ymm9
        vpblendd $0xaa, %ymm8, %ymm4, %ymm4
        vpblendd $0xaa, %ymm5, %ymm9, %ymm5
        vpshufd $0xb1, %ymm7, %ymm8
        vpshufd $0xb1, %ymm6, %ymm9
        vpblendd $0xaa, %ymm8, %ymm6, %ymm6
        vpblendd $0xaa, %ymm7, %ymm9, %ymm7
        vpunpcklqdq %ymm6, %ymm4, %ymm8
        vpunpckhqdq %ymm6, %ymm4, %ymm6
        vpunpcklqdq %ymm7, %ymm5, %ymm9
        vpunpckhqdq %ymm7, %ymm5, %ymm7
        vmovdqa %ymm8, %ymm4
        vmovdqa %ymm9, %ymm5
        vperm2i128 $0x20, %ymm4, %ymm0, %ymm8
        vperm2i128 $0x31, %ymm4, %ymm0, %ymm4
        vmovdqa %ymm8, %ymm0
        vperm2i128 $0x20, %ymm5, %ymm1, %ymm8
        vperm2i128 $0x31, %ymm5, %ymm1, %ymm5
        vmovdqa %ymm8, %ymm1
        vperm2i128 $0x20, %ymm6, %ymm2, %ymm8
        vperm2i128 $0x31, %ymm6, %ymm2, %ymm6
        vmovdqa %ymm8, %ymm2
        vperm2i128 $0x20, %ymm7, %ymm3, %ymm8
        vperm2i128 $0x31, %ymm7, %ymm3, %ymm7
        vmovdqa %ymm8, %ymm3
        vmovdqu %ymm0, 0(%rsi)
        vmovdqu %ymm1, 32(%rsi)
        vmovdqu %ymm2, 64(%rsi)
        vmovdqu %ymm3, 96(%rsi)
        vmovdqu %ymm4, 128(%rsi)
        vmovdqu %ymm5, 160(%rsi)
        vmovdqu %ymm6, 192(%rsi)
        vmovdqu %ymm7, 224(%rsi)
        vmovdqu 2592(%rbp), %ymm0
        vmovdqu 2736(%rbp), %ymm1
        vmovdqu 2880(%rbp), %ymm2
        vmovdqu 3024(%rbp), %ymm3
        vmovdqu 3168(%rbp), %ymm4
        vmovdqu 3312(%rbp), %ymm5
        vmovdqu 3456(%rbp), %ymm6
        vmovdqu 3600(%rbp), %ymm7
        vpshufd $0xb1, %ymm1, %ymm8
        vpshufd $0xb1, %ymm0, %ymm9
        vpblendd $0xaa, %ymm8, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm9, %ymm1
        vpshufd $0xb1, %ymm3, %ymm8
        vpshufd $0xb1, %ymm2, %ymm9
        vpblendd $0xaa, %ymm8, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm9, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm8
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm9
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm8, %ymm0
        vmovdqa %ymm9, %ymm1
        vpshufd $0xb1, %ymm5, %ymm8
        vpshufd $0xb1, %ymm4, %ymm9
        vpblendd $0xaa, %ymm8, %ymm4, %ymm4
        vpblendd $0xaa, %ymm5, %ymm9, %ymm5
        vpshufd $0xb1, %ymm7, %ymm8
        vpshufd $0xb1, %ymm6, %ymm9
        vpblendd $0xaa, %ymm8, %ymm6, %ymm6
        vpblendd $0xaa, %ymm7, %ymm9, %ymm7
        vpunpcklqdq %ymm6, %ymm4, %ymm8
        vpunpckhqdq %ymm6, %ymm4, %ymm6
        vpunpcklqdq %ymm7, %ymm5, %ymm9
        vpunpckhqdq %ymm7, %ymm5, %ymm7
        vmovdqa %ymm8, %ymm4
        vmovdqa %ymm9, %ymm5
        vperm2i128 $0x20, %ymm4, %ymm0, %ymm8
        vperm2i128 $0x31, %ymm4, %ymm0, %ymm4
        vmovdqa %ymm8, %ymm0
        vperm2i128 $0x20, %ymm5, %ymm1, %ymm8
        vperm2i128 $0x31, %ymm5, %ymm1, %ymm5
        vmovdqa %ymm8, %ymm1
        vperm2i128 $0x20, %ymm6, %ymm2, %ymm8
        vperm2i128 $0x31, %ymm6, %ymm2, %ymm6
        vmovdqa %ymm8, %ymm2
        vperm2i128 $0x20, %ymm7, %ymm3, %ymm8
        vperm2i128 $0x31, %ymm7, %ymm3, %ymm7
        vmovdqa %ymm8, %ymm3
        vmovdqu %ymm0, 256(%rsi)
        vmovdqu %ymm1, 288(%rsi)
        vmovdqu %ymm2, 320(%rsi)
        vmovdqu %ymm3, 352(%rsi)
        vmovdqu %ymm4, 384(%rsi)
        vmovdqu %ymm5, 416(%rsi)
        vmovdqu %ymm6, 448(%rsi)
        vmovdqu %ymm7, 480(%rsi)
        vmovdqu 2624(%rbp), %ymm0
        vmovdqu 2768(%rbp), %ymm1
        vmovdqu 2912(%rbp), %ymm2
        vmovdqu 3056(%rbp), %ymm3
        vmovdqu 3200(%rbp), %ymm4
        vmovdqu 3344(%rbp), %ymm5
        vmovdqu 3488(%rbp), %ymm6
        vmovdqu 3632(%rbp), %ymm7
        vpshufd $0xb1, %ymm1, %ymm8
        vpshufd $0xb1, %ymm0, %ymm9
        vpblendd $0xaa, %ymm8, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm9, %ymm1
        vpshufd $0xb1, %ymm3, %ymm8
        vpshufd $0xb1, %ymm2, %ymm9
        vpblendd $0xaa, %ymm8, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm9, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm8
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm9
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm8, %ymm0
        vmovdqa %ymm9, %ymm1
        vpshufd $0xb1, %ymm5, %ymm8
        vpshufd $0xb1, %ymm4, %ymm9
        vpblendd $0xaa, %ymm8, %ymm4, %ymm4
        vpblendd $0xaa, %ymm5, %ymm9, %ymm5
        vpshufd $0xb1, %ymm7, %ymm8
        vpshufd $0xb1, %ymm6, %ymm9
        vpblendd $0xaa, %ymm8, %ymm6, %ymm6
        vpblendd $0xaa, %ymm7, %ymm9, %ymm7
        vpunpcklqdq %ymm6, %ymm4, %ymm8
        vpunpckhqdq %ymm6, %ymm4, %ymm6
        vpunpcklqdq %ymm7, %ymm5, %ymm9
        vpunpckhqdq %ymm7, %ymm5, %ymm7
        vmovdqa %ymm8, %ymm4
        vmovdqa %ymm9, %ymm5
        vperm2i128 $0x20, %ymm4, %ymm0, %ymm8
        vperm2i128 $0x31, %ymm4, %ymm0, %ymm4
        vmovdqa %ymm8, %ymm0
        vperm2i128 $0x20, %ymm5, %ymm1, %ymm8
        vperm2i128 $0x31, %ymm5, %ymm1, %ymm5
        vmovdqa %ymm8, %ymm1
        vperm2i128 $0x20, %ymm6, %ymm2, %ymm8
        vperm2i128 $0x31, %ymm6, %ymm2, %ymm6
        vmovdqa %ymm8, %ymm2
        vperm2i128 $0x20, %ymm7, %ymm3, %ymm8
        vperm2i128 $0x31, %ymm7, %ymm3, %ymm7
        vmovdqa %ymm8, %ymm3
        vmovdqu %ymm0, 512(%rsi)
        vmovdqu %ymm1, 544(%rsi)
        vmovdqu %ymm2, 576(%rsi)
        vmovdqu %ymm3, 608(%rsi)
        vmovdqu %ymm4, 640(%rsi)
        vmovdqu %ymm5, 672(%rsi)
        vmovdqu %ymm6, 704(%rsi)
        vmovdqu %ymm7, 736(%rsi)
        vmovdqu 2656(%rbp), %ymm0
        vmovdqu 2800(%rbp), %ymm1
        vmovdqu 2944(%rbp), %ymm2
        vmovdqu 3088(%rbp), %ymm3
        vmovdqu 3232(%rbp), %ymm4
        vmovdqu 3376(%rbp), %ymm5
        vmovdqu 3520(%rbp), %ymm6
        vmovdqu 3664(%rbp), %ymm7
        vpshufd $0xb1, %ymm1, %ymm8
        vpshufd $0xb1, %ymm0, %ymm9
        vpblendd $0xaa, %ymm8, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm9, %ymm1
        vpshufd $0xb1, %ymm3, %ymm8
        vpshufd $0xb1, %ymm2, %ymm9
        vpblendd $0xaa, %ymm8, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm9, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm8
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm9
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm8, %ymm0
        vmovdqa %ymm9, %ymm1
        vpshufd $0xb1, %ymm5, %ymm8
        vpshufd $0xb1, %ymm4, %ymm9
        vpblendd $0xaa, %ymm8, %ymm4, %ymm4
        vpblendd $0xaa, %ymm5, %ymm9, %ymm5
        vpshufd $0xb1, %ymm7, %ymm8
        vpshufd $0xb1, %ymm6, %ymm9
        vpblendd $0xaa, %ymm8, %ymm6, %ymm6
        vpblendd $0xaa, %ymm7, %ymm9, %ymm7
        vpunpcklqdq %ymm6, %ymm4, %ymm8
        vpunpckhqdq %ymm6, %ymm4, %ymm6
        vpunpcklqdq %ymm7, %ymm5, %ymm9
        vpunpckhqdq %ymm7, %ymm5, %ymm7
        vmovdqa %ymm8, %ymm4
        vmovdqa %ymm9, %ymm5
        vperm2i128 $0x20, %ymm4, %ymm0, %ymm8
        vperm2i128 $0x31, %ymm4, %ymm0, %ymm4
        vmovdqa %ymm8, %ymm0
        vperm2i128 $0x20, %ymm5, %ymm1, %ymm8
        vperm2i128 $0x31, %ymm5, %ymm1, %ymm5
        vmovdqa %ymm8, %ymm1
        vperm2i128 $0x20, %ymm6, %ymm2, %ymm8
        vperm2i128 $0x31, %ymm6, %ymm2, %ymm6
        vmovdqa %ymm8, %ymm2
        vperm2i128 $0x20, %ymm7, %ymm3, %ymm8
        vperm2i128 $0x31, %ymm7, %ymm3, %ymm7
        vmovdqa %ymm8, %ymm3
        vmovdqu %ymm0, 768(%rsi)
        vmovdqu %ymm1, 800(%rsi)
        vmovdqu %ymm2, 832(%rsi)
        vmovdqu %ymm3, 864(%rsi)
        vmovdqu %ymm4, 896(%rsi)
        vmovdqu %ymm5, 928(%rsi)
        vmovdqu %ymm6, 960(%rsi)
        vmovdqu %ymm7, 992(%rsi)
        vmovdqu 2688(%rbp), %xmm0
        vmovdqu 2832(%rbp), %xmm1
        vmovdqu 2976(%rbp), %xmm2
        vmovdqu 3120(%rbp), %xmm3
        vmovdqu 3264(%rbp), %xmm4
        vmovdqu 3408(%rbp), %xmm5
        vmovdqu 3552(%rbp), %xmm6
        vmovdqu 3696(%rbp), %xmm7
        vpshufd $0xb1, %ymm1, %ymm8
        vpshufd $0xb1, %ymm0, %ymm9
        vpblendd $0xaa, %ymm8, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm9, %ymm1
        vpshufd $0xb1, %ymm3, %ymm8
        vpshufd $0xb1, %ymm2, %ymm9
        vpblendd $0xaa, %ymm8, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm9, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm8
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm9
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm8, %ymm0
        vmovdqa %ymm9, %ymm1
        vpshufd $0xb1, %ymm5, %ymm8
        vpshufd $0xb1, %ymm4, %ymm9
        vpblendd $0xaa, %ymm8, %ymm4, %ymm4
        vpblendd $0xaa, %ymm5, %ymm9, %ymm5
        vpshufd $0xb1, %ymm7, %ymm8
        vpshufd $0xb1, %ymm6, %ymm9
        vpblendd $0xaa, %ymm8, %ymm6, %ymm6
        vpblendd $0xaa, %ymm7, %ymm9, %ymm7
        vpunpcklqdq %ymm6, %ymm4, %ymm8
        vpunpckhqdq %ymm6, %ymm4, %ymm6
        vpunpcklqdq %ymm7, %ymm5, %ymm9
        vpunpckhqdq %ymm7, %ymm5, %ymm7
        vmovdqa %ymm8, %ymm4
        vmovdqa %ymm9, %ymm5
        vperm2i128 $0x20, %ymm4, %ymm0, %ymm8
        vperm2i128 $0x31, %ymm4, %ymm0, %ymm4
        vmovdqa %ymm8, %ymm0
        vperm2i128 $0x20, %ymm5, %ymm1, %ymm8
        vperm2i128 $0x31, %ymm5, %ymm1, %ymm5
        vmovdqa %ymm8, %ymm1
        vperm2i128 $0x20, %ymm6, %ymm2, %ymm8
        vperm2i128 $0x31, %ymm6, %ymm2, %ymm6
        vmovdqa %ymm8, %ymm2
        vperm2i128 $0x20, %ymm7, %ymm3, %ymm8
        vperm2i128 $0x31, %ymm7, %ymm3, %ymm7
        vmovdqa %ymm8, %ymm3
        vmovdqu %ymm0, 1024(%rsi)
        vmovdqu %ymm1, 1056(%rsi)
        vmovdqu %ymm2, 1088(%rsi)
        vmovdqu %ymm3, 1120(%rsi)
        vzeroupper
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_planeg)

// ****************************************************************************
// Local routine: the digit bytes (index and sign) from u at %rbp + 720.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_digits)

        .balign 64
Lp521_jscalarmul_digits:
        CFI_START
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        movq    720(%rbp), %r8
        movq    728(%rbp), %r9
        movq    736(%rbp), %r10
        movq    744(%rbp), %r11
        movq    752(%rbp), %r12
        movq    760(%rbp), %r13
        movq    768(%rbp), %rbx
        movq    776(%rbp), %r14
        movq    784(%rbp), %r15
        shrdq   $1, %r9, %r8
        shrdq   $1, %r10, %r9
        shrdq   $1, %r11, %r10
        shrdq   $1, %r12, %r11
        shrdq   $1, %r13, %r12
        shrdq   $1, %rbx, %r13
        shrdq   $1, %r14, %rbx
        shrdq   $1, %r15, %r14
        shrq    $1, %r15
        xorl    %esi, %esi
Lp521_jscalarmul_digits_loop:
        movl    %r8d, %eax
        andl    $63, %eax
        movl    %eax, %ecx
        shrl    $5, %ecx
        subl    $1, %ecx
        movl    %ecx, %edx
        andl    $31, %edx
        xorl    %edx, %eax
        andl    $31, %eax
        movb     %al, 8320(%rbp,%rsi,1)
        movb     %cl, 8416(%rbp,%rsi,1)
        shrdq   $6, %r9, %r8
        shrdq   $6, %r10, %r9
        shrdq   $6, %r11, %r10
        shrdq   $6, %r12, %r11
        shrdq   $6, %r13, %r12
        shrdq   $6, %rbx, %r13
        shrdq   $6, %r14, %rbx
        shrdq   $6, %r15, %r14
        shrq    $6, %r15
        addq    $1, %rsi
        cmpq    $87, %rsi
        jne     Lp521_jscalarmul_digits_loop
        movb     $0, 8407(%rbp)
        movb     $0, 8503(%rbp)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_digits)

// ****************************************************************************
// Local routine: saturated (%rsi, value < 2^521) to tight radix 2^58 (%rdi).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_fromsat)

        .balign 64
Lp521_jscalarmul_fromsat:
        CFI_START
        movq    (%rsi), %r8
        movq    0x8(%rsi), %r9
        movq    0x10(%rsi), %r10
        movq    0x18(%rsi), %r11
        movq    0x20(%rsi), %r12
        movq    0x28(%rsi), %r13
        movq    0x30(%rsi), %rax
        movq    0x38(%rsi), %rbx
        movq    0x40(%rsi), %rdx
        movq    %r8, %rcx
        bzhi    %r14, %rcx, %rcx
        movq    %rcx, (%rdi)
        shrdq   $58, %r9, %r8
        bzhi    %r14, %r8, %r8
        movq    %r8, 0x8(%rdi)
        shrdq   $52, %r10, %r9
        bzhi    %r14, %r9, %r9
        movq    %r9, 0x10(%rdi)
        shrdq   $46, %r11, %r10
        bzhi    %r14, %r10, %r10
        movq    %r10, 0x18(%rdi)
        shrdq   $40, %r12, %r11
        bzhi    %r14, %r11, %r11
        movq    %r11, 0x20(%rdi)
        shrdq   $34, %r13, %r12
        bzhi    %r14, %r12, %r12
        movq    %r12, 0x28(%rdi)
        shrdq   $28, %rax, %r13
        bzhi    %r14, %r13, %r13
        movq    %r13, 0x30(%rdi)
        shrdq   $22, %rbx, %rax
        bzhi    %r14, %rax, %rax
        movq    %rax, 0x38(%rdi)
        shrdq   $16, %rdx, %rbx
        movq    %rbx, 0x40(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_fromsat)

// ****************************************************************************
// Local routine: radix 2^58 (%rsi, limbs < 2^62) to saturated words (%rdi),
// value < 2^521 + 2^60 and congruent mod p_521 (to be reduced).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_tosat)

        .balign 64
Lp521_jscalarmul_tosat:
        CFI_START
        movq    0(%rsi), %r8
        movq    %r8, %rax
        shrq    $58, %rax
        bzhi    %r14, %r8, %r8
        movq    8(%rsi), %r9
        addq    %rax, %r9
        movq    %r9, %rax
        shrq    $58, %rax
        bzhi    %r14, %r9, %r9
        movq    16(%rsi), %r10
        addq    %rax, %r10
        movq    %r10, %rax
        shrq    $58, %rax
        bzhi    %r14, %r10, %r10
        movq    24(%rsi), %r11
        addq    %rax, %r11
        movq    %r11, %rax
        shrq    $58, %rax
        bzhi    %r14, %r11, %r11
        movq    32(%rsi), %r12
        addq    %rax, %r12
        movq    %r12, %rax
        shrq    $58, %rax
        bzhi    %r14, %r12, %r12
        movq    40(%rsi), %r13
        addq    %rax, %r13
        movq    %r13, %rax
        shrq    $58, %rax
        bzhi    %r14, %r13, %r13
        movq    48(%rsi), %rbx
        addq    %rax, %rbx
        movq    %rbx, %rax
        shrq    $58, %rax
        bzhi    %r14, %rbx, %rbx
        movq    56(%rsi), %rcx
        addq    %rax, %rcx
        movq    %rcx, %rax
        shrq    $58, %rax
        bzhi    %r14, %rcx, %rcx
        movq    64(%rsi), %rdx
        addq    %rax, %rdx
        movq    %rdx, %rax
        shrq    $57, %rax
        shlq    $7, %rdx
        shrq    $7, %rdx
        addq    %rax, %r8
        movq    %r9, %rax
        shlq    $58, %rax
        shrq    $6, %r9
        movq    %r10, %rsi
        shlq    $52, %rsi
        addq    %rsi, %r9
        shrq    $12, %r10
        movq    %r11, %rsi
        shlq    $46, %rsi
        addq    %rsi, %r10
        shrq    $18, %r11
        movq    %r12, %rsi
        shlq    $40, %rsi
        addq    %rsi, %r11
        shrq    $24, %r12
        movq    %r13, %rsi
        shlq    $34, %rsi
        addq    %rsi, %r12
        shrq    $30, %r13
        movq    %rbx, %rsi
        shlq    $28, %rsi
        addq    %rsi, %r13
        shrq    $36, %rbx
        movq    %rcx, %rsi
        shlq    $22, %rsi
        addq    %rsi, %rbx
        shrq    $42, %rcx
        movq    %rdx, %rsi
        shlq    $16, %rsi
        addq    %rsi, %rcx
        shrq    $48, %rdx
        addq    %r8, %rax
        adcq    $0, %r9
        adcq    $0, %r10
        adcq    $0, %r11
        adcq    $0, %r12
        adcq    $0, %r13
        adcq    $0, %rbx
        adcq    $0, %rcx
        adcq    $0, %rdx
        movq    %rax, (%rdi)
        movq    %r9, 8(%rdi)
        movq    %r10, 16(%rdi)
        movq    %r11, 24(%rdi)
        movq    %r12, 32(%rdi)
        movq    %r13, 40(%rdi)
        movq    %rbx, 48(%rdi)
        movq    %rcx, 56(%rdi)
        movq    %rdx, 64(%rdi)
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
        leaq    8639(%rbp), %rdi
        andq    $-64, %rdi
        movq    $0x3ffffffffffffff, %rax
        movq    %rax,  5888(%rdi)
        movq    $0x3ffffffffffffff, %rax
        movq    %rax,  5896(%rdi)
        movq    $0x3ffffffffffffff, %rax
        movq    %rax,  5904(%rdi)
        movq    $0,  5912(%rdi)
        movq    $1,  5920(%rdi)
        movq    $0,  5928(%rdi)
        movq    $0,  5936(%rdi)
        movq    $0,  5944(%rdi)
        movq    $0x7fffffffffffffc, %rax
        movq    %rax,  5952(%rdi)
        movq    $0x7fffffffffffffe, %rax
        movq    %rax,  5960(%rdi)
        movq    $0x7fffffffffffffe, %rax
        movq    %rax,  5968(%rdi)
        movq    $0,  5976(%rdi)
        movq    $0x7fffffffffffffe, %rax
        movq    %rax,  5984(%rdi)
        movq    $0x7fffffffffffffe, %rax
        movq    %rax,  5992(%rdi)
        movq    $0x7fffffffffffffe, %rax
        movq    %rax,  6000(%rdi)
        movq    $0,  6008(%rdi)
        movq    $0x7fffffffffffffe, %rax
        movq    %rax,  6016(%rdi)
        movq    $0x7fffffffffffffe, %rax
        movq    %rax,  6024(%rdi)
        movq    $0x7fffffffffffffe, %rax
        movq    %rax,  6032(%rdi)
        movq    $0,  6040(%rdi)
        movq    $0x13fffffffffffff6, %rax
        movq    %rax,  6048(%rdi)
        movq    $0x13fffffffffffffb, %rax
        movq    %rax,  6056(%rdi)
        movq    $0x13fffffffffffffb, %rax
        movq    %rax,  6064(%rdi)
        movq    $0,  6072(%rdi)
        movq    $0x13fffffffffffffb, %rax
        movq    %rax,  6080(%rdi)
        movq    $0x13fffffffffffffb, %rax
        movq    %rax,  6088(%rdi)
        movq    $0x13fffffffffffffb, %rax
        movq    %rax,  6096(%rdi)
        movq    $0,  6104(%rdi)
        movq    $0x13fffffffffffffb, %rax
        movq    %rax,  6112(%rdi)
        movq    $0x13fffffffffffffb, %rax
        movq    %rax,  6120(%rdi)
        movq    $0x13fffffffffffffb, %rax
        movq    %rax,  6128(%rdi)
        movq    $0,  6136(%rdi)
        movq    $0x3fffffffffffffe, %rax
        movq    %rax,  6144(%rdi)
        movq    $0x3ffffffffffffff, %rax
        movq    %rax,  6152(%rdi)
        movq    $0x3ffffffffffffff, %rax
        movq    %rax,  6160(%rdi)
        movq    $0,  6168(%rdi)
        movq    $0x3ffffffffffffff, %rax
        movq    %rax,  6176(%rdi)
        movq    $0x3ffffffffffffff, %rax
        movq    %rax,  6184(%rdi)
        movq    $0x3ffffffffffffff, %rax
        movq    %rax,  6192(%rdi)
        movq    $0,  6200(%rdi)
        movq    $0x3ffffffffffffff, %rax
        movq    %rax,  6208(%rdi)
        movq    $0x3ffffffffffffff, %rax
        movq    %rax,  6216(%rdi)
        movq    $0x3ffffffffffffff, %rax
        movq    %rax,  6224(%rdi)
        movq    $0,  6232(%rdi)
        movq    $0x23ffffffffffffee, %rax
        movq    %rax,  6240(%rdi)
        movq    $0x23fffffffffffff7, %rax
        movq    %rax,  6248(%rdi)
        movq    $0x23fffffffffffff7, %rax
        movq    %rax,  6256(%rdi)
        movq    $0,  6264(%rdi)
        movq    $0x23fffffffffffff7, %rax
        movq    %rax,  6272(%rdi)
        movq    $0x23fffffffffffff7, %rax
        movq    %rax,  6280(%rdi)
        movq    $0x23fffffffffffff7, %rax
        movq    %rax,  6288(%rdi)
        movq    $0,  6296(%rdi)
        movq    $0x23fffffffffffff7, %rax
        movq    %rax,  6304(%rdi)
        movq    $0x23fffffffffffff7, %rax
        movq    %rax,  6312(%rdi)
        movq    $0x23fffffffffffff7, %rax
        movq    %rax,  6320(%rdi)
        movq    $0,  6328(%rdi)
        movq    $0x1bfffffffffffff2, %rax
        movq    %rax,  6336(%rdi)
        movq    $0x1bfffffffffffff9, %rax
        movq    %rax,  6344(%rdi)
        movq    $0x1bfffffffffffff9, %rax
        movq    %rax,  6352(%rdi)
        movq    $0,  6360(%rdi)
        movq    $0x1bfffffffffffff9, %rax
        movq    %rax,  6368(%rdi)
        movq    $0x1bfffffffffffff9, %rax
        movq    %rax,  6376(%rdi)
        movq    $0x1bfffffffffffff9, %rax
        movq    %rax,  6384(%rdi)
        movq    $0,  6392(%rdi)
        movq    $0x1bfffffffffffff9, %rax
        movq    %rax,  6400(%rdi)
        movq    $0x1bfffffffffffff9, %rax
        movq    %rax,  6408(%rdi)
        movq    $0x1bfffffffffffff9, %rax
        movq    %rax,  6416(%rdi)
        movq    $0,  6424(%rdi)
        movq    $0x43ffffffffffffde, %rax
        movq    %rax,  6432(%rdi)
        movq    $0x43ffffffffffffef, %rax
        movq    %rax,  6440(%rdi)
        movq    $0x43ffffffffffffef, %rax
        movq    %rax,  6448(%rdi)
        movq    $0,  6456(%rdi)
        movq    $0x43ffffffffffffef, %rax
        movq    %rax,  6464(%rdi)
        movq    $0x43ffffffffffffef, %rax
        movq    %rax,  6472(%rdi)
        movq    $0x43ffffffffffffef, %rax
        movq    %rax,  6480(%rdi)
        movq    $0,  6488(%rdi)
        movq    $0x43ffffffffffffef, %rax
        movq    %rax,  6496(%rdi)
        movq    $0x43ffffffffffffef, %rax
        movq    %rax,  6504(%rdi)
        movq    $0x43ffffffffffffef, %rax
        movq    %rax,  6512(%rdi)
        movq    $0,  6520(%rdi)
        movq    $0x77ffffffffffffc4, %rax
        movq    %rax,  6528(%rdi)
        movq    $0x77ffffffffffffe2, %rax
        movq    %rax,  6536(%rdi)
        movq    $0x77ffffffffffffe2, %rax
        movq    %rax,  6544(%rdi)
        movq    $0,  6552(%rdi)
        movq    $0x77ffffffffffffe2, %rax
        movq    %rax,  6560(%rdi)
        movq    $0x77ffffffffffffe2, %rax
        movq    %rax,  6568(%rdi)
        movq    $0x77ffffffffffffe2, %rax
        movq    %rax,  6576(%rdi)
        movq    $0,  6584(%rdi)
        movq    $0x77ffffffffffffe2, %rax
        movq    %rax,  6592(%rdi)
        movq    $0x77ffffffffffffe2, %rax
        movq    %rax,  6600(%rdi)
        movq    $0x77ffffffffffffe2, %rax
        movq    %rax,  6608(%rdi)
        movq    $0,  6616(%rdi)
        movq    $0x83ffffffffffffbe, %rax
        movq    %rax,  6624(%rdi)
        movq    $0x83ffffffffffffdf, %rax
        movq    %rax,  6632(%rdi)
        movq    $0x83ffffffffffffdf, %rax
        movq    %rax,  6640(%rdi)
        movq    $0,  6648(%rdi)
        movq    $0x83ffffffffffffdf, %rax
        movq    %rax,  6656(%rdi)
        movq    $0x83ffffffffffffdf, %rax
        movq    %rax,  6664(%rdi)
        movq    $0x83ffffffffffffdf, %rax
        movq    %rax,  6672(%rdi)
        movq    $0,  6680(%rdi)
        movq    $0x83ffffffffffffdf, %rax
        movq    %rax,  6688(%rdi)
        movq    $0x83ffffffffffffdf, %rax
        movq    %rax,  6696(%rdi)
        movq    $0x83ffffffffffffdf, %rax
        movq    %rax,  6704(%rdi)
        movq    $0,  6712(%rdi)
        movq    $1,  6720(%rdi)
        movq    $1,  6728(%rdi)
        movq    $1,  6736(%rdi)
        movq    $0,  6744(%rdi)
        movq    $57,  6752(%rdi)
        movq    $57,  6760(%rdi)
        movq    $56,  6768(%rdi)
        movq    $0,  6776(%rdi)
        movq     0(%rbp), %rax
        movq    %rax,  (%rdi)
        movq     8(%rbp), %rax
        movq    %rax,  32(%rdi)
        movq     16(%rbp), %rax
        movq    %rax,  64(%rdi)
        movq     24(%rbp), %rax
        movq    %rax,  8(%rdi)
        movq     32(%rbp), %rax
        movq    %rax,  40(%rdi)
        movq     40(%rbp), %rax
        movq    %rax,  72(%rdi)
        movq     48(%rbp), %rax
        movq    %rax,  16(%rdi)
        movq     56(%rbp), %rax
        movq    %rax,  48(%rdi)
        movq     64(%rbp), %rax
        movq    %rax,  80(%rdi)
        vmovdqu (%rdi), %ymm0
        vmovdqu 32(%rdi), %ymm1
        vmovdqu 64(%rdi), %ymm2
        vpsrlq  $58, %ymm0, %ymm3
        vpand   5888(%rdi), %ymm0, %ymm0
        vpsrlq  $58, %ymm1, %ymm4
        vpand   5888(%rdi), %ymm1, %ymm1
        vpsrlq  $58, %ymm2, %ymm5
        vpand   5888(%rdi), %ymm2, %ymm2
        vpaddq  %ymm3, %ymm1, %ymm1
        vpaddq  %ymm4, %ymm2, %ymm2
        vpermq  $0xd2, %ymm5, %ymm5
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        vpaddq  %ymm5, %ymm0, %ymm0
        vmovdqu %ymm0, (%rdi)
        vmovdqu %ymm1, 32(%rdi)
        vmovdqu %ymm2, 64(%rdi)
        movq     72(%rbp), %rax
        movq    %rax,  96(%rdi)
        movq     80(%rbp), %rax
        movq    %rax,  128(%rdi)
        movq     88(%rbp), %rax
        movq    %rax,  160(%rdi)
        movq     96(%rbp), %rax
        movq    %rax,  104(%rdi)
        movq     104(%rbp), %rax
        movq    %rax,  136(%rdi)
        movq     112(%rbp), %rax
        movq    %rax,  168(%rdi)
        movq     120(%rbp), %rax
        movq    %rax,  112(%rdi)
        movq     128(%rbp), %rax
        movq    %rax,  144(%rdi)
        movq     136(%rbp), %rax
        movq    %rax,  176(%rdi)
        vmovdqu 96(%rdi), %ymm0
        vmovdqu 128(%rdi), %ymm1
        vmovdqu 160(%rdi), %ymm2
        vpsrlq  $58, %ymm0, %ymm3
        vpand   5888(%rdi), %ymm0, %ymm0
        vpsrlq  $58, %ymm1, %ymm4
        vpand   5888(%rdi), %ymm1, %ymm1
        vpsrlq  $58, %ymm2, %ymm5
        vpand   5888(%rdi), %ymm2, %ymm2
        vpaddq  %ymm3, %ymm1, %ymm1
        vpaddq  %ymm4, %ymm2, %ymm2
        vpermq  $0xd2, %ymm5, %ymm5
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        vpaddq  %ymm5, %ymm0, %ymm0
        vmovdqu %ymm0, 96(%rdi)
        vmovdqu %ymm1, 128(%rdi)
        vmovdqu %ymm2, 160(%rdi)
        movq     144(%rbp), %rax
        movq    %rax,  192(%rdi)
        movq     152(%rbp), %rax
        movq    %rax,  224(%rdi)
        movq     160(%rbp), %rax
        movq    %rax,  256(%rdi)
        movq     168(%rbp), %rax
        movq    %rax,  200(%rdi)
        movq     176(%rbp), %rax
        movq    %rax,  232(%rdi)
        movq     184(%rbp), %rax
        movq    %rax,  264(%rdi)
        movq     192(%rbp), %rax
        movq    %rax,  208(%rdi)
        movq     200(%rbp), %rax
        movq    %rax,  240(%rdi)
        movq     208(%rbp), %rax
        movq    %rax,  272(%rdi)
        vmovdqu 192(%rdi), %ymm0
        vmovdqu 224(%rdi), %ymm1
        vmovdqu 256(%rdi), %ymm2
        vpsrlq  $58, %ymm0, %ymm3
        vpand   5888(%rdi), %ymm0, %ymm0
        vpsrlq  $58, %ymm1, %ymm4
        vpand   5888(%rdi), %ymm1, %ymm1
        vpsrlq  $58, %ymm2, %ymm5
        vpand   5888(%rdi), %ymm2, %ymm2
        vpaddq  %ymm3, %ymm1, %ymm1
        vpaddq  %ymm4, %ymm2, %ymm2
        vpermq  $0xd2, %ymm5, %ymm5
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        vpaddq  %ymm5, %ymm0, %ymm0
        vmovdqu %ymm0, 192(%rdi)
        vmovdqu %ymm1, 224(%rdi)
        vmovdqu %ymm2, 256(%rdi)
        movq     216(%rbp), %rax
        movq    %rax,  288(%rdi)
        movq     224(%rbp), %rax
        movq    %rax,  320(%rdi)
        movq     232(%rbp), %rax
        movq    %rax,  352(%rdi)
        movq     240(%rbp), %rax
        movq    %rax,  296(%rdi)
        movq     248(%rbp), %rax
        movq    %rax,  328(%rdi)
        movq     256(%rbp), %rax
        movq    %rax,  360(%rdi)
        movq     264(%rbp), %rax
        movq    %rax,  304(%rdi)
        movq     272(%rbp), %rax
        movq    %rax,  336(%rdi)
        movq     280(%rbp), %rax
        movq    %rax,  368(%rdi)
        vmovdqu 288(%rdi), %ymm0
        vmovdqu 320(%rdi), %ymm1
        vmovdqu 352(%rdi), %ymm2
        vpsrlq  $58, %ymm0, %ymm3
        vpand   5888(%rdi), %ymm0, %ymm0
        vpsrlq  $58, %ymm1, %ymm4
        vpand   5888(%rdi), %ymm1, %ymm1
        vpsrlq  $58, %ymm2, %ymm5
        vpand   5888(%rdi), %ymm2, %ymm2
        vpaddq  %ymm3, %ymm1, %ymm1
        vpaddq  %ymm4, %ymm2, %ymm2
        vpermq  $0xd2, %ymm5, %ymm5
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        vpaddq  %ymm5, %ymm0, %ymm0
        vmovdqu %ymm0, 288(%rdi)
        vmovdqu %ymm1, 320(%rdi)
        vmovdqu %ymm2, 352(%rdi)
        movq     288(%rbp), %rax
        movq    %rax,  384(%rdi)
        movq     296(%rbp), %rax
        movq    %rax,  416(%rdi)
        movq     304(%rbp), %rax
        movq    %rax,  448(%rdi)
        movq     312(%rbp), %rax
        movq    %rax,  392(%rdi)
        movq     320(%rbp), %rax
        movq    %rax,  424(%rdi)
        movq     328(%rbp), %rax
        movq    %rax,  456(%rdi)
        movq     336(%rbp), %rax
        movq    %rax,  400(%rdi)
        movq     344(%rbp), %rax
        movq    %rax,  432(%rdi)
        movq     352(%rbp), %rax
        movq    %rax,  464(%rdi)
        vmovdqu 384(%rdi), %ymm0
        vmovdqu 416(%rdi), %ymm1
        vmovdqu 448(%rdi), %ymm2
        vpsrlq  $58, %ymm0, %ymm3
        vpand   5888(%rdi), %ymm0, %ymm0
        vpsrlq  $58, %ymm1, %ymm4
        vpand   5888(%rdi), %ymm1, %ymm1
        vpsrlq  $58, %ymm2, %ymm5
        vpand   5888(%rdi), %ymm2, %ymm2
        vpaddq  %ymm3, %ymm1, %ymm1
        vpaddq  %ymm4, %ymm2, %ymm2
        vpermq  $0xd2, %ymm5, %ymm5
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        vpaddq  %ymm5, %ymm0, %ymm0
        vmovdqu %ymm0, 384(%rdi)
        vmovdqu %ymm1, 416(%rdi)
        vmovdqu %ymm2, 448(%rdi)
        movq     360(%rbp), %rax
        movq    %rax,  480(%rdi)
        movq     368(%rbp), %rax
        movq    %rax,  512(%rdi)
        movq     376(%rbp), %rax
        movq    %rax,  544(%rdi)
        movq     384(%rbp), %rax
        movq    %rax,  488(%rdi)
        movq     392(%rbp), %rax
        movq    %rax,  520(%rdi)
        movq     400(%rbp), %rax
        movq    %rax,  552(%rdi)
        movq     408(%rbp), %rax
        movq    %rax,  496(%rdi)
        movq     416(%rbp), %rax
        movq    %rax,  528(%rdi)
        movq     424(%rbp), %rax
        movq    %rax,  560(%rdi)
        vmovdqu 480(%rdi), %ymm0
        vmovdqu 512(%rdi), %ymm1
        vmovdqu 544(%rdi), %ymm2
        vpsrlq  $58, %ymm0, %ymm3
        vpand   5888(%rdi), %ymm0, %ymm0
        vpsrlq  $58, %ymm1, %ymm4
        vpand   5888(%rdi), %ymm1, %ymm1
        vpsrlq  $58, %ymm2, %ymm5
        vpand   5888(%rdi), %ymm2, %ymm2
        vpaddq  %ymm3, %ymm1, %ymm1
        vpaddq  %ymm4, %ymm2, %ymm2
        vpermq  $0xd2, %ymm5, %ymm5
        vpsllvq 5920(%rdi), %ymm5, %ymm5
        vpaddq  %ymm5, %ymm0, %ymm0
        vmovdqu %ymm0, 480(%rdi)
        vmovdqu %ymm1, 512(%rdi)
        vmovdqu %ymm2, 544(%rdi)
        movq    $58, %r14
        leaq    2032(%rbp), %r15
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_hstart)

// ****************************************************************************
// Local routine: Y, Z and X3 in H-form back to V5J slots (plain copies).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_hstout)

        .balign 64
Lp521_jscalarmul_hstout:
        CFI_START
        leaq    8639(%rbp), %rdi
        andq    $-64, %rdi
        movq     384(%rdi), %rax
        movq    %rax,  288(%rbp)
        movq     416(%rdi), %rax
        movq    %rax,  296(%rbp)
        movq     448(%rdi), %rax
        movq    %rax,  304(%rbp)
        movq     392(%rdi), %rax
        movq    %rax,  312(%rbp)
        movq     424(%rdi), %rax
        movq    %rax,  320(%rbp)
        movq     456(%rdi), %rax
        movq    %rax,  328(%rbp)
        movq     400(%rdi), %rax
        movq    %rax,  336(%rbp)
        movq     432(%rdi), %rax
        movq    %rax,  344(%rbp)
        movq     464(%rdi), %rax
        movq    %rax,  352(%rbp)
        movq     480(%rdi), %rax
        movq    %rax,  360(%rbp)
        movq     512(%rdi), %rax
        movq    %rax,  368(%rbp)
        movq     544(%rdi), %rax
        movq    %rax,  376(%rbp)
        movq     488(%rdi), %rax
        movq    %rax,  384(%rbp)
        movq     520(%rdi), %rax
        movq    %rax,  392(%rbp)
        movq     552(%rdi), %rax
        movq    %rax,  400(%rbp)
        movq     496(%rdi), %rax
        movq    %rax,  408(%rbp)
        movq     528(%rdi), %rax
        movq    %rax,  416(%rbp)
        movq     560(%rdi), %rax
        movq    %rax,  424(%rbp)
        movq     768(%rdi), %rax
        movq    %rax,  1512(%rbp)
        movq     800(%rdi), %rax
        movq    %rax,  1520(%rbp)
        movq     832(%rdi), %rax
        movq    %rax,  1528(%rbp)
        movq     776(%rdi), %rax
        movq    %rax,  1536(%rbp)
        movq     808(%rdi), %rax
        movq    %rax,  1544(%rbp)
        movq     840(%rdi), %rax
        movq    %rax,  1552(%rbp)
        movq     784(%rdi), %rax
        movq    %rax,  1560(%rbp)
        movq     816(%rdi), %rax
        movq    %rax,  1568(%rbp)
        movq     848(%rdi), %rax
        movq    %rax,  1576(%rbp)
        vzeroupper
        movq    $58, %r14
        leaq    2032(%rbp), %r15
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_hstout)

// ****************************************************************************
// Local copy of bignum_mod_n521_9_alt
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_mod_n521_9)

        .balign 64
Lp521_jscalarmul_mod_n521_9:
        CFI_START
        movq    64(%rsi), %rcx
        movq    $~0x1FF, %rax
        orq     %rcx, %rax
        movq    %rax, 64(%rdi)
        shrq    $9, %rcx
        addq    $1, %rcx
        movq    $0x449048e16ec79bf7, %rax
        mulq    %rcx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    $0xc44a36477663b851, %rax
        mulq    %rcx
        xorq    %r10, %r10
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    $0x8033feb708f65a2f, %rax
        mulq    %rcx
        xorq    %r11, %r11
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    $0xae79787c40d06994, %rax
        mulq    %rcx
        imulq   $5, %rcx
        addq    %rax, %r11
        adcq    %rdx, %rcx
        sbbq    %rdx, %rdx
        negq    %rdx
        xorl    %eax, %eax
        addq    (%rsi), %r8
        movq    %r8, (%rdi)
        adcq    8(%rsi), %r9
        movq    %r9, 8(%rdi)
        adcq    16(%rsi), %r10
        movq    %r10, 16(%rdi)
        adcq    24(%rsi), %r11
        movq    %r11, 24(%rdi)
        adcq    32(%rsi), %rcx
        movq    %rcx, 32(%rdi)
        adcq    40(%rsi), %rdx
        movq    %rdx, 40(%rdi)
        movq    48(%rsi), %rdx
        adcq    %rax, %rdx
        movq    %rdx, 48(%rdi)
        movq    56(%rsi), %rdx
        adcq    %rax, %rdx
        movq    %rdx, 56(%rdi)
        movq    64(%rdi), %rcx
        adcq    %rax, %rcx
        cmc
        sbbq    %rdx, %rdx
        movq    $0x449048e16ec79bf7, %r8
        andq    %rdx, %r8
        movq    $0xc44a36477663b851, %r9
        andq    %rdx, %r9
        movq    $0x8033feb708f65a2f, %r10
        andq    %rdx, %r10
        movq    $0xae79787c40d06994, %r11
        andq    %rdx, %r11
        andq    $5, %rdx
        subq    %r8, (%rdi)
        sbbq    %r9, 8(%rdi)
        sbbq    %r10, 16(%rdi)
        sbbq    %r11, 24(%rdi)
        sbbq    %rdx, 32(%rdi)
        sbbq    %rax, 40(%rdi)
        sbbq    %rax, 48(%rdi)
        sbbq    %rax, 56(%rdi)
        sbbl    %eax, %ecx
        andl    $0x1FF, %ecx
        movq    %rcx, 64(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_mod_n521_9)

// ****************************************************************************
// Local copy of bignum_mod_p521_9
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_mod_p521_9)

        .balign 64
Lp521_jscalarmul_mod_p521_9:
        CFI_START
        CFI_PUSH(%rbx)
        movq    64(%rsi), %rax
        movl    $0x1FF, %edx
        andq    %rax, %rdx
        shrq    $9, %rax
        stc
        adcq    (%rsi), %rax
        movq    8(%rsi), %rcx
        adcq    $0, %rcx
        movq    16(%rsi), %r8
        adcq    $0, %r8
        movq    24(%rsi), %r9
        adcq    $0, %r9
        movq    32(%rsi), %r10
        adcq    $0, %r10
        movq    40(%rsi), %r11
        adcq    $0, %r11
        movq    48(%rsi), %rbx
        adcq    $0, %rbx
        movq    56(%rsi), %rsi
        adcq    $0, %rsi
        adcq    $0, %rdx
        cmpq    $512, %rdx
        sbbq    $0, %rax
        movq    %rax, (%rdi)
        sbbq    $0, %rcx
        movq    %rcx, 8(%rdi)
        sbbq    $0, %r8
        movq    %r8, 16(%rdi)
        sbbq    $0, %r9
        movq    %r9, 24(%rdi)
        sbbq    $0, %r10
        movq    %r10, 32(%rdi)
        sbbq    $0, %r11
        movq    %r11, 40(%rdi)
        sbbq    $0, %rbx
        movq    %rbx, 48(%rdi)
        sbbq    $0, %rsi
        movq    %rsi, 56(%rdi)
        sbbq    $0, %rdx
        andq    $0x1FF, %rdx
        movq    %rdx, 64(%rdi)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_mod_p521_9)

// ****************************************************************************
// Local copy of bignum_optneg_p521
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_optneg)

        .balign 64
Lp521_jscalarmul_optneg:
        CFI_START
        movq    (%rdx), %rcx
        movq    %rcx, %rax
        movq    8(%rdx), %r8
        orq     %r8, %rax
        movq    16(%rdx), %r9
        orq     %r9, %rax
        movq    24(%rdx), %r10
        orq     %r10, %rax
        movq    32(%rdx), %r11
        orq     %r11, %rax
        orq     40(%rdx), %rax
        orq     48(%rdx), %rax
        orq     56(%rdx), %rax
        orq     64(%rdx), %rax
        negq    %rax
        sbbq    %rax, %rax
        testq   %rsi, %rsi
        cmovzq  %rsi, %rax
        xorq    %rax, %rcx
        movq    %rcx, (%rdi)
        xorq    %rax, %r8
        movq    %r8, 8(%rdi)
        xorq    %rax, %r9
        movq    %r9, 16(%rdi)
        xorq    %rax, %r10
        movq    %r10, 24(%rdi)
        xorq    %rax, %r11
        movq    %r11, 32(%rdi)
        movq    40(%rdx), %rcx
        xorq    %rax, %rcx
        movq    %rcx, 40(%rdi)
        movq    48(%rdx), %r8
        xorq    %rax, %r8
        movq    %r8, 48(%rdi)
        movq    56(%rdx), %r9
        xorq    %rax, %r9
        movq    %r9, 56(%rdi)
        movq    64(%rdx), %r10
        andq    $0x1FF, %rax
        xorq    %rax, %r10
        movq    %r10, 64(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_optneg)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
