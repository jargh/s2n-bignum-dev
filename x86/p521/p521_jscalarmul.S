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
//  - The linear combinations of the formulas are folded into the column
//    sums of the products (9 x 9 limb products with 128-bit columns by
//    MULX, a 3-way Toeplitz split for multiplications, 54 products, and
//    45 products for squarings), with exact bounds for every limb, and
//    the carry out of the top limb is added to the two lowest limbs
//    without a further carry. The doubling is a routine with inline field
//    kernels; the other routines call the multiplication and squaring
//    routines.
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
// AVX2 for the table lookups.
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
// frame 8576 bytes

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
        CFI_DEC_RSP(8576)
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

        CFI_INC_RSP(8576)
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
// Local routine: one window: five doublings, the entry, the merged
// doubling and addition.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_window)

        .balign 64
Lp521_jscalarmul_window:
        CFI_START
        CFI_CALL(Lp521_jscalarmul_dbl)
        CFI_CALL(Lp521_jscalarmul_dbl)
        CFI_CALL(Lp521_jscalarmul_dbl)
        CFI_CALL(Lp521_jscalarmul_dbl)
        CFI_CALL(Lp521_jscalarmul_dbl)
        CFI_CALL(Lp521_jscalarmul_pick)
        CFI_CALL(Lp521_jscalarmul_add)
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
// Local routine: the doubling of the chain state (nu, m, Un, k, Y, Z)
// (at rbp + 0, 6 x 72 bytes): the state of Q to the state of -2Q,
// 3M + 4S with the linear terms folded into the products, inline
// kernels; temporaries in the pool at rbp + 576.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_dbl)

        .balign 64
Lp521_jscalarmul_dbl:
        CFI_START
        mov     r8, [rbp+0x180]
        mov     r9, [rbp+0x188]
        mov     r10, [rbp+0x190]
        mov     r11, [rbp+0x198]
        mov     r12, [rbp+0x1a0]
        mov     r13, [rbp+0x1a8]
        lea     rax, [r10+r13]
        add     rax, [rbp+0x178]
        mov     [rbp+0x680], rax
        add     rax, r13
        mov     [rbp+0x668], rax
        add     rax, r10
        mov     [rbp+0x650], rax
        add     rax, [rbp+0x178]
        mov     [rbp+0x638], rax
        lea     rbx, [r9+r12]
        add     rbx, [rbp+0x170]
        mov     [rbp+0x678], rbx
        add     rbx, r12
        mov     [rbp+0x660], rbx
        add     rbx, r9
        mov     [rbp+0x648], rbx
        add     rbx, [rbp+0x170]
        mov     [rbp+0x630], rbx
        lea     rdx, [r8+r11]
        add     rdx, [rbp+0x168]
        mov     [rbp+0x670], rdx
        add     rdx, r11
        mov     [rbp+0x658], rdx
        add     rdx, r8
        mov     [rbp+0x640], rdx
        mov     rdx, [rbp+0x138]
        sub     rdx, [rbp+0x150]
        add     rdx, [r15+0x10]
        add     rdx, rdx
        mulx    r9, r8, [rbp+0x198]
        mulx    r11, r10, [rbp+0x1a0]
        mulx    r13, r12, [rbp+0x1a8]
        mov     rdx, [rbp+0x140]
        sub     rdx, [rbp+0x158]
        add     rdx, [r15+0x10]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x190]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x198]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x1a0]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x148]
        sub     rdx, [rbp+0x160]
        add     rdx, [r15+0x18]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x188]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x190]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x198]
        add     r12, rax
        adc     r13, rbx
        mov     [rbp+0x688], r8
        mov     [rbp+0x690], r9
        mov     [rbp+0x698], r10
        mov     [rbp+0x6a0], r11
        mov     [rbp+0x6a8], r12
        mov     [rbp+0x6b0], r13
        mov     rdx, [rbp+0x120]
        sub     rdx, [rbp+0x150]
        add     rdx, [r15+0x20]
        mulx    r9, r8, [rbp+0x168]
        mulx    r11, r10, [rbp+0x170]
        mulx    r13, r12, [rbp+0x178]
        mov     rdx, [rbp+0x128]
        sub     rdx, [rbp+0x158]
        add     rdx, [r15+0x28]
        mulx    rbx, rax, [rbp+0x168]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x170]
        add     r12, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x1a8]
        add     r8, rax
        adc     r9, rbx
        mov     rdx, [rbp+0x130]
        sub     rdx, [rbp+0x160]
        add     rdx, [r15+0x30]
        mulx    rbx, rax, [rbp+0x168]
        add     r12, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x1a0]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x1a8]
        add     r10, rax
        adc     r11, rbx
        mov     [rbp+0x6b8], r8
        mov     [rbp+0x6c0], r9
        mov     [rbp+0x6c8], r10
        mov     [rbp+0x6d0], r11
        mov     [rbp+0x6d8], r12
        mov     [rbp+0x6e0], r13
        mov     rdx, [rbp+0x150]
        add     rdx, [r15+0x38]
        mulx    r9, r8, [rbp+0x640]
        mulx    r11, r10, [rbp+0x648]
        mulx    r13, r12, [rbp+0x650]
        mov     rdx, [rbp+0x158]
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
        mov     rdx, [rbp+0x160]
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
        add     rax, rax
        mov     [rbp+0x240], rax
        add     r10, r8
        adc     r11, r9
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        shr     r11, 58
        add     rax, rax
        mov     [rbp+0x248], rax
        add     r12, r10
        adc     r13, r11
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        shr     r13, 58
        add     rax, rax
        mov     [rbp+0x250], rax
        mov     rsi, r12
        mov     rdi, r13
        mov     rdx, [rbp+0x120]
        sub     rdx, [rbp+0x138]
        add     rdx, [r15+0x40]
        mulx    r9, r8, [rbp+0x180]
        mulx    r11, r10, [rbp+0x188]
        mulx    r13, r12, [rbp+0x190]
        mov     rdx, [rbp+0x128]
        sub     rdx, [rbp+0x140]
        add     rdx, [r15+0x10]
        mulx    rbx, rax, [rbp+0x178]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x180]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x188]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x130]
        sub     rdx, [rbp+0x148]
        add     rdx, [r15+0x10]
        mulx    rbx, rax, [rbp+0x170]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x178]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x180]
        add     r12, rax
        adc     r13, rbx
        mov     [rbp+0x6e8], r8
        mov     [rbp+0x6f0], r9
        mov     [rbp+0x6f8], r10
        mov     [rbp+0x700], r11
        mov     [rbp+0x708], r12
        mov     [rbp+0x710], r13
        mov     rdx, [rbp+0x138]
        add     rdx, [r15+0x48]
        mulx    r9, r8, [rbp+0x658]
        mulx    r11, r10, [rbp+0x660]
        mulx    r13, r12, [rbp+0x668]
        mov     rdx, [rbp+0x140]
        add     rdx, [r15+0x50]
        mulx    rbx, rax, [rbp+0x650]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x658]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x660]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x148]
        add     rdx, [r15+0x58]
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
        add     r8, rsi
        adc     r9, rdi
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        shr     r9, 58
        add     rax, rax
        mov     [rbp+0x258], rax
        add     r10, r8
        adc     r11, r9
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        shr     r11, 58
        add     rax, rax
        mov     [rbp+0x260], rax
        add     r12, r10
        adc     r13, r11
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        shr     r13, 58
        add     rax, rax
        mov     [rbp+0x268], rax
        mov     rsi, r12
        mov     rdi, r13
        mov     rdx, [rbp+0x120]
        add     rdx, [r15+0x60]
        mulx    r9, r8, [rbp+0x670]
        mulx    r11, r10, [rbp+0x678]
        mulx    r13, r12, [rbp+0x680]
        mov     rdx, [rbp+0x128]
        add     rdx, [r15-0x80]
        mulx    rbx, rax, [rbp+0x668]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x670]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x678]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x130]
        add     rdx, [r15+0x68]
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
        add     r8, rsi
        adc     r9, rdi
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        shr     r9, 58
        add     rax, rax
        mov     [rbp+0x270], rax
        add     r10, r8
        adc     r11, r9
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        shr     r11, 58
        add     rax, rax
        mov     [rbp+0x278], rax
        add     r12, r10
        adc     r13, r11
        mov     rax, r12
        shl     rax, 7
        shr     rax, 7
        shrd    r12, r13, 57
        shr     r13, 57
        add     rax, rax
        mov     [rbp+0x280], rax
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        add     rax, rax
        add     r12, r12
        add     [rbp+0x240], rax
        add     [rbp+0x248], r12
        mov     rdx, [rbp+0x90]
        mulx    r9, r8, [rbp+0x90]
        add     rdx, rdx
        mulx    r11, r10, [rbp+0x98]
        mulx    r13, r12, [rbp+0xa0]
        mov     rdx, [rbp+0xb8]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0xb8]
        add     r10, rax
        adc     r11, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0xb0]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0xc0]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0xc8]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0xa0]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0xa8]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0xb0]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0xd0]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x98]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0xa0]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0xa8]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0xc0]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0xa8]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0xb0]
        add     r10, rax
        adc     r11, rbx
        mov     rdx, [rbp+0x98]
        mulx    rbx, rax, [rbp+0x98]
        add     r12, rax
        adc     r13, rbx
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        mov     [rbp+0x288], rax
        add     r10, r8
        adc     r11, 0
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        mov     [rbp+0x290], rax
        add     r12, r10
        adc     r13, 0
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        mov     [rbp+0x298], rax
        mov     rsi, r12
        mov     rdx, [rbp+0x90]
        add     rdx, rdx
        mulx    r9, r8, [rbp+0xa8]
        mulx    r11, r10, [rbp+0xb0]
        mulx    r13, r12, [rbp+0xb8]
        mov     rdx, [rbp+0x98]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0xa0]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0xa8]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0xb0]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0xc8]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0xc8]
        add     r12, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0xb8]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0xc0]
        add     r10, rax
        adc     r11, rbx
        mov     rdx, [rbp+0xd0]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0xb0]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0xb8]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0xc0]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0xa0]
        mulx    rbx, rax, [rbp+0xa0]
        add     r10, rax
        adc     r11, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0xa8]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0xc0]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0xc0]
        add     r8, rax
        adc     r9, rbx
        add     r8, rsi
        adc     r9, 0
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        mov     [rbp+0x2a0], rax
        add     r10, r8
        adc     r11, 0
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        mov     [rbp+0x2a8], rax
        add     r12, r10
        adc     r13, 0
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        mov     [rbp+0x2b0], rax
        mov     rsi, r12
        mov     rdx, [rbp+0x90]
        add     rdx, rdx
        mulx    r9, r8, [rbp+0xc0]
        mulx    r11, r10, [rbp+0xc8]
        mulx    r13, r12, [rbp+0xd0]
        mov     rdx, [rbp+0x98]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0xb8]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0xc0]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0xc8]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0xa0]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0xb0]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0xb8]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0xc0]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0xa8]
        mulx    rbx, rax, [rbp+0xa8]
        add     r8, rax
        adc     r9, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0xb0]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0xb8]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0xd0]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0xd0]
        add     r10, rax
        adc     r11, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0xc8]
        add     r8, rax
        adc     r9, rbx
        mov     rdx, [rbp+0xb0]
        mulx    rbx, rax, [rbp+0xb0]
        add     r12, rax
        adc     r13, rbx
        add     r8, rsi
        adc     r9, 0
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        mov     [rbp+0x2b8], rax
        add     r10, r8
        adc     r11, 0
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        mov     [rbp+0x2c0], rax
        add     r12, r10
        adc     r13, 0
        mov     rax, r12
        shl     rax, 7
        shr     rax, 7
        shrd    r12, r13, 57
        mov     [rbp+0x2c8], rax
        bzhi    rax, r12, r14
        shr     r12, 58
        add     [rbp+0x288], rax
        add     [rbp+0x290], r12
        mov     rax, [rbp]
        mov     rbx, [rbp+0xd8]
        lea     rax, [rax+2*rbx]
        add     rax, [r15+0x10]
        sub     rax, [rbp+0x90]
        mov     [rbp+0x2d0], rax
        mov     rax, [rbp+0x8]
        mov     rbx, [rbp+0xe0]
        lea     rax, [rax+2*rbx]
        add     rax, [r15+0x10]
        sub     rax, [rbp+0x98]
        mov     [rbp+0x2d8], rax
        mov     rax, [rbp+0x10]
        mov     rbx, [rbp+0xe8]
        lea     rax, [rax+2*rbx]
        add     rax, [r15+0x10]
        sub     rax, [rbp+0xa0]
        mov     [rbp+0x2e0], rax
        mov     rax, [rbp+0x18]
        mov     rbx, [rbp+0xf0]
        lea     rax, [rax+2*rbx]
        add     rax, [r15+0x10]
        sub     rax, [rbp+0xa8]
        mov     [rbp+0x2e8], rax
        mov     rax, [rbp+0x20]
        mov     rbx, [rbp+0xf8]
        lea     rax, [rax+2*rbx]
        add     rax, [r15+0x10]
        sub     rax, [rbp+0xb0]
        mov     [rbp+0x2f0], rax
        mov     rax, [rbp+0x28]
        mov     rbx, [rbp+0x100]
        lea     rax, [rax+2*rbx]
        add     rax, [r15+0x10]
        sub     rax, [rbp+0xb8]
        mov     [rbp+0x2f8], rax
        mov     rax, [rbp+0x30]
        mov     rbx, [rbp+0x108]
        lea     rax, [rax+2*rbx]
        add     rax, [r15+0x10]
        sub     rax, [rbp+0xc0]
        mov     [rbp+0x300], rax
        mov     rax, [rbp+0x38]
        mov     rbx, [rbp+0x110]
        lea     rax, [rax+2*rbx]
        add     rax, [r15+0x10]
        sub     rax, [rbp+0xc8]
        mov     [rbp+0x308], rax
        mov     rax, [rbp+0x40]
        mov     rbx, [rbp+0x118]
        lea     rax, [rax+2*rbx]
        add     rax, [r15+0x38]
        sub     rax, [rbp+0xd0]
        mov     [rbp+0x310], rax
        mov     rax, [rbp+0xd8]
        shl     rax, 1
        add     rax, [rbp+0x90]
        add     rax, [r15+0x70]
        sub     rax, [rbp]
        mov     [rbp+0x318], rax
        mov     rax, [rbp+0xe0]
        shl     rax, 1
        add     rax, [rbp+0x98]
        add     rax, [r15+0x78]
        sub     rax, [rbp+0x8]
        mov     [rbp+0x320], rax
        mov     rax, [rbp+0xe8]
        shl     rax, 1
        add     rax, [rbp+0xa0]
        add     rax, [r15+0x80]
        sub     rax, [rbp+0x10]
        mov     [rbp+0x328], rax
        mov     rax, [rbp+0xf0]
        shl     rax, 1
        add     rax, [rbp+0xa8]
        add     rax, [r15+0x88]
        sub     rax, [rbp+0x18]
        mov     [rbp+0x330], rax
        mov     rax, [rbp+0xf8]
        shl     rax, 1
        add     rax, [rbp+0xb0]
        add     rax, [r15+0x90]
        sub     rax, [rbp+0x20]
        mov     [rbp+0x338], rax
        mov     rax, [rbp+0x100]
        shl     rax, 1
        add     rax, [rbp+0xb8]
        add     rax, [r15+0x98]
        sub     rax, [rbp+0x28]
        mov     [rbp+0x340], rax
        mov     rax, [rbp+0x108]
        shl     rax, 1
        add     rax, [rbp+0xc0]
        add     rax, [r15+0xa0]
        sub     rax, [rbp+0x30]
        mov     [rbp+0x348], rax
        mov     rax, [rbp+0x110]
        shl     rax, 1
        add     rax, [rbp+0xc8]
        add     rax, [r15+0x10]
        sub     rax, [rbp+0x38]
        mov     [rbp+0x350], rax
        mov     rax, [rbp+0x118]
        shl     rax, 1
        add     rax, [rbp+0xd0]
        add     rax, [r15+0x38]
        sub     rax, [rbp+0x40]
        mov     [rbp+0x358], rax
        mov     r8, [rbp+0x2e8]
        mov     r9, [rbp+0x2f0]
        mov     r10, [rbp+0x2f8]
        mov     r11, [rbp+0x300]
        mov     r12, [rbp+0x308]
        mov     r13, [rbp+0x310]
        lea     rax, [r10+r13]
        add     rax, [rbp+0x2e0]
        mov     [rbp+0x680], rax
        add     rax, r13
        mov     [rbp+0x668], rax
        add     rax, r10
        mov     [rbp+0x650], rax
        add     rax, [rbp+0x2e0]
        mov     [rbp+0x638], rax
        lea     rbx, [r9+r12]
        add     rbx, [rbp+0x2d8]
        mov     [rbp+0x678], rbx
        add     rbx, r12
        mov     [rbp+0x660], rbx
        add     rbx, r9
        mov     [rbp+0x648], rbx
        add     rbx, [rbp+0x2d8]
        mov     [rbp+0x630], rbx
        lea     rdx, [r8+r11]
        add     rdx, [rbp+0x2d0]
        mov     [rbp+0x670], rdx
        add     rdx, r11
        mov     [rbp+0x658], rdx
        add     rdx, r8
        mov     [rbp+0x640], rdx
        mov     rdx, [rbp+0x330]
        sub     rdx, [rbp+0x348]
        add     rdx, rdx
        mulx    r9, r8, [rbp+0x300]
        mulx    r11, r10, [rbp+0x308]
        mulx    r13, r12, [rbp+0x310]
        mov     rdx, [rbp+0x338]
        sub     rdx, [rbp+0x350]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x2f8]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x300]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x308]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x340]
        sub     rdx, [rbp+0x358]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x2f0]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x2f8]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x300]
        add     r12, rax
        adc     r13, rbx
        mov     [rbp+0x688], r8
        mov     [rbp+0x690], r9
        mov     [rbp+0x698], r10
        mov     [rbp+0x6a0], r11
        mov     [rbp+0x6a8], r12
        mov     [rbp+0x6b0], r13
        mov     rdx, [rbp+0x318]
        sub     rdx, [rbp+0x348]
        mulx    r9, r8, [rbp+0x2d0]
        mulx    r11, r10, [rbp+0x2d8]
        mulx    r13, r12, [rbp+0x2e0]
        mov     rdx, [rbp+0x320]
        sub     rdx, [rbp+0x350]
        mulx    rbx, rax, [rbp+0x2d0]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x2d8]
        add     r12, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x310]
        add     r8, rax
        adc     r9, rbx
        mov     rdx, [rbp+0x328]
        sub     rdx, [rbp+0x358]
        mulx    rbx, rax, [rbp+0x2d0]
        add     r12, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x308]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x310]
        add     r10, rax
        adc     r11, rbx
        mov     [rbp+0x6b8], r8
        mov     [rbp+0x6c0], r9
        mov     [rbp+0x6c8], r10
        mov     [rbp+0x6d0], r11
        mov     [rbp+0x6d8], r12
        mov     [rbp+0x6e0], r13
        mov     rdx, [rbp+0x348]
        mulx    r9, r8, [rbp+0x640]
        mulx    r11, r10, [rbp+0x648]
        mulx    r13, r12, [rbp+0x650]
        mov     rdx, [rbp+0x350]
        mulx    rbx, rax, [rbp+0x638]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x640]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x648]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x358]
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
        mov     rax, [rbp+0x48]
        add     rax, [rbp+0x288]
        add     r8, rax
        adc     r9, 0
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        shr     r9, 58
        add     rax, rax
        mov     [rbp+0x120], rax
        add     rax, [rbp]
        mov     [rbp+0x360], rax
        mov     rax, [rbp+0x50]
        add     rax, [rbp+0x290]
        add     r10, rax
        adc     r11, 0
        add     r10, r8
        adc     r11, r9
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        shr     r11, 58
        add     rax, rax
        mov     [rbp+0x128], rax
        add     rax, [rbp+0x8]
        mov     [rbp+0x368], rax
        mov     rax, [rbp+0x58]
        add     rax, [rbp+0x298]
        add     r12, rax
        adc     r13, 0
        add     r12, r10
        adc     r13, r11
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        shr     r13, 58
        add     rax, rax
        mov     [rbp+0x130], rax
        add     rax, [rbp+0x10]
        mov     [rbp+0x370], rax
        mov     rsi, r12
        mov     rdi, r13
        mov     rdx, [rbp+0x318]
        sub     rdx, [rbp+0x330]
        mulx    r9, r8, [rbp+0x2e8]
        mulx    r11, r10, [rbp+0x2f0]
        mulx    r13, r12, [rbp+0x2f8]
        mov     rdx, [rbp+0x320]
        sub     rdx, [rbp+0x338]
        mulx    rbx, rax, [rbp+0x2e0]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x2e8]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x2f0]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x328]
        sub     rdx, [rbp+0x340]
        mulx    rbx, rax, [rbp+0x2d8]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x2e0]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x2e8]
        add     r12, rax
        adc     r13, rbx
        mov     [rbp+0x6e8], r8
        mov     [rbp+0x6f0], r9
        mov     [rbp+0x6f8], r10
        mov     [rbp+0x700], r11
        mov     [rbp+0x708], r12
        mov     [rbp+0x710], r13
        mov     rdx, [rbp+0x330]
        mulx    r9, r8, [rbp+0x658]
        mulx    r11, r10, [rbp+0x660]
        mulx    r13, r12, [rbp+0x668]
        mov     rdx, [rbp+0x338]
        mulx    rbx, rax, [rbp+0x650]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x658]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x660]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x340]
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
        mov     rax, [rbp+0x60]
        add     rax, [rbp+0x2a0]
        add     r8, rax
        adc     r9, 0
        add     r8, rsi
        adc     r9, rdi
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        shr     r9, 58
        add     rax, rax
        mov     [rbp+0x138], rax
        add     rax, [rbp+0x18]
        mov     [rbp+0x378], rax
        mov     rax, [rbp+0x68]
        add     rax, [rbp+0x2a8]
        add     r10, rax
        adc     r11, 0
        add     r10, r8
        adc     r11, r9
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        shr     r11, 58
        add     rax, rax
        mov     [rbp+0x140], rax
        add     rax, [rbp+0x20]
        mov     [rbp+0x380], rax
        mov     rax, [rbp+0x70]
        add     rax, [rbp+0x2b0]
        add     r12, rax
        adc     r13, 0
        add     r12, r10
        adc     r13, r11
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        shr     r13, 58
        add     rax, rax
        mov     [rbp+0x148], rax
        add     rax, [rbp+0x28]
        mov     [rbp+0x388], rax
        mov     rsi, r12
        mov     rdi, r13
        mov     rdx, [rbp+0x318]
        mulx    r9, r8, [rbp+0x670]
        mulx    r11, r10, [rbp+0x678]
        mulx    r13, r12, [rbp+0x680]
        mov     rdx, [rbp+0x320]
        mulx    rbx, rax, [rbp+0x668]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x670]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x678]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x328]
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
        mov     rax, [rbp+0x78]
        add     rax, [rbp+0x2b8]
        add     r8, rax
        adc     r9, 0
        add     r8, rsi
        adc     r9, rdi
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        shr     r9, 58
        add     rax, rax
        mov     [rbp+0x150], rax
        add     rax, [rbp+0x30]
        mov     [rbp+0x390], rax
        mov     rax, [rbp+0x80]
        add     rax, [rbp+0x2c0]
        add     r10, rax
        adc     r11, 0
        add     r10, r8
        adc     r11, r9
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        shr     r11, 58
        add     rax, rax
        mov     [rbp+0x158], rax
        add     rax, [rbp+0x38]
        mov     [rbp+0x398], rax
        mov     rax, [rbp+0x88]
        add     rax, [rbp+0x2c8]
        add     r12, rax
        adc     r13, 0
        add     r12, r10
        adc     r13, r11
        mov     rax, r12
        shl     rax, 7
        shr     rax, 7
        shrd    r12, r13, 57
        shr     r13, 57
        add     rax, rax
        mov     [rbp+0x160], rax
        add     rax, [rbp+0x40]
        mov     [rbp+0x3a0], rax
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        add     rax, rax
        add     r12, r12
        add     [rbp+0x120], rax
        add     [rbp+0x128], r12
        add     [rbp+0x360], rax
        add     [rbp+0x368], r12
        mov     rax, [rbp+0x48]
        add     rax, [r15+0xa8]
        sub     rax, [rbp+0x90]
        mov     [rbp+0x2d0], rax
        mov     rax, [rbp+0x50]
        add     rax, [r15+0xb0]
        sub     rax, [rbp+0x98]
        mov     [rbp+0x2d8], rax
        mov     rax, [rbp+0x58]
        add     rax, [r15+0xb8]
        sub     rax, [rbp+0xa0]
        mov     [rbp+0x2e0], rax
        mov     rax, [rbp+0x60]
        add     rax, [r15-0x20]
        sub     rax, [rbp+0xa8]
        mov     [rbp+0x2e8], rax
        mov     rax, [rbp+0x68]
        add     rax, [r15-0x80]
        sub     rax, [rbp+0xb0]
        mov     [rbp+0x2f0], rax
        mov     rax, [rbp+0x70]
        add     rax, [r15+0xc0]
        sub     rax, [rbp+0xb8]
        mov     [rbp+0x2f8], rax
        mov     rax, [rbp+0x78]
        add     rax, [r15+0x58]
        sub     rax, [rbp+0xc0]
        mov     [rbp+0x300], rax
        mov     rax, [rbp+0x80]
        add     rax, [r15+0x10]
        sub     rax, [rbp+0xc8]
        mov     [rbp+0x308], rax
        mov     rax, [rbp+0x88]
        add     rax, [r15+0x38]
        sub     rax, [rbp+0xd0]
        mov     [rbp+0x310], rax
        mov     rdx, [rbp+0x120]
        mulx    r9, r8, [rbp+0x120]
        add     rdx, rdx
        mulx    r11, r10, [rbp+0x128]
        mulx    r13, r12, [rbp+0x130]
        mov     rdx, [rbp+0x148]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x148]
        add     r10, rax
        adc     r11, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x140]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x150]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x158]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x130]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x138]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x140]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x160]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x128]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x130]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x138]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x150]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x138]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x140]
        add     r10, rax
        adc     r11, rbx
        mov     rdx, [rbp+0x128]
        mulx    rbx, rax, [rbp+0x128]
        add     r12, rax
        adc     r13, rbx
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        shr     r9, 58
        mov     [rbp+0xd8], rax
        add     r10, r8
        adc     r11, r9
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        shr     r11, 58
        mov     [rbp+0xe0], rax
        add     r12, r10
        adc     r13, r11
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        mov     [rbp+0xe8], rax
        mov     rsi, r12
        mov     rdx, [rbp+0x120]
        add     rdx, rdx
        mulx    r9, r8, [rbp+0x138]
        mulx    r11, r10, [rbp+0x140]
        mulx    r13, r12, [rbp+0x148]
        mov     rdx, [rbp+0x128]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x130]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x138]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x140]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x158]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x158]
        add     r12, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x148]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x150]
        add     r10, rax
        adc     r11, rbx
        mov     rdx, [rbp+0x160]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x140]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x148]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x150]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x130]
        mulx    rbx, rax, [rbp+0x130]
        add     r10, rax
        adc     r11, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x138]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x150]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x150]
        add     r8, rax
        adc     r9, rbx
        add     r8, rsi
        adc     r9, 0
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        mov     [rbp+0xf0], rax
        add     r10, r8
        adc     r11, 0
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        mov     [rbp+0xf8], rax
        add     r12, r10
        adc     r13, 0
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        mov     [rbp+0x100], rax
        mov     rsi, r12
        mov     rdx, [rbp+0x120]
        add     rdx, rdx
        mulx    r9, r8, [rbp+0x150]
        mulx    r11, r10, [rbp+0x158]
        mulx    r13, r12, [rbp+0x160]
        mov     rdx, [rbp+0x128]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x148]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x150]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x158]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x130]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x140]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x148]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x150]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x138]
        mulx    rbx, rax, [rbp+0x138]
        add     r8, rax
        adc     r9, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x140]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x148]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x160]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x160]
        add     r10, rax
        adc     r11, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x158]
        add     r8, rax
        adc     r9, rbx
        mov     rdx, [rbp+0x140]
        mulx    rbx, rax, [rbp+0x140]
        add     r12, rax
        adc     r13, rbx
        add     r8, rsi
        adc     r9, 0
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        mov     [rbp+0x108], rax
        add     r10, r8
        adc     r11, 0
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        mov     [rbp+0x110], rax
        add     r12, r10
        adc     r13, 0
        mov     rax, r12
        shl     rax, 7
        shr     rax, 7
        shrd    r12, r13, 57
        shr     r13, 57
        mov     [rbp+0x118], rax
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        add     [rbp+0xd8], rax
        add     [rbp+0xe0], r12
        mov     rax, [rbp+0xd8]
        shl     rax, 3
        mov     [rbp+0x318], rax
        mov     rax, [rbp+0xe0]
        shl     rax, 3
        mov     [rbp+0x320], rax
        mov     rax, [rbp+0xe8]
        shl     rax, 3
        mov     [rbp+0x328], rax
        mov     rax, [rbp+0xf0]
        shl     rax, 3
        mov     [rbp+0x330], rax
        mov     rax, [rbp+0xf8]
        shl     rax, 3
        mov     [rbp+0x338], rax
        mov     rax, [rbp+0x100]
        shl     rax, 3
        mov     [rbp+0x340], rax
        mov     rax, [rbp+0x108]
        shl     rax, 3
        mov     [rbp+0x348], rax
        mov     rax, [rbp+0x110]
        shl     rax, 3
        mov     [rbp+0x350], rax
        mov     rax, [rbp+0x118]
        shl     rax, 3
        mov     [rbp+0x358], rax
        mov     rdx, [rbp+0x360]
        mulx    r9, r8, [rbp+0x360]
        add     rdx, rdx
        mulx    r11, r10, [rbp+0x368]
        mulx    r13, r12, [rbp+0x370]
        mov     rdx, [rbp+0x388]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x388]
        add     r10, rax
        adc     r11, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x380]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x390]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x398]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x370]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x378]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x380]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x3a0]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x368]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x370]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x378]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x390]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x378]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x380]
        add     r10, rax
        adc     r11, rbx
        mov     rdx, [rbp+0x368]
        mulx    rbx, rax, [rbp+0x368]
        add     r12, rax
        adc     r13, rbx
        mov     rax, [r15+0xb0]
        sub     rax, [rbp+0x288]
        sub     rax, [rbp+0x288]
        sub     rax, [rbp+0x48]
        sub     rax, [rbp+0xd8]
        add     r8, rax
        adc     r9, 0
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        shr     r9, 58
        mov     [rbp], rax
        mov     rax, [r15+0xb0]
        sub     rax, [rbp+0x290]
        sub     rax, [rbp+0x290]
        sub     rax, [rbp+0x50]
        sub     rax, [rbp+0xe0]
        add     r10, rax
        adc     r11, 0
        add     r10, r8
        adc     r11, r9
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        shr     r11, 58
        mov     [rbp+0x8], rax
        mov     rax, [r15+0xb0]
        sub     rax, [rbp+0x298]
        sub     rax, [rbp+0x298]
        sub     rax, [rbp+0x58]
        sub     rax, [rbp+0xe8]
        add     r12, rax
        adc     r13, 0
        add     r12, r10
        adc     r13, r11
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        shr     r13, 58
        mov     [rbp+0x10], rax
        mov     rsi, r12
        mov     rdi, r13
        mov     rdx, [rbp+0x360]
        add     rdx, rdx
        mulx    r9, r8, [rbp+0x378]
        mulx    r11, r10, [rbp+0x380]
        mulx    r13, r12, [rbp+0x388]
        mov     rdx, [rbp+0x368]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x370]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x378]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x380]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x398]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x398]
        add     r12, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x388]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x390]
        add     r10, rax
        adc     r11, rbx
        mov     rdx, [rbp+0x3a0]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x380]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x388]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x390]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x370]
        mulx    rbx, rax, [rbp+0x370]
        add     r10, rax
        adc     r11, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x378]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x390]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x390]
        add     r8, rax
        adc     r9, rbx
        mov     rax, [r15+0xb0]
        sub     rax, [rbp+0x2a0]
        sub     rax, [rbp+0x2a0]
        sub     rax, [rbp+0x60]
        sub     rax, [rbp+0xf0]
        add     r8, rax
        adc     r9, 0
        add     r8, rsi
        adc     r9, rdi
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        shr     r9, 58
        mov     [rbp+0x18], rax
        mov     rax, [r15+0xb0]
        sub     rax, [rbp+0x2a8]
        sub     rax, [rbp+0x2a8]
        sub     rax, [rbp+0x68]
        sub     rax, [rbp+0xf8]
        add     r10, rax
        adc     r11, 0
        add     r10, r8
        adc     r11, r9
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        shr     r11, 58
        mov     [rbp+0x20], rax
        mov     rax, [r15+0xb0]
        sub     rax, [rbp+0x2b0]
        sub     rax, [rbp+0x2b0]
        sub     rax, [rbp+0x70]
        sub     rax, [rbp+0x100]
        add     r12, rax
        adc     r13, 0
        add     r12, r10
        adc     r13, r11
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        shr     r13, 58
        mov     [rbp+0x28], rax
        mov     rsi, r12
        mov     rdi, r13
        mov     rdx, [rbp+0x360]
        add     rdx, rdx
        mulx    r9, r8, [rbp+0x390]
        mulx    r11, r10, [rbp+0x398]
        mulx    r13, r12, [rbp+0x3a0]
        mov     rdx, [rbp+0x368]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x388]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x390]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x398]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x370]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x380]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x388]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x390]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x378]
        mulx    rbx, rax, [rbp+0x378]
        add     r8, rax
        adc     r9, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x380]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x388]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x3a0]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x3a0]
        add     r10, rax
        adc     r11, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x398]
        add     r8, rax
        adc     r9, rbx
        mov     rdx, [rbp+0x380]
        mulx    rbx, rax, [rbp+0x380]
        add     r12, rax
        adc     r13, rbx
        mov     rax, [r15+0xb0]
        sub     rax, [rbp+0x2b8]
        sub     rax, [rbp+0x2b8]
        sub     rax, [rbp+0x78]
        sub     rax, [rbp+0x108]
        add     r8, rax
        adc     r9, 0
        add     r8, rsi
        adc     r9, rdi
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        shr     r9, 58
        mov     [rbp+0x30], rax
        mov     rax, [r15+0xb0]
        sub     rax, [rbp+0x2c0]
        sub     rax, [rbp+0x2c0]
        sub     rax, [rbp+0x80]
        sub     rax, [rbp+0x110]
        add     r10, rax
        adc     r11, 0
        add     r10, r8
        adc     r11, r9
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        shr     r11, 58
        mov     [rbp+0x38], rax
        mov     rax, [r15+0xc8]
        sub     rax, [rbp+0x2c8]
        sub     rax, [rbp+0x2c8]
        sub     rax, [rbp+0x88]
        sub     rax, [rbp+0x118]
        add     r12, rax
        adc     r13, 0
        add     r12, r10
        adc     r13, r11
        mov     rax, r12
        shl     rax, 7
        shr     rax, 7
        shrd    r12, r13, 57
        shr     r13, 57
        mov     [rbp+0x40], rax
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        add     [rbp], rax
        add     [rbp+0x8], r12
        mov     rdx, [rbp]
        mulx    r9, r8, [rbp]
        add     rdx, rdx
        mulx    r11, r10, [rbp+0x8]
        mulx    r13, r12, [rbp+0x10]
        mov     rdx, [rbp+0x28]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x28]
        add     r10, rax
        adc     r11, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x20]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x30]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x38]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x10]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x18]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x20]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x40]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x8]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x10]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x18]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x30]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x18]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x20]
        add     r10, rax
        adc     r11, rbx
        mov     rdx, [rbp+0x8]
        mulx    rbx, rax, [rbp+0x8]
        add     r12, rax
        adc     r13, rbx
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        mov     [rbp+0x48], rax
        add     r10, r8
        adc     r11, 0
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        mov     [rbp+0x50], rax
        add     r12, r10
        adc     r13, 0
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        mov     [rbp+0x58], rax
        mov     rsi, r12
        mov     rdx, [rbp]
        add     rdx, rdx
        mulx    r9, r8, [rbp+0x18]
        mulx    r11, r10, [rbp+0x20]
        mulx    r13, r12, [rbp+0x28]
        mov     rdx, [rbp+0x8]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x10]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x18]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x20]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x38]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x38]
        add     r12, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x28]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x30]
        add     r10, rax
        adc     r11, rbx
        mov     rdx, [rbp+0x40]
        add     rdx, rdx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x20]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x28]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x30]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x10]
        mulx    rbx, rax, [rbp+0x10]
        add     r10, rax
        adc     r11, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x18]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x30]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x30]
        add     r8, rax
        adc     r9, rbx
        add     r8, rsi
        adc     r9, 0
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        mov     [rbp+0x60], rax
        add     r10, r8
        adc     r11, 0
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        mov     [rbp+0x68], rax
        add     r12, r10
        adc     r13, 0
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        mov     [rbp+0x70], rax
        mov     rsi, r12
        mov     rdx, [rbp]
        add     rdx, rdx
        mulx    r9, r8, [rbp+0x30]
        mulx    r11, r10, [rbp+0x38]
        mulx    r13, r12, [rbp+0x40]
        mov     rdx, [rbp+0x8]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x28]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x30]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x38]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x10]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x20]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x28]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x30]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x18]
        mulx    rbx, rax, [rbp+0x18]
        add     r8, rax
        adc     r9, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x20]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x28]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x40]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x40]
        add     r10, rax
        adc     r11, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x38]
        add     r8, rax
        adc     r9, rbx
        mov     rdx, [rbp+0x20]
        mulx    rbx, rax, [rbp+0x20]
        add     r12, rax
        adc     r13, rbx
        add     r8, rsi
        adc     r9, 0
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        mov     [rbp+0x78], rax
        add     r10, r8
        adc     r11, 0
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        mov     [rbp+0x80], rax
        add     r12, r10
        adc     r13, 0
        mov     rax, r12
        shl     rax, 7
        shr     rax, 7
        shrd    r12, r13, 57
        mov     [rbp+0x88], rax
        bzhi    rax, r12, r14
        shr     r12, 58
        add     [rbp+0x48], rax
        add     [rbp+0x50], r12
        mov     r8, [rbp+0x330]
        mov     r9, [rbp+0x338]
        mov     r10, [rbp+0x340]
        mov     r11, [rbp+0x348]
        mov     r12, [rbp+0x350]
        mov     r13, [rbp+0x358]
        lea     rax, [r10+r13]
        add     rax, [rbp+0x328]
        mov     [rbp+0x680], rax
        add     rax, r13
        mov     [rbp+0x668], rax
        add     rax, r10
        mov     [rbp+0x650], rax
        add     rax, [rbp+0x328]
        mov     [rbp+0x638], rax
        lea     rbx, [r9+r12]
        add     rbx, [rbp+0x320]
        mov     [rbp+0x678], rbx
        add     rbx, r12
        mov     [rbp+0x660], rbx
        add     rbx, r9
        mov     [rbp+0x648], rbx
        add     rbx, [rbp+0x320]
        mov     [rbp+0x630], rbx
        lea     rdx, [r8+r11]
        add     rdx, [rbp+0x318]
        mov     [rbp+0x670], rdx
        add     rdx, r11
        mov     [rbp+0x658], rdx
        add     rdx, r8
        mov     [rbp+0x640], rdx
        mov     rdx, [rbp+0x2e8]
        sub     rdx, [rbp+0x300]
        add     rdx, rdx
        mulx    r9, r8, [rbp+0x348]
        mulx    r11, r10, [rbp+0x350]
        mulx    r13, r12, [rbp+0x358]
        mov     rdx, [rbp+0x2f0]
        sub     rdx, [rbp+0x308]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x340]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x348]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x350]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x2f8]
        sub     rdx, [rbp+0x310]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x338]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x340]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x348]
        add     r12, rax
        adc     r13, rbx
        mov     [rbp+0x688], r8
        mov     [rbp+0x690], r9
        mov     [rbp+0x698], r10
        mov     [rbp+0x6a0], r11
        mov     [rbp+0x6a8], r12
        mov     [rbp+0x6b0], r13
        mov     rdx, [rbp+0x2d0]
        sub     rdx, [rbp+0x300]
        mulx    r9, r8, [rbp+0x318]
        mulx    r11, r10, [rbp+0x320]
        mulx    r13, r12, [rbp+0x328]
        mov     rdx, [rbp+0x2d8]
        sub     rdx, [rbp+0x308]
        mulx    rbx, rax, [rbp+0x318]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x320]
        add     r12, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x358]
        add     r8, rax
        adc     r9, rbx
        mov     rdx, [rbp+0x2e0]
        sub     rdx, [rbp+0x310]
        mulx    rbx, rax, [rbp+0x318]
        add     r12, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x350]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x358]
        add     r10, rax
        adc     r11, rbx
        mov     [rbp+0x6b8], r8
        mov     [rbp+0x6c0], r9
        mov     [rbp+0x6c8], r10
        mov     [rbp+0x6d0], r11
        mov     [rbp+0x6d8], r12
        mov     [rbp+0x6e0], r13
        mov     rdx, [rbp+0x300]
        mulx    r9, r8, [rbp+0x640]
        mulx    r11, r10, [rbp+0x648]
        mulx    r13, r12, [rbp+0x650]
        mov     rdx, [rbp+0x308]
        mulx    rbx, rax, [rbp+0x638]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x640]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x648]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x310]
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
        mov     rax, [r15+0x28]
        sub     rax, [rbp+0x48]
        sub     rax, [rbp+0x48]
        add     r8, rax
        adc     r9, 0
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        shr     r9, 58
        mov     [rbp+0x90], rax
        mov     rax, [r15+0x28]
        sub     rax, [rbp+0x50]
        sub     rax, [rbp+0x50]
        add     r10, rax
        adc     r11, 0
        add     r10, r8
        adc     r11, r9
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        shr     r11, 58
        mov     [rbp+0x98], rax
        mov     rax, [r15+0x28]
        sub     rax, [rbp+0x58]
        sub     rax, [rbp+0x58]
        add     r12, rax
        adc     r13, 0
        add     r12, r10
        adc     r13, r11
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        shr     r13, 58
        mov     [rbp+0xa0], rax
        mov     rsi, r12
        mov     rdi, r13
        mov     rdx, [rbp+0x2d0]
        sub     rdx, [rbp+0x2e8]
        mulx    r9, r8, [rbp+0x330]
        mulx    r11, r10, [rbp+0x338]
        mulx    r13, r12, [rbp+0x340]
        mov     rdx, [rbp+0x2d8]
        sub     rdx, [rbp+0x2f0]
        mulx    rbx, rax, [rbp+0x328]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x330]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x338]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x2e0]
        sub     rdx, [rbp+0x2f8]
        mulx    rbx, rax, [rbp+0x320]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x328]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x330]
        add     r12, rax
        adc     r13, rbx
        mov     [rbp+0x6e8], r8
        mov     [rbp+0x6f0], r9
        mov     [rbp+0x6f8], r10
        mov     [rbp+0x700], r11
        mov     [rbp+0x708], r12
        mov     [rbp+0x710], r13
        mov     rdx, [rbp+0x2e8]
        mulx    r9, r8, [rbp+0x658]
        mulx    r11, r10, [rbp+0x660]
        mulx    r13, r12, [rbp+0x668]
        mov     rdx, [rbp+0x2f0]
        mulx    rbx, rax, [rbp+0x650]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x658]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x660]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x2f8]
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
        mov     rax, [r15+0x28]
        sub     rax, [rbp+0x60]
        sub     rax, [rbp+0x60]
        add     r8, rax
        adc     r9, 0
        add     r8, rsi
        adc     r9, rdi
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        shr     r9, 58
        mov     [rbp+0xa8], rax
        mov     rax, [r15+0x28]
        sub     rax, [rbp+0x68]
        sub     rax, [rbp+0x68]
        add     r10, rax
        adc     r11, 0
        add     r10, r8
        adc     r11, r9
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        shr     r11, 58
        mov     [rbp+0xb0], rax
        mov     rax, [r15+0x28]
        sub     rax, [rbp+0x70]
        sub     rax, [rbp+0x70]
        add     r12, rax
        adc     r13, 0
        add     r12, r10
        adc     r13, r11
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        shr     r13, 58
        mov     [rbp+0xb8], rax
        mov     rsi, r12
        mov     rdi, r13
        mov     rdx, [rbp+0x2d0]
        mulx    r9, r8, [rbp+0x670]
        mulx    r11, r10, [rbp+0x678]
        mulx    r13, r12, [rbp+0x680]
        mov     rdx, [rbp+0x2d8]
        mulx    rbx, rax, [rbp+0x668]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x670]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x678]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x2e0]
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
        mov     rax, [r15+0x28]
        sub     rax, [rbp+0x78]
        sub     rax, [rbp+0x78]
        add     r8, rax
        adc     r9, 0
        add     r8, rsi
        adc     r9, rdi
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        shr     r9, 58
        mov     [rbp+0xc0], rax
        mov     rax, [r15+0x28]
        sub     rax, [rbp+0x80]
        sub     rax, [rbp+0x80]
        add     r10, rax
        adc     r11, 0
        add     r10, r8
        adc     r11, r9
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        shr     r11, 58
        mov     [rbp+0xc8], rax
        mov     rax, [r15+0xa0]
        sub     rax, [rbp+0x88]
        sub     rax, [rbp+0x88]
        add     r12, rax
        adc     r13, 0
        add     r12, r10
        adc     r13, r11
        mov     rax, r12
        shl     rax, 7
        shr     rax, 7
        shrd    r12, r13, 57
        shr     r13, 57
        mov     [rbp+0xd0], rax
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        add     [rbp+0x90], rax
        add     [rbp+0x98], r12
        mov     rax, [rbp+0x240]
        mov     [rbp+0x168], rax
        mov     rax, [rbp+0x248]
        mov     [rbp+0x170], rax
        mov     rax, [rbp+0x250]
        mov     [rbp+0x178], rax
        mov     rax, [rbp+0x258]
        mov     [rbp+0x180], rax
        mov     rax, [rbp+0x260]
        mov     [rbp+0x188], rax
        mov     rax, [rbp+0x268]
        mov     [rbp+0x190], rax
        mov     rax, [rbp+0x270]
        mov     [rbp+0x198], rax
        mov     rax, [rbp+0x278]
        mov     [rbp+0x1a0], rax
        mov     rax, [rbp+0x280]
        mov     [rbp+0x1a8], rax
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_dbl)

// ****************************************************************************
// Local routine: the merged doubling and addition: R = -2Q from the state
// of Q, then R + T for the affine entry T = (x, y) at rbp + 432,
// the state of R + T (12M + 7S, one halving), and its x in
// rbp + 1512; kernels called.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_add)

        .balign 64
Lp521_jscalarmul_add:
        CFI_START
        lea     rdi, [rbp+0x240]
        lea     rsi, [rbp+0x48]
        lea     rdx, [rbp+0x90]
        CFI_CALL(Lp521_jscalarmul_lsub)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0xd8]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x90]
        lea     rcx, [rbp]
        CFI_CALL(Lp521_jscalarmul_kmul)
        mov     r8, [rbp+0x2d0]
        mov     rbx, [rbp+0x288]
        lea     r8, [r8+2*rbx]
        mov     r9, [rbp+0x2d8]
        mov     rbx, [rbp+0x290]
        lea     r9, [r9+2*rbx]
        mov     r10, [rbp+0x2e0]
        mov     rbx, [rbp+0x298]
        lea     r10, [r10+2*rbx]
        mov     r11, [rbp+0x2e8]
        mov     rbx, [rbp+0x2a0]
        lea     r11, [r11+2*rbx]
        mov     r12, [rbp+0x2f0]
        mov     rbx, [rbp+0x2a8]
        lea     r12, [r12+2*rbx]
        mov     r13, [rbp+0x2f8]
        mov     rbx, [rbp+0x2b0]
        lea     r13, [r13+2*rbx]
        mov     rax, [rbp+0x300]
        mov     rbx, [rbp+0x2b8]
        lea     rax, [rax+2*rbx]
        mov     rcx, [rbp+0x308]
        mov     rbx, [rbp+0x2c0]
        lea     rcx, [rcx+2*rbx]
        mov     rdi, [rbp+0x310]
        mov     rbx, [rbp+0x2c8]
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
        mov     [rbp+0x2d0], r8
        mov     [rbp+0x2d8], r9
        mov     [rbp+0x2e0], r10
        mov     [rbp+0x2e8], r11
        mov     [rbp+0x2f0], r12
        mov     [rbp+0x2f8], r13
        mov     [rbp+0x300], rax
        mov     [rbp+0x308], rcx
        mov     [rbp+0x310], rdi
        imul    rax, [rbp+0x120], 3
        mov     [rbp+0x288], rax
        imul    rax, [rbp+0x128], 3
        mov     [rbp+0x290], rax
        imul    rax, [rbp+0x130], 3
        mov     [rbp+0x298], rax
        imul    rax, [rbp+0x138], 3
        mov     [rbp+0x2a0], rax
        imul    rax, [rbp+0x140], 3
        mov     [rbp+0x2a8], rax
        imul    rax, [rbp+0x148], 3
        mov     [rbp+0x2b0], rax
        imul    rax, [rbp+0x150], 3
        mov     [rbp+0x2b8], rax
        imul    rax, [rbp+0x158], 3
        mov     [rbp+0x2c0], rax
        imul    rax, [rbp+0x160], 3
        mov     [rbp+0x2c8], rax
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
        lea     rdi, [rbp+0x318]
        lea     rsi, [rbp+0x168]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        mov     rax, [rbp+0x318]
        shl     rax, 1
        mov     [rbp+0x318], rax
        mov     rax, [rbp+0x320]
        shl     rax, 1
        mov     [rbp+0x320], rax
        mov     rax, [rbp+0x328]
        shl     rax, 1
        mov     [rbp+0x328], rax
        mov     rax, [rbp+0x330]
        shl     rax, 1
        mov     [rbp+0x330], rax
        mov     rax, [rbp+0x338]
        shl     rax, 1
        mov     [rbp+0x338], rax
        mov     rax, [rbp+0x340]
        shl     rax, 1
        mov     [rbp+0x340], rax
        mov     rax, [rbp+0x348]
        shl     rax, 1
        mov     [rbp+0x348], rax
        mov     rax, [rbp+0x350]
        shl     rax, 1
        mov     [rbp+0x350], rax
        mov     rax, [rbp+0x358]
        shl     rax, 1
        mov     [rbp+0x358], rax
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x318]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x360]
        lea     rsi, [rbp+0x1b0]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        mov     r8, [rbp+0x360]
        add     r8, [r15+0xd0]
        imul    rbx, [rbp+0x240], -12
        add     r8, rbx
        mov     r9, [rbp+0x368]
        add     r9, [r15+0xd0]
        imul    rbx, [rbp+0x248], -12
        add     r9, rbx
        mov     r10, [rbp+0x370]
        add     r10, [r15+0xd0]
        imul    rbx, [rbp+0x250], -12
        add     r10, rbx
        mov     r11, [rbp+0x378]
        add     r11, [r15+0xd0]
        imul    rbx, [rbp+0x258], -12
        add     r11, rbx
        mov     r12, [rbp+0x380]
        add     r12, [r15+0xd0]
        imul    rbx, [rbp+0x260], -12
        add     r12, rbx
        mov     r13, [rbp+0x388]
        add     r13, [r15+0xd0]
        imul    rbx, [rbp+0x268], -12
        add     r13, rbx
        mov     rax, [rbp+0x390]
        add     rax, [r15+0xd0]
        imul    rbx, [rbp+0x270], -12
        add     rax, rbx
        mov     rcx, [rbp+0x398]
        add     rcx, [r15+0xd0]
        imul    rbx, [rbp+0x278], -12
        add     rcx, rbx
        mov     rdi, [rbp+0x3a0]
        add     rdi, [r15+0xd8]
        imul    rbx, [rbp+0x280], -12
        add     rdi, rbx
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
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x1f8]
        lea     rcx, [rbp+0x318]
        CFI_CALL(Lp521_jscalarmul_kmul)
        mov     r8, [rbp+0x3c0]
        mov     r9, [rbp+0x3c8]
        mov     r10, [rbp+0x3d0]
        mov     r11, [rbp+0x3d8]
        mov     r12, [rbp+0x3e0]
        mov     r13, [rbp+0x3e8]
        lea     rax, [r10+r13]
        add     rax, [rbp+0x3b8]
        mov     [rbp+0x680], rax
        add     rax, r13
        mov     [rbp+0x668], rax
        add     rax, r10
        mov     [rbp+0x650], rax
        add     rax, [rbp+0x3b8]
        mov     [rbp+0x638], rax
        lea     rbx, [r9+r12]
        add     rbx, [rbp+0x3b0]
        mov     [rbp+0x678], rbx
        add     rbx, r12
        mov     [rbp+0x660], rbx
        add     rbx, r9
        mov     [rbp+0x648], rbx
        add     rbx, [rbp+0x3b0]
        mov     [rbp+0x630], rbx
        lea     rdx, [r8+r11]
        add     rdx, [rbp+0x3a8]
        mov     [rbp+0x670], rdx
        add     rdx, r11
        mov     [rbp+0x658], rdx
        add     rdx, r8
        mov     [rbp+0x640], rdx
        mov     rdx, [rbp+0x2a0]
        sub     rdx, [rbp+0x2b8]
        add     rdx, [r15-0x50]
        add     rdx, rdx
        mulx    r9, r8, [rbp+0x3d8]
        mulx    r11, r10, [rbp+0x3e0]
        mulx    r13, r12, [rbp+0x3e8]
        mov     rdx, [rbp+0x2a8]
        sub     rdx, [rbp+0x2c0]
        add     rdx, [r15-0x50]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x3d0]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x3d8]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x3e0]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x2b0]
        sub     rdx, [rbp+0x2c8]
        add     rdx, [r15-0x48]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x3c8]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x3d0]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x3d8]
        add     r12, rax
        adc     r13, rbx
        mov     [rbp+0x688], r8
        mov     [rbp+0x690], r9
        mov     [rbp+0x698], r10
        mov     [rbp+0x6a0], r11
        mov     [rbp+0x6a8], r12
        mov     [rbp+0x6b0], r13
        mov     rdx, [rbp+0x288]
        sub     rdx, [rbp+0x2b8]
        add     rdx, [r15+0xe0]
        mulx    r9, r8, [rbp+0x3a8]
        mulx    r11, r10, [rbp+0x3b0]
        mulx    r13, r12, [rbp+0x3b8]
        mov     rdx, [rbp+0x290]
        sub     rdx, [rbp+0x2c0]
        add     rdx, [r15+0x10]
        mulx    rbx, rax, [rbp+0x3a8]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x3b0]
        add     r12, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x3e8]
        add     r8, rax
        adc     r9, rbx
        mov     rdx, [rbp+0x298]
        sub     rdx, [rbp+0x2c8]
        add     rdx, [r15+0x18]
        mulx    rbx, rax, [rbp+0x3a8]
        add     r12, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x3e0]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x3e8]
        add     r10, rax
        adc     r11, rbx
        mov     [rbp+0x6b8], r8
        mov     [rbp+0x6c0], r9
        mov     [rbp+0x6c8], r10
        mov     [rbp+0x6d0], r11
        mov     [rbp+0x6d8], r12
        mov     [rbp+0x6e0], r13
        mov     rdx, [rbp+0x2b8]
        add     rdx, [r15-0x50]
        mulx    r9, r8, [rbp+0x640]
        mulx    r11, r10, [rbp+0x648]
        mulx    r13, r12, [rbp+0x650]
        mov     rdx, [rbp+0x2c0]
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
        mov     rdx, [rbp+0x2c8]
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
        mov     edx, 108
        mov     rbx, [r15+0x10]
        sub     rbx, [rbp+0x2d0]
        mulx    rbx, rax, rbx
        add     r8, rax
        adc     r9, rbx
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        mov     [rbp+0x3f0], rax
        mov     edx, 108
        mov     rbx, [r15+0x10]
        sub     rbx, [rbp+0x2d8]
        mulx    rbx, rax, rbx
        add     r10, rax
        adc     r11, rbx
        add     r10, r8
        adc     r11, 0
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        mov     [rbp+0x3f8], rax
        mov     edx, 108
        mov     rbx, [r15+0x10]
        sub     rbx, [rbp+0x2e0]
        mulx    rbx, rax, rbx
        add     r12, rax
        adc     r13, rbx
        add     r12, r10
        adc     r13, 0
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        mov     [rbp+0x400], rax
        mov     rsi, r12
        mov     rdx, [rbp+0x288]
        sub     rdx, [rbp+0x2a0]
        add     rdx, [r15+0xe8]
        mulx    r9, r8, [rbp+0x3c0]
        mulx    r11, r10, [rbp+0x3c8]
        mulx    r13, r12, [rbp+0x3d0]
        mov     rdx, [rbp+0x290]
        sub     rdx, [rbp+0x2a8]
        add     rdx, [r15-0x50]
        mulx    rbx, rax, [rbp+0x3b8]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x3c0]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x3c8]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x298]
        sub     rdx, [rbp+0x2b0]
        add     rdx, [r15-0x50]
        mulx    rbx, rax, [rbp+0x3b0]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x3b8]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x3c0]
        add     r12, rax
        adc     r13, rbx
        mov     [rbp+0x6e8], r8
        mov     [rbp+0x6f0], r9
        mov     [rbp+0x6f8], r10
        mov     [rbp+0x700], r11
        mov     [rbp+0x708], r12
        mov     [rbp+0x710], r13
        mov     rdx, [rbp+0x2a0]
        add     rdx, [r15+0x10]
        mulx    r9, r8, [rbp+0x658]
        mulx    r11, r10, [rbp+0x660]
        mulx    r13, r12, [rbp+0x668]
        mov     rdx, [rbp+0x2a8]
        add     rdx, [r15+0x10]
        mulx    rbx, rax, [rbp+0x650]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x658]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x660]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x2b0]
        add     rdx, [r15+0x38]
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
        mov     edx, 108
        mov     rbx, [r15+0x10]
        sub     rbx, [rbp+0x2e8]
        mulx    rbx, rax, rbx
        add     r8, rax
        adc     r9, rbx
        add     r8, rsi
        adc     r9, 0
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        mov     [rbp+0x408], rax
        mov     edx, 108
        mov     rbx, [r15+0x10]
        sub     rbx, [rbp+0x2f0]
        mulx    rbx, rax, rbx
        add     r10, rax
        adc     r11, rbx
        add     r10, r8
        adc     r11, 0
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        mov     [rbp+0x410], rax
        mov     edx, 108
        mov     rbx, [r15+0x10]
        sub     rbx, [rbp+0x2f8]
        mulx    rbx, rax, rbx
        add     r12, rax
        adc     r13, rbx
        add     r12, r10
        adc     r13, 0
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        mov     [rbp+0x418], rax
        mov     rsi, r12
        mov     rdx, [rbp+0x288]
        add     rdx, [r15+0xf0]
        mulx    r9, r8, [rbp+0x670]
        mulx    r11, r10, [rbp+0x678]
        mulx    r13, r12, [rbp+0x680]
        mov     rdx, [rbp+0x290]
        add     rdx, [r15+0x50]
        mulx    rbx, rax, [rbp+0x668]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x670]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x678]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x298]
        add     rdx, [r15+0x58]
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
        mov     edx, 108
        mov     rbx, [r15+0x10]
        sub     rbx, [rbp+0x300]
        mulx    rbx, rax, rbx
        add     r8, rax
        adc     r9, rbx
        add     r8, rsi
        adc     r9, 0
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        mov     [rbp+0x420], rax
        mov     edx, 108
        mov     rbx, [r15+0x10]
        sub     rbx, [rbp+0x308]
        mulx    rbx, rax, rbx
        add     r10, rax
        adc     r11, rbx
        add     r10, r8
        adc     r11, 0
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        mov     [rbp+0x428], rax
        mov     edx, 108
        mov     rbx, [r15+0x38]
        sub     rbx, [rbp+0x310]
        mulx    rbx, rax, rbx
        add     r12, rax
        adc     r13, rbx
        add     r12, r10
        adc     r13, 0
        mov     rax, r12
        shl     rax, 7
        shr     rax, 7
        shrd    r12, r13, 57
        mov     [rbp+0x430], rax
        bzhi    rax, r12, r14
        shr     r12, 58
        add     [rbp+0x3f0], rax
        add     [rbp+0x3f8], r12
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x360]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x360]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x288]
        lea     rcx, [rbp+0x240]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x5e8]
        lea     rsi, [rbp+0x3f0]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        mov     r8, [rbp+0x5e8]
        add     r8, [r15+0xf8]
        sub     r8, [rbp+0x3a8]
        imul    rbx, [rbp+0x438], -24
        add     r8, rbx
        mov     r9, [rbp+0x5f0]
        add     r9, [r15+0xf8]
        sub     r9, [rbp+0x3b0]
        imul    rbx, [rbp+0x440], -24
        add     r9, rbx
        mov     r10, [rbp+0x5f8]
        add     r10, [r15+0xf8]
        sub     r10, [rbp+0x3b8]
        imul    rbx, [rbp+0x448], -24
        add     r10, rbx
        mov     r11, [rbp+0x600]
        add     r11, [r15+0xf8]
        sub     r11, [rbp+0x3c0]
        imul    rbx, [rbp+0x450], -24
        add     r11, rbx
        mov     r12, [rbp+0x608]
        add     r12, [r15+0xf8]
        sub     r12, [rbp+0x3c8]
        imul    rbx, [rbp+0x458], -24
        add     r12, rbx
        mov     r13, [rbp+0x610]
        add     r13, [r15+0xf8]
        sub     r13, [rbp+0x3d0]
        imul    rbx, [rbp+0x460], -24
        add     r13, rbx
        mov     rax, [rbp+0x618]
        add     rax, [r15+0xf8]
        sub     rax, [rbp+0x3d8]
        imul    rbx, [rbp+0x468], -24
        add     rax, rbx
        mov     rcx, [rbp+0x620]
        add     rcx, [r15+0xf8]
        sub     rcx, [rbp+0x3e0]
        imul    rbx, [rbp+0x470], -24
        add     rcx, rbx
        mov     rdi, [rbp+0x628]
        add     rdi, [r15+0x100]
        sub     rdi, [rbp+0x3e8]
        imul    rbx, [rbp+0x478], -24
        add     rdi, rbx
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
        mov     [rbp+0x5e8], r8
        mov     [rbp+0x5f0], r9
        mov     [rbp+0x5f8], r10
        mov     [rbp+0x600], r11
        mov     [rbp+0x608], r12
        mov     [rbp+0x610], r13
        mov     [rbp+0x618], rax
        mov     [rbp+0x620], rcx
        mov     [rbp+0x628], rdi
        imul    r8, [rbp+0x438], 12
        add     r8, [r15+0x10]
        sub     r8, [rbp+0x5e8]
        imul    r9, [rbp+0x440], 12
        add     r9, [r15+0x10]
        sub     r9, [rbp+0x5f0]
        imul    r10, [rbp+0x448], 12
        add     r10, [r15+0x10]
        sub     r10, [rbp+0x5f8]
        imul    r11, [rbp+0x450], 12
        add     r11, [r15+0x10]
        sub     r11, [rbp+0x600]
        imul    r12, [rbp+0x458], 12
        add     r12, [r15+0x10]
        sub     r12, [rbp+0x608]
        imul    r13, [rbp+0x460], 12
        add     r13, [r15+0x10]
        sub     r13, [rbp+0x610]
        imul    rax, [rbp+0x468], 12
        add     rax, [r15+0x10]
        sub     rax, [rbp+0x618]
        imul    rcx, [rbp+0x470], 12
        add     rcx, [r15+0x10]
        sub     rcx, [rbp+0x620]
        imul    rdi, [rbp+0x478], 12
        add     rdi, [r15+0x38]
        sub     rdi, [rbp+0x628]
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
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x2d0]
        lea     rcx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        mov     r8, [rbp+0x408]
        mov     r9, [rbp+0x410]
        mov     r10, [rbp+0x418]
        mov     r11, [rbp+0x420]
        mov     r12, [rbp+0x428]
        mov     r13, [rbp+0x430]
        lea     rax, [r10+r13]
        add     rax, [rbp+0x400]
        mov     [rbp+0x680], rax
        add     rax, r13
        mov     [rbp+0x668], rax
        add     rax, r10
        mov     [rbp+0x650], rax
        add     rax, [rbp+0x400]
        mov     [rbp+0x638], rax
        lea     rbx, [r9+r12]
        add     rbx, [rbp+0x3f8]
        mov     [rbp+0x678], rbx
        add     rbx, r12
        mov     [rbp+0x660], rbx
        add     rbx, r9
        mov     [rbp+0x648], rbx
        add     rbx, [rbp+0x3f8]
        mov     [rbp+0x630], rbx
        lea     rdx, [r8+r11]
        add     rdx, [rbp+0x3f0]
        mov     [rbp+0x670], rdx
        add     rdx, r11
        mov     [rbp+0x658], rdx
        add     rdx, r8
        mov     [rbp+0x640], rdx
        mov     rdx, [rbp+0x258]
        sub     rdx, [rbp+0x270]
        add     rdx, [r15+0x10]
        add     rdx, rdx
        mulx    r9, r8, [rbp+0x420]
        mulx    r11, r10, [rbp+0x428]
        mulx    r13, r12, [rbp+0x430]
        mov     rdx, [rbp+0x260]
        sub     rdx, [rbp+0x278]
        add     rdx, [r15+0x10]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x418]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x420]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x428]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x268]
        sub     rdx, [rbp+0x280]
        add     rdx, [r15+0x18]
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x410]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x418]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x420]
        add     r12, rax
        adc     r13, rbx
        mov     [rbp+0x688], r8
        mov     [rbp+0x690], r9
        mov     [rbp+0x698], r10
        mov     [rbp+0x6a0], r11
        mov     [rbp+0x6a8], r12
        mov     [rbp+0x6b0], r13
        mov     rdx, [rbp+0x240]
        sub     rdx, [rbp+0x270]
        add     rdx, [r15+0x20]
        mulx    r9, r8, [rbp+0x3f0]
        mulx    r11, r10, [rbp+0x3f8]
        mulx    r13, r12, [rbp+0x400]
        mov     rdx, [rbp+0x248]
        sub     rdx, [rbp+0x278]
        add     rdx, [r15+0x28]
        mulx    rbx, rax, [rbp+0x3f0]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x3f8]
        add     r12, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x430]
        add     r8, rax
        adc     r9, rbx
        mov     rdx, [rbp+0x250]
        sub     rdx, [rbp+0x280]
        add     rdx, [r15+0x30]
        mulx    rbx, rax, [rbp+0x3f0]
        add     r12, rax
        adc     r13, rbx
        add     rdx, rdx
        mulx    rbx, rax, [rbp+0x428]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x430]
        add     r10, rax
        adc     r11, rbx
        mov     [rbp+0x6b8], r8
        mov     [rbp+0x6c0], r9
        mov     [rbp+0x6c8], r10
        mov     [rbp+0x6d0], r11
        mov     [rbp+0x6d8], r12
        mov     [rbp+0x6e0], r13
        mov     rdx, [rbp+0x270]
        add     rdx, [r15+0x38]
        mulx    r9, r8, [rbp+0x640]
        mulx    r11, r10, [rbp+0x648]
        mulx    r13, r12, [rbp+0x650]
        mov     rdx, [rbp+0x278]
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
        mov     rdx, [rbp+0x280]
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
        mov     edx, 108
        mov     rbx, [r15+0x10]
        sub     rbx, [rbp+0x288]
        mulx    rbx, rax, rbx
        add     r8, rax
        adc     r9, rbx
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        mov     [rbp+0x120], rax
        mov     edx, 108
        mov     rbx, [r15+0x10]
        sub     rbx, [rbp+0x290]
        mulx    rbx, rax, rbx
        add     r10, rax
        adc     r11, rbx
        add     r10, r8
        adc     r11, 0
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        mov     [rbp+0x128], rax
        mov     edx, 108
        mov     rbx, [r15+0x10]
        sub     rbx, [rbp+0x298]
        mulx    rbx, rax, rbx
        add     r12, rax
        adc     r13, rbx
        add     r12, r10
        adc     r13, 0
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        mov     [rbp+0x130], rax
        mov     rsi, r12
        mov     rdx, [rbp+0x240]
        sub     rdx, [rbp+0x258]
        add     rdx, [r15+0x40]
        mulx    r9, r8, [rbp+0x408]
        mulx    r11, r10, [rbp+0x410]
        mulx    r13, r12, [rbp+0x418]
        mov     rdx, [rbp+0x248]
        sub     rdx, [rbp+0x260]
        add     rdx, [r15+0x10]
        mulx    rbx, rax, [rbp+0x400]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x408]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x410]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x250]
        sub     rdx, [rbp+0x268]
        add     rdx, [r15+0x10]
        mulx    rbx, rax, [rbp+0x3f8]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x400]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x408]
        add     r12, rax
        adc     r13, rbx
        mov     [rbp+0x6e8], r8
        mov     [rbp+0x6f0], r9
        mov     [rbp+0x6f8], r10
        mov     [rbp+0x700], r11
        mov     [rbp+0x708], r12
        mov     [rbp+0x710], r13
        mov     rdx, [rbp+0x258]
        add     rdx, [r15+0x48]
        mulx    r9, r8, [rbp+0x658]
        mulx    r11, r10, [rbp+0x660]
        mulx    r13, r12, [rbp+0x668]
        mov     rdx, [rbp+0x260]
        add     rdx, [r15+0x50]
        mulx    rbx, rax, [rbp+0x650]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x658]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x660]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x268]
        add     rdx, [r15+0x58]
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
        mov     edx, 108
        mov     rbx, [r15+0x10]
        sub     rbx, [rbp+0x2a0]
        mulx    rbx, rax, rbx
        add     r8, rax
        adc     r9, rbx
        add     r8, rsi
        adc     r9, 0
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        mov     [rbp+0x138], rax
        mov     edx, 108
        mov     rbx, [r15+0x10]
        sub     rbx, [rbp+0x2a8]
        mulx    rbx, rax, rbx
        add     r10, rax
        adc     r11, rbx
        add     r10, r8
        adc     r11, 0
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        mov     [rbp+0x140], rax
        mov     edx, 108
        mov     rbx, [r15+0x10]
        sub     rbx, [rbp+0x2b0]
        mulx    rbx, rax, rbx
        add     r12, rax
        adc     r13, rbx
        add     r12, r10
        adc     r13, 0
        bzhi    rax, r12, r14
        shrd    r12, r13, 58
        mov     [rbp+0x148], rax
        mov     rsi, r12
        mov     rdx, [rbp+0x240]
        add     rdx, [r15+0x60]
        mulx    r9, r8, [rbp+0x670]
        mulx    r11, r10, [rbp+0x678]
        mulx    r13, r12, [rbp+0x680]
        mov     rdx, [rbp+0x248]
        add     rdx, [r15-0x80]
        mulx    rbx, rax, [rbp+0x668]
        add     r8, rax
        adc     r9, rbx
        mulx    rbx, rax, [rbp+0x670]
        add     r10, rax
        adc     r11, rbx
        mulx    rbx, rax, [rbp+0x678]
        add     r12, rax
        adc     r13, rbx
        mov     rdx, [rbp+0x250]
        add     rdx, [r15+0x68]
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
        mov     edx, 108
        mov     rbx, [r15+0x10]
        sub     rbx, [rbp+0x2b8]
        mulx    rbx, rax, rbx
        add     r8, rax
        adc     r9, rbx
        add     r8, rsi
        adc     r9, 0
        bzhi    rax, r8, r14
        shrd    r8, r9, 58
        mov     [rbp+0x150], rax
        mov     edx, 108
        mov     rbx, [r15+0x10]
        sub     rbx, [rbp+0x2c0]
        mulx    rbx, rax, rbx
        add     r10, rax
        adc     r11, rbx
        add     r10, r8
        adc     r11, 0
        bzhi    rax, r10, r14
        shrd    r10, r11, 58
        mov     [rbp+0x158], rax
        mov     edx, 108
        mov     rbx, [r15+0x38]
        sub     rbx, [rbp+0x2c8]
        mulx    rbx, rax, rbx
        add     r12, rax
        adc     r13, rbx
        add     r12, r10
        adc     r13, 0
        mov     rax, r12
        shl     rax, 7
        shr     rax, 7
        shrd    r12, r13, 57
        mov     [rbp+0x160], rax
        bzhi    rax, r12, r14
        shr     r12, 58
        add     [rbp+0x120], rax
        add     [rbp+0x128], r12
        lea     rdi, [rbp+0x168]
        lea     rsi, [rbp+0x360]
        lea     rcx, [rbp+0x318]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x240]
        lea     rdx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmul_ladd)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x240]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmul_kmul)
        lea     rdi, [rbp+0x240]
        lea     rsi, [rbp+0x3f0]
        lea     rdx, [rbp+0x120]
        CFI_CALL(Lp521_jscalarmul_ladd)
        lea     rdi, [rbp+0xd8]
        lea     rsi, [rbp+0x120]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x240]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        mov     r8, [rbp+0x288]
        add     r8, [r15+0x108]
        sub     r8, [rbp+0x5e8]
        sub     r8, [rbp+0x3a8]
        imul    rbx, [rbp+0x438], -24
        add     r8, rbx
        sub     r8, [rbp+0xd8]
        sub     r8, [rbp+0x2d0]
        mov     r9, [rbp+0x290]
        add     r9, [r15+0x108]
        sub     r9, [rbp+0x5f0]
        sub     r9, [rbp+0x3b0]
        imul    rbx, [rbp+0x440], -24
        add     r9, rbx
        sub     r9, [rbp+0xe0]
        sub     r9, [rbp+0x2d8]
        mov     r10, [rbp+0x298]
        add     r10, [r15+0x108]
        sub     r10, [rbp+0x5f8]
        sub     r10, [rbp+0x3b8]
        imul    rbx, [rbp+0x448], -24
        add     r10, rbx
        sub     r10, [rbp+0xe8]
        sub     r10, [rbp+0x2e0]
        mov     r11, [rbp+0x2a0]
        add     r11, [r15+0x108]
        sub     r11, [rbp+0x600]
        sub     r11, [rbp+0x3c0]
        imul    rbx, [rbp+0x450], -24
        add     r11, rbx
        sub     r11, [rbp+0xf0]
        sub     r11, [rbp+0x2e8]
        mov     r12, [rbp+0x2a8]
        add     r12, [r15+0x108]
        sub     r12, [rbp+0x608]
        sub     r12, [rbp+0x3c8]
        imul    rbx, [rbp+0x458], -24
        add     r12, rbx
        sub     r12, [rbp+0xf8]
        sub     r12, [rbp+0x2f0]
        mov     r13, [rbp+0x2b0]
        add     r13, [r15+0x108]
        sub     r13, [rbp+0x610]
        sub     r13, [rbp+0x3d0]
        imul    rbx, [rbp+0x460], -24
        add     r13, rbx
        sub     r13, [rbp+0x100]
        sub     r13, [rbp+0x2f8]
        mov     rax, [rbp+0x2b8]
        add     rax, [r15+0x108]
        sub     rax, [rbp+0x618]
        sub     rax, [rbp+0x3d8]
        imul    rbx, [rbp+0x468], -24
        add     rax, rbx
        sub     rax, [rbp+0x108]
        sub     rax, [rbp+0x300]
        mov     rcx, [rbp+0x2c0]
        add     rcx, [r15+0x108]
        sub     rcx, [rbp+0x620]
        sub     rcx, [rbp+0x3e0]
        imul    rbx, [rbp+0x470], -24
        add     rcx, rbx
        sub     rcx, [rbp+0x110]
        sub     rcx, [rbp+0x308]
        mov     rdi, [rbp+0x2c8]
        add     rdi, [r15+0x110]
        sub     rdi, [rbp+0x628]
        sub     rdi, [rbp+0x3e8]
        imul    rbx, [rbp+0x478], -24
        add     rdi, rbx
        sub     rdi, [rbp+0x118]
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
        mov     r9, [rbp+0x290]
        mov     r10, [rbp+0x298]
        mov     r11, [rbp+0x2a0]
        mov     r12, [rbp+0x2a8]
        mov     r13, [rbp+0x2b0]
        mov     rax, [rbp+0x2b8]
        mov     rbx, [rbp+0x2c0]
        mov     rdx, [rbp+0x2c8]
        mov     rcx, r8
        and     rcx, 1
        shl     rcx, 56
        shr     r8, 1
        mov     rsi, r9
        and     rsi, 1
        shl     rsi, 57
        add     r8, rsi
        shr     r9, 1
        mov     rsi, r10
        and     rsi, 1
        shl     rsi, 57
        add     r9, rsi
        shr     r10, 1
        mov     rsi, r11
        and     rsi, 1
        shl     rsi, 57
        add     r10, rsi
        shr     r11, 1
        mov     rsi, r12
        and     rsi, 1
        shl     rsi, 57
        add     r11, rsi
        shr     r12, 1
        mov     rsi, r13
        and     rsi, 1
        shl     rsi, 57
        add     r12, rsi
        shr     r13, 1
        mov     rsi, rax
        and     rsi, 1
        shl     rsi, 57
        add     r13, rsi
        shr     rax, 1
        mov     rsi, rbx
        and     rsi, 1
        shl     rsi, 57
        add     rax, rsi
        shr     rbx, 1
        mov     rsi, rdx
        and     rsi, 1
        shl     rsi, 57
        add     rbx, rsi
        shr     rdx, 1
        add     rdx, rcx
        mov     [rbp], r8
        mov     [rbp+0x8], r9
        mov     [rbp+0x10], r10
        mov     [rbp+0x18], r11
        mov     [rbp+0x20], r12
        mov     [rbp+0x28], r13
        mov     [rbp+0x30], rax
        mov     [rbp+0x38], rbx
        mov     [rbp+0x40], rdx
        lea     rdi, [rbp+0x48]
        lea     rsi, [rbp]
        CFI_CALL(Lp521_jscalarmul_ksqr)
        lea     rdi, [rbp+0x90]
        lea     rsi, [rbp+0x5e8]
        lea     rcx, [rbp+0xd8]
        CFI_CALL(Lp521_jscalarmul_kmul)
        imul    r8, [rbp+0x90], 6
        add     r8, [r15+0x28]
        sub     r8, [rbp+0x48]
        sub     r8, [rbp+0x48]
        imul    r9, [rbp+0x98], 6
        add     r9, [r15+0x28]
        sub     r9, [rbp+0x50]
        sub     r9, [rbp+0x50]
        imul    r10, [rbp+0xa0], 6
        add     r10, [r15+0x28]
        sub     r10, [rbp+0x58]
        sub     r10, [rbp+0x58]
        imul    r11, [rbp+0xa8], 6
        add     r11, [r15+0x28]
        sub     r11, [rbp+0x60]
        sub     r11, [rbp+0x60]
        imul    r12, [rbp+0xb0], 6
        add     r12, [r15+0x28]
        sub     r12, [rbp+0x68]
        sub     r12, [rbp+0x68]
        imul    r13, [rbp+0xb8], 6
        add     r13, [r15+0x28]
        sub     r13, [rbp+0x70]
        sub     r13, [rbp+0x70]
        imul    rax, [rbp+0xc0], 6
        add     rax, [r15+0x28]
        sub     rax, [rbp+0x78]
        sub     rax, [rbp+0x78]
        imul    rcx, [rbp+0xc8], 6
        add     rcx, [r15+0x28]
        sub     rcx, [rbp+0x80]
        sub     rcx, [rbp+0x80]
        imul    rdi, [rbp+0xd0], 6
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
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_add)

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
