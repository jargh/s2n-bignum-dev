// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double scalar multiplication for P-521, variable time, scalar * point +
// bscalar * G for the standard generator G
// Inputs scalar[9], point[27], bscalar[9]; output res[27]
//
// extern void p521_jscalarmuldouble_VARIABLE_TIME
//   (uint64_t res[static 27],
//    const uint64_t scalar[static 9],
//    const uint64_t point[static 27],
//    const uint64_t bscalar[static 9]);
//
// Input and output points are assumed to be in Jacobian form, as for
// p521_jscalarmul: each point argument is a triple (x,y,z) representing
// the affine point (x/z^2,y/z^3) when z is nonzero or the point at infinity
// (group identity) if z = 0. The coordinates of the input point are
// assumed to be fully reduced modulo p_521.
//
// Given scalar = n, point = P and bscalar = m, with P assumed to be on the
// NIST elliptic curve P-521, returns a representation of n * P + m * G,
// where G is the standard generator. The scalars can be any 576-bit numbers
// (they are reduced modulo n_521 first). If the result is the point at
// infinity, the output is guaranteed to represent it, i.e. to have its z
// coordinate zero.
//
// The method is one doubling chain shared by the two scalars, in the slope
// coordinates of p521_jscalarmul and with its local routines, of which this
// code contains a byte-identical copy (internal radix 2^58 field
// arithmetic: integer kernels for the table, the start and the end, hybrid
// MULX / AVX2 kernels for the chain):
//
//  - The scalars are reduced to k = n MOD n_521 and l = m MOD n_521; n'
//    is the odd one of k and n_521 - k and m' the even one of l and
//    n_521 - l. Both are recoded in wNAF form, n' with width 7 and m' with
//    width 10: 522 signed digits each, zero or odd with |d| < 64 and
//    |d| < 512 respectively. The digit at position i is multiplied by
//    (-1)^i, and negated if n_521 - k (respectively n_521 - l) was chosen.
//    So position 0 always has a digit of n' and never one of m'.
//
//  - The table of the 32 odd multiples P, 3P, ..., 63P at one common
//    scale F (each entry (X,Y) with X = x * F^2 and Y = y * F^3 for the
//    affine (x,y) of the point) is computed by the table routine of
//    p521_jscalarmul. The multiples G, 3G, ..., 511G are a static table of
//    affine points, and an entry (x,y) is used at the scale F as
//    (x * F^2,+/-y * F^3), by two multiplications.
//
//  - From the top position with a digit down to position 0, the
//    accumulator (in the slope coordinates of p521_jscalarmul: a Jacobian
//    point at the scale F) is doubled with negation (Q -> -2Q) at a
//    position without digits, and at a position with a digit the entry is
//    added to the doubled point (Q -> -2Q + T) by the merged doubling and
//    addition of p521_jscalarmul; when both scalars have a digit there,
//    the entry of the digit of m' is then added without a doubling. The
//    factors (-1)^i of the digits make up for the negations, so the end
//    needs no correction.
//
//  - As in the windows of p521_jscalarmul, the chain keeps the accumulator
//    and the entries in a vector form (limb i + 3 l of an element in lane
//    l of the 256-bit vector i, i, l = 0, 1, 2), and its doublings and
//    merged additions are the hybrid routines of p521_jscalarmul: the word
//    products by MULX, the Karatsuba recombination, the linear terms and
//    the carries by AVX2. The second addition at a position with both
//    digits uses the integer form: Y, Z and X are converted back, and the
//    new state to the vector form again.
//
//  - An addition is exceptional when the two points are equal or opposite,
//    and then the z coordinate of its result is zero, and so is every later
//    one. That case (tested once, at the end), the input point at infinity
//    and the case of the top position 0 are handed to a byte-identical copy
//    of the implementation of this function before the chain (checked mixed
//    additions of affine table entries to a Jacobian accumulator), which
//    computes the result from the original inputs. It is entered by a jump
//    after the frame of this code has been released, so the stack use is
//    the larger of the two rather than their sum. The table object holds the
//    previous version's table (32 entries) and then the 256 radix-2^58
//    entries of this one.
//
// This function is NOT constant-time: its run time and its memory access
// pattern depend on all the inputs. It is intended for public data only,
// as in ECDSA signature verification.
//
// This version uses the BMI2 instruction set extensions (MULX, BZHI), AVX2
// (the vector parts of the field arithmetic of the chain) and ADX (ADCX and
// ADOX, in the copy of the implementation before the chain). It uses no
// vector multiplications.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar, RDX = point, RCX = bscalar
// Microsoft x64 ABI:   RCX = res, RDX = scalar, R8 = point, R9 = bscalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"


        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME)
        .text
        .balign 64

// The stack frame (offsets from rbp = rsp after the allocation). Below
// 15424 it is the frame of p521_jscalarmul, which its routines address:
// the state (nu, m, Un, k, Y, Z) at 0 (6 x 72 bytes), the entry (x, y) at
// 432, the pool of temporaries at 576 (14 x 72 bytes; the scalars and their
// complements at 576 .. 792 and 1080 .. 1296 at first, the Jacobian X of
// an addition at 1512), the kernel scratch at 1584, the constants at 1904,
// F and F^2 at 2416 and 2488, z * F at 2632 and the table of P at 3712
// (144 bytes an entry; at first the input point in radix 2^58 in its
// last entries, and the input point mod p_521 in saturated form in the
// pool at 864), all in the integer form; then the 6784 bytes of the vector
// form (the state, the entry, X, temporaries, the constants of the hybrid
// kernels) at hb = (rbp + 8576 + 63) AND -64. Then this code's: the
// argument pointers at 15424, the digit position at 15456, a saved digit
// at 15472, the G entry and F^3 or -F^3 pointers at 15480 and 15488 (15464,
// 15496 and 15504 unused), F^3 and 2p - F^3 at 15512 and 15584, z mod p_521
// at 15656, and the digits (522 dwords) at 15744: 17856 bytes in all.

S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME):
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
        mov     rcx, r9
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_standard)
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

S2N_BN_SIZE_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_standard)

// The standard ABI code at 4 mod 64 as in the standard version (after its
// endbr64), so that the 64-byte alignment of its local routines, and hence
// all its code, are the same.

        .balign 64
        .byte   0x0f, 0x1f, 0x40, 0x00
Lp521_jscalarmuldouble_VARIABLE_TIME_standard:
        CFI_START
#endif

// Real start of the standard ABI code.

        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)

        CFI_DEC_RSP(17856)
        mov     rbp, rsp
        mov     r14, 58
        lea     r15, [rbp+2032]

// The constants of the integer field routines (addressed as [r15 - 128 + 8 i])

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

// Save the arguments (for the fallback and the result); k = scalar mod n_521
// and l = bscalar mod n_521

        mov     [rbp+15424], rdi
        mov     [rbp+15432], rsi
        mov     [rbp+15440], rdx
        mov     [rbp+15448], rcx
        lea     rdi, [rbp+576]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_mod_n521_9)
        lea     rdi, [rbp+1080]
        mov     rsi, [rbp+15448]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_mod_n521_9)

// n' = the odd one of k and n_521 - k (flip mask r8 = -1 iff n' = n_521 - k)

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
        mov     [rbp+784], rax
        mov     r8, rcx

// m' = the even one of l and n_521 - l (flip mask r9 = -1 iff m' = n_521 - l)

        mov     rax, 0xbb6fb71e91386409
        sub     rax, [rbp+1080]
        mov     [rbp+1152], rax
        mov     rax, 0x3bb5c9b8899c47ae
        sbb     rax, [rbp+1088]
        mov     [rbp+1160], rax
        mov     rax, 0x7fcc0148f709a5d0
        sbb     rax, [rbp+1096]
        mov     [rbp+1168], rax
        mov     rax, 0x51868783bf2f966b
        sbb     rax, [rbp+1104]
        mov     [rbp+1176], rax
        mov     rax, 0xfffffffffffffffa
        sbb     rax, [rbp+1112]
        mov     [rbp+1184], rax
        mov     rax, 0xffffffffffffffff
        sbb     rax, [rbp+1120]
        mov     [rbp+1192], rax
        mov     rax, 0xffffffffffffffff
        sbb     rax, [rbp+1128]
        mov     [rbp+1200], rax
        mov     rax, 0xffffffffffffffff
        sbb     rax, [rbp+1136]
        mov     [rbp+1208], rax
        mov     rax, 0x1ff
        sbb     rax, [rbp+1144]
        mov     [rbp+1216], rax
        mov     rcx, [rbp+1080]
        and     rcx, 1
        neg     rcx
        mov     rax, [rbp+1080]
        test    rcx, rcx
        cmovnz  rax, [rbp+1152]
        mov     [rbp+1224], rax
        mov     rax, [rbp+1088]
        test    rcx, rcx
        cmovnz  rax, [rbp+1160]
        mov     [rbp+1232], rax
        mov     rax, [rbp+1096]
        test    rcx, rcx
        cmovnz  rax, [rbp+1168]
        mov     [rbp+1240], rax
        mov     rax, [rbp+1104]
        test    rcx, rcx
        cmovnz  rax, [rbp+1176]
        mov     [rbp+1248], rax
        mov     rax, [rbp+1112]
        test    rcx, rcx
        cmovnz  rax, [rbp+1184]
        mov     [rbp+1256], rax
        mov     rax, [rbp+1120]
        test    rcx, rcx
        cmovnz  rax, [rbp+1192]
        mov     [rbp+1264], rax
        mov     rax, [rbp+1128]
        test    rcx, rcx
        cmovnz  rax, [rbp+1200]
        mov     [rbp+1272], rax
        mov     rax, [rbp+1136]
        test    rcx, rcx
        cmovnz  rax, [rbp+1208]
        mov     [rbp+1280], rax
        mov     rax, [rbp+1144]
        test    rcx, rcx
        cmovnz  rax, [rbp+1216]
        mov     [rbp+1288], rax
        mov     r9, rcx

// The digits: position i has the dword of the 16-bit signed digits of n'
// (width 7) and m' (width 10) times (-1)^i, negated by the flips

        lea     rdi, [rbp+15744]
        lea     rsi, [rbp+720]
        lea     rdx, [rbp+1224]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_recode)

// The input point mod p_521; if it is the point at infinity, use the fallback;
// otherwise its coordinates in radix 2^58

        lea     rdi, [rbp+864]
        mov     rsi, [rbp+15440]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_mod_p521_9)
        lea     rdi, [rbp+936]
        mov     rsi, [rbp+15440]
        add     rsi, 72
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_mod_p521_9)
        lea     rdi, [rbp+1008]
        mov     rsi, [rbp+15440]
        add     rsi, 144
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_mod_p521_9)
        mov     rax, [rbp+1008]
        or      rax, [rbp+1016]
        or      rax, [rbp+1024]
        or      rax, [rbp+1032]
        or      rax, [rbp+1040]
        or      rax, [rbp+1048]
        or      rax, [rbp+1056]
        or      rax, [rbp+1064]
        or      rax, [rbp+1072]
        jz      Lp521_jscalarmuldouble_VARIABLE_TIME_fallback
        lea     rdi, [rbp+7888]
        lea     rsi, [rbp+864]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fromsat)
        lea     rdi, [rbp+7960]
        lea     rsi, [rbp+936]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fromsat)
        lea     rdi, [rbp+7024]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fromsat)

// The table of P, 3P, ..., 63P at the common scale F (and F, F^2), then
// F^3 = F^2 * F and 2p - F^3 (limb by limb; F^3 is a kmul output)

        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_table)
        lea     rdi, [rbp+15512]
        lea     rsi, [rbp+2488]
        lea     rcx, [rbp+2416]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        mov     rax, [r15+16]
        sub     rax, [rbp+15512]
        mov     [rbp+15584], rax
        mov     rax, [r15+16]
        sub     rax, [rbp+15520]
        mov     [rbp+15592], rax
        mov     rax, [r15+16]
        sub     rax, [rbp+15528]
        mov     [rbp+15600], rax
        mov     rax, [r15+16]
        sub     rax, [rbp+15536]
        mov     [rbp+15608], rax
        mov     rax, [r15+16]
        sub     rax, [rbp+15544]
        mov     [rbp+15616], rax
        mov     rax, [r15+16]
        sub     rax, [rbp+15552]
        mov     [rbp+15624], rax
        mov     rax, [r15+16]
        sub     rax, [rbp+15560]
        mov     [rbp+15632], rax
        mov     rax, [r15+16]
        sub     rax, [rbp+15568]
        mov     [rbp+15640], rax
        mov     rax, [r15+56]
        sub     rax, [rbp+15576]
        mov     [rbp+15648], rax

// The top position with a nonzero dword (position 0 always has a digit of
// n', which is odd); if it is 0 (n' = 1, m' = 0), use the fallback

        mov     ecx, 521
Lp521_jscalarmuldouble_VARIABLE_TIME_top:
        mov     eax, [rbp+4*rcx+15744]
        test    eax, eax
        jnz     Lp521_jscalarmuldouble_VARIABLE_TIME_found
        sub     ecx, 1
        jmp     Lp521_jscalarmuldouble_VARIABLE_TIME_top
Lp521_jscalarmuldouble_VARIABLE_TIME_found:
        test    ecx, ecx
        jz      Lp521_jscalarmuldouble_VARIABLE_TIME_fallback

// The start at the top position: the state of the entry of its digit, and
// for two digits the Jacobian (x, y, 1) of the P entry plus the G entry
// (integer form); then the constants of the hybrid kernels and the state in
// the vector form of p521_jscalarmul

        mov     [rbp+15456], rcx
        mov     eax, [rbp+4*rcx+15744]
        mov     edx, eax
        sar     edx, 16
        jnz     Lp521_jscalarmuldouble_VARIABLE_TIME_startg
        movsx   eax, ax
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_entp)
        jmp     Lp521_jscalarmuldouble_VARIABLE_TIME_starts
Lp521_jscalarmuldouble_VARIABLE_TIME_startg:
        test    eax, 0xffff
        jnz     Lp521_jscalarmuldouble_VARIABLE_TIME_startb
        mov     eax, edx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_entg)
Lp521_jscalarmuldouble_VARIABLE_TIME_starts:
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_start)
        jmp     Lp521_jscalarmuldouble_VARIABLE_TIME_enter
Lp521_jscalarmuldouble_VARIABLE_TIME_startb:
        mov     [rbp+15472], rdx
        movsx   eax, ax
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_entp)
        mov     rax, [rbp+432]
        mov     [rbp+1512], rax
        mov     rax, [rbp+440]
        mov     [rbp+1520], rax
        mov     rax, [rbp+448]
        mov     [rbp+1528], rax
        mov     rax, [rbp+456]
        mov     [rbp+1536], rax
        mov     rax, [rbp+464]
        mov     [rbp+1544], rax
        mov     rax, [rbp+472]
        mov     [rbp+1552], rax
        mov     rax, [rbp+480]
        mov     [rbp+1560], rax
        mov     rax, [rbp+488]
        mov     [rbp+1568], rax
        mov     rax, [rbp+496]
        mov     [rbp+1576], rax
        mov     rax, [rbp+504]
        mov     [rbp+288], rax
        mov     rax, [rbp+512]
        mov     [rbp+296], rax
        mov     rax, [rbp+520]
        mov     [rbp+304], rax
        mov     rax, [rbp+528]
        mov     [rbp+312], rax
        mov     rax, [rbp+536]
        mov     [rbp+320], rax
        mov     rax, [rbp+544]
        mov     [rbp+328], rax
        mov     rax, [rbp+552]
        mov     [rbp+336], rax
        mov     rax, [rbp+560]
        mov     [rbp+344], rax
        mov     rax, [rbp+568]
        mov     [rbp+352], rax
        mov     qword ptr [rbp+360], 1
        mov     qword ptr [rbp+368], 0
        mov     qword ptr [rbp+376], 0
        mov     qword ptr [rbp+384], 0
        mov     qword ptr [rbp+392], 0
        mov     qword ptr [rbp+400], 0
        mov     qword ptr [rbp+408], 0
        mov     qword ptr [rbp+416], 0
        mov     qword ptr [rbp+424], 0
        mov     rax, [rbp+15472]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_entg)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_j2s)
Lp521_jscalarmuldouble_VARIABLE_TIME_enter:
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_hstart)

// The chain runs with the stack pointer 16 bytes lower, so that the hybrid
// routines (and entp and entg) are called at the depth at which the window
// routine of p521_jscalarmul calls them, for which their proofs are stated

        CFI_DEC_RSP(16)
        jmp     Lp521_jscalarmuldouble_VARIABLE_TIME_loop

// The chain over the positions below the top: a position without digits
// doubles (Q -> -2Q), a position with one digit adds its entry T to the
// doubled point (Q -> -2Q + T) and a position with both digits adds the G
// entry after that, without a doubling (in the integer form: Y, Z and X
// back from the vector form, then j2s, then the state to the vector form
// again). An exceptional addition (the two points equal or opposite) gives
// z = 0, which every later operation keeps.

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_loop:
        mov     rcx, [rbp+15456]
        test    rcx, rcx
        jz      Lp521_jscalarmuldouble_VARIABLE_TIME_done
        sub     rcx, 1
        mov     [rbp+15456], rcx
        mov     eax, [rbp+4*rcx+15744]
        test    eax, eax
        jnz     Lp521_jscalarmuldouble_VARIABLE_TIME_pos
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_hdbl)
        jmp     Lp521_jscalarmuldouble_VARIABLE_TIME_loop
Lp521_jscalarmuldouble_VARIABLE_TIME_pos:
        mov     edx, eax
        sar     edx, 16
        jnz     Lp521_jscalarmuldouble_VARIABLE_TIME_gpos
        movsx   eax, ax
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_entp)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_hentry)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_hadd)
        jmp     Lp521_jscalarmuldouble_VARIABLE_TIME_loop
Lp521_jscalarmuldouble_VARIABLE_TIME_gpos:
        test    eax, 0xffff
        jnz     Lp521_jscalarmuldouble_VARIABLE_TIME_both
        mov     eax, edx
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_entg)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_hentry)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_hadd)
        jmp     Lp521_jscalarmuldouble_VARIABLE_TIME_loop
Lp521_jscalarmuldouble_VARIABLE_TIME_both:
        mov     [rbp+15472], rdx
        movsx   eax, ax
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_entp)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_hentry)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_hadd)
        mov     rax, [rbp+15472]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_entg)
        CFI_INC_RSP(16)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_hstout)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_j2s)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_hstart)
        CFI_DEC_RSP(16)
        jmp     Lp521_jscalarmuldouble_VARIABLE_TIME_loop

// The end: Y, Z and X back from the vector form; z = Z * F reduced mod
// p_521; if z = 0, use the fallback; otherwise the result is (X, Y, z)
// reduced mod p_521

Lp521_jscalarmuldouble_VARIABLE_TIME_done:
        CFI_INC_RSP(16)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_hstout)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_end)
        lea     rdi, [rbp+15656]
        lea     rsi, [rbp+2632]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_tosat)
        lea     rdi, [rbp+15656]
        mov     rsi, rdi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_mod_p521_9)
        mov     rax, [rbp+15656]
        or      rax, [rbp+15664]
        or      rax, [rbp+15672]
        or      rax, [rbp+15680]
        or      rax, [rbp+15688]
        or      rax, [rbp+15696]
        or      rax, [rbp+15704]
        or      rax, [rbp+15712]
        or      rax, [rbp+15720]
        jz      Lp521_jscalarmuldouble_VARIABLE_TIME_fallback
        mov     rdi, [rbp+15424]
        lea     rsi, [rbp+1512]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_tosat)
        mov     rdi, [rbp+15424]
        mov     rsi, rdi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_mod_p521_9)
        mov     rdi, [rbp+15424]
        add     rdi, 72
        lea     rsi, [rbp+288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_tosat)
        mov     rdi, [rbp+15424]
        add     rdi, 72
        mov     rsi, rdi
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_mod_p521_9)
        mov     rdi, [rbp+15424]
        mov     rax, [rbp+15656]
        mov     [rdi+144], rax
        mov     rax, [rbp+15664]
        mov     [rdi+152], rax
        mov     rax, [rbp+15672]
        mov     [rdi+160], rax
        mov     rax, [rbp+15680]
        mov     [rdi+168], rax
        mov     rax, [rbp+15688]
        mov     [rdi+176], rax
        mov     rax, [rbp+15696]
        mov     [rdi+184], rax
        mov     rax, [rbp+15704]
        mov     [rdi+192], rax
        mov     rax, [rbp+15712]
        mov     [rdi+200], rax
        mov     rax, [rbp+15720]
        mov     [rdi+208], rax

// Restore stack and registers and return

        CFI_INC_RSP(17856)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

// The fallback: release this frame, restore the registers and the arguments
// and jump to the copy of the previous version of this function, which
// returns to the caller. This exit is outside the CFI region of the code
// above, since it is entered with the frame still allocated.

Lp521_jscalarmuldouble_VARIABLE_TIME_fallback:
        mov     rdi, [rbp+15424]
        mov     rsi, [rbp+15432]
        mov     rdx, [rbp+15440]
        mov     rcx, [rbp+15448]
        add     rsp, 17856
        pop     r15
        pop     r14
        pop     r13
        pop     r12
        pop     rbp
        pop     rbx
        jmp     Lp521_jscalarmuldouble_VARIABLE_TIME_fb

#if WINDOWS_ABI
S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME)
#endif

// ----------------------------------------------------------------------------
// A byte-identical copy of the local routines of p521_jscalarmul (from
// its routine "window" to the end of its code), of which the code above
// and the routines after it call hdbl, hadd, hentry, hstart, hstout,
// kmul, end, start, table, fromsat, tosat and the copies of
// bignum_mod_n521_9_alt and bignum_mod_p521_9.
// ----------------------------------------------------------------------------

// ****************************************************************************
// Local routine: one window: five doublings, the entry (V5J pick
// and its conversion to H-form), the merged doubling and
// addition.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_window)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_window:
        CFI_START
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_hdbl)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_hdbl)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_hdbl)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_hdbl)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_hdbl)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_pick)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_hentry)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_hadd)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_window)

// ****************************************************************************
// Local routine: the windows of digits [rbp + 8520] down to the next multiple
// of 8 (the digit counter ends one below it).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_windows)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_windows:
        CFI_START
Lp521_jscalarmuldouble_VARIABLE_TIME_windows_loop:
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_window)
        sub     qword ptr [rbp+8520], 1
        mov     rax, [rbp+8520]
        not     rax
        test    rax, 7
        jnz     Lp521_jscalarmuldouble_VARIABLE_TIME_windows_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_windows)

// ****************************************************************************
// Local routine: the entry of the digit [rbp + 8520]: its looked-up entry
// copied to rbp + 432, y negated as 2p - y if the digit is negative.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_pick)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_pick:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_pick)

// ****************************************************************************
// Local routine: 8 constant-time table lookups: the entries selected by the
// 8 index bytes at rsi, to rbp + 2560 + 144 l. For each dword position q and
// group g, vpermd selects dword q of the entries (i AND 7) of the plane, and
// the mask of the lanes with i >> 3 = g keeps those of group g.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_sel)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_sel:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_sel)

// ****************************************************************************
// Local routine: the doubling of the chain state (nu, m, Un, k, Y, Z) in H-form
// (at hb + 0, 6 x 96 bytes): the state of Q to the state of -2Q, 3M + 4S, hybrid
// kernels (word products by MULX, sums and carries by AVX2), woven.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_hdbl)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_hdbl:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_hdbl)

// ****************************************************************************
// Local routine: the merged doubling and addition in H-form: R = -2Q from the state
// of Q, then R + T for the affine entry T = (x, y) at hb + 576, the state of R + T
// (12M + 7S, one halving) and its x at hb + 768; hybrid kernels, woven.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_hadd)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_hadd:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_hadd)

// ****************************************************************************
// Local routine: the picked entry (x, y) (V5J slots) to H-form at hb + 576, one
// carry pass.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_hentry)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_hentry:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_hentry)

// ****************************************************************************
// Local routine: field multiplication z = a * x mod p_521 in radix 2^58
// (Toeplitz 3-way split, 54 word products, MULX). Arguments: rdi = z,
// rsi = a, rcx = x; the 40-word scratch at rbp + 1584.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_kmul:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)

// ****************************************************************************
// Local routine: field squaring z = a^2 mod p_521 in radix 2^58 (45 word
// products, MULX). Arguments: rdi = z, rsi = a; scratch at rbp + 1584.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)

// ****************************************************************************
// Local routine: z = a + b with one parallel carry step. Arguments:
// rdi = z, rsi = a, rdx = b.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_ladd)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_ladd:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_ladd)

// ****************************************************************************
// Local routine: z = a - b + 2p (in limb form) with one parallel carry
// step. Arguments: rdi = z, rsi = a, rdx = b.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_lsub:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)

// ****************************************************************************
// Local routine: copy 9 words from rsi to rdi.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_copy9:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)

// ****************************************************************************
// Local routine: z = Z * F into rbp + 2632.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_end)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_end:
        CFI_START
        lea     rdi, [rbp+0xa48]
        lea     rsi, [rbp+0x168]
        lea     rcx, [rbp+0x970]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_end)

// ****************************************************************************
// Local routine: the chain state of the entry (x, y) at rbp + 432 as
// the Jacobian (4x, 8y, 2) (c = F^2 at rbp + 2488).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_start)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_start:
        CFI_START
        lea     rdi, [rbp+0x240]
        lea     rsi, [rbp+0x1b0]
        lea     rdx, [rbp+0x9b8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x1b0]
        lea     rdx, [rbp+0x9b8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ladd)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x240]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x240]
        lea     rsi, [rbp+0x1f8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_start)

// ****************************************************************************
// Local routine: the main part of the table (P, 3P, 5P, 7P at the common
// scale F, the inputs of the 14 levels, F and F^2) from the input point
// in radix 2^58 at rbp + 7888, + 7960, + 7024.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_tmain)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_tmain:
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x1ed0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x318]
        lea     rsi, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x318]
        lea     rsi, [rbp+0x1ed0]
        lea     rcx, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x360]
        lea     rsi, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x3f0]
        lea     rsi, [rbp+0x2d0]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x240]
        lea     rcx, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x240]
        lea     rsi, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x360]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x318]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x3a8]
        lea     rdx, [rbp+0x3f0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x318]
        lea     rsi, [rbp+0x360]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x3f0]
        lea     rsi, [rbp+0x240]
        lea     rcx, [rbp+0x318]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x240]
        lea     rsi, [rbp+0x318]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x480]
        lea     rsi, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x510]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x4c8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x510]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x4c8]
        lea     rdx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ladd)
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x510]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x558]
        lea     rsi, [rbp+0x480]
        lea     rcx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x4c8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x558]
        lea     rsi, [rbp+0x4c8]
        lea     rcx, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x5e8]
        lea     rsi, [rbp+0x4c8]
        lea     rcx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x5e8]
        lea     rsi, [rbp+0x5e8]
        lea     rdx, [rbp+0x5a0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ladd)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x4c8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x4c8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x1150]
        lea     rsi, [rbp+0x5e8]
        lea     rcx, [rbp+0x1108]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x1108]
        lea     rsi, [rbp+0x5e8]
        lea     rcx, [rbp+0x1150]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1108]
        lea     rsi, [rbp+0x1108]
        lea     rdx, [rbp+0x1198]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ladd)
        lea     rdi, [rbp+0x5e8]
        lea     rsi, [rbp+0x1150]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x1198]
        lea     rsi, [rbp+0x4c8]
        lea     rcx, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x1228]
        lea     rsi, [rbp+0x1108]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x1390]
        lea     rsi, [rbp+0x1108]
        lea     rcx, [rbp+0x1348]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1348]
        lea     rsi, [rbp+0x2d0]
        lea     rcx, [rbp+0x318]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x288]
        lea     rcx, [rbp+0x1108]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x5e8]
        lea     rcx, [rbp+0x1150]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x318]
        lea     rsi, [rbp+0x5a0]
        lea     rcx, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x510]
        lea     rcx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x480]
        lea     rdx, [rbp+0x1348]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x5e8]
        lea     rsi, [rbp+0x1228]
        lea     rdx, [rbp+0x318]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x1108]
        lea     rsi, [rbp+0x5a0]
        lea     rcx, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x1108]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1150]
        lea     rsi, [rbp+0x288]
        lea     rcx, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x360]
        lea     rsi, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x1390]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x1390]
        lea     rsi, [rbp+0x5a0]
        lea     rcx, [rbp+0x360]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x1150]
        lea     rcx, [rbp+0x438]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1150]
        lea     rsi, [rbp+0x13d8]
        lea     rcx, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x5e8]
        lea     rsi, [rbp+0x1150]
        lea     rcx, [rbp+0x1b70]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x480]
        lea     rsi, [rbp+0x1348]
        lea     rcx, [rbp+0x360]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1fa8]
        lea     rsi, [rbp+0x2d0]
        lea     rcx, [rbp+0x1390]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1348]
        lea     rsi, [rbp+0x3f0]
        lea     rcx, [rbp+0x360]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x2038]
        lea     rsi, [rbp+0x1390]
        lea     rcx, [rbp+0x1150]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x360]
        lea     rsi, [rbp+0x318]
        lea     rcx, [rbp+0x438]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x12b8]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x5a0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x318]
        lea     rsi, [rbp+0x1198]
        lea     rcx, [rbp+0x438]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1738]
        lea     rsi, [rbp+0x4c8]
        lea     rcx, [rbp+0x5a0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x3f0]
        lea     rsi, [rbp+0x1228]
        lea     rcx, [rbp+0x438]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x19c0]
        lea     rsi, [rbp+0x558]
        lea     rcx, [rbp+0x5a0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x510]
        lea     rdx, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x510]
        lea     rdx, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ladd)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x1108]
        lea     rcx, [rbp+0x438]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x1108]
        lea     rcx, [rbp+0x4c8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x240]
        lea     rdx, [rbp+0x480]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ladd)
        lea     rdi, [rbp+0x240]
        lea     rsi, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x240]
        lea     rsi, [rbp+0x240]
        lea     rdx, [rbp+0x4c8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x510]
        lea     rsi, [rbp+0x438]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x510]
        lea     rsi, [rbp+0x510]
        lea     rdx, [rbp+0x4c8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x480]
        lea     rdx, [rbp+0x240]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x480]
        lea     rdx, [rbp+0x510]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x1df8]
        lea     rsi, [rbp+0x2d0]
        lea     rcx, [rbp+0x4c8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1df8]
        lea     rsi, [rbp+0x1df8]
        lea     rdx, [rbp+0x1fa8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x1d68]
        lea     rsi, [rbp+0x438]
        lea     rcx, [rbp+0x5a0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1d68]
        lea     rsi, [rbp+0x1d68]
        lea     rdx, [rbp+0x1fa8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ladd)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x558]
        lea     rdx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x558]
        lea     rdx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ladd)
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x2d0]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x438]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x3f0]
        lea     rdx, [rbp+0x360]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ladd)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x438]
        lea     rdx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x4c8]
        lea     rdx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x360]
        lea     rdx, [rbp+0x438]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x558]
        lea     rsi, [rbp+0x360]
        lea     rdx, [rbp+0x4c8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x1e40]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1e40]
        lea     rsi, [rbp+0x1e40]
        lea     rdx, [rbp+0x12b8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x1978]
        lea     rsi, [rbp+0x2d0]
        lea     rcx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1978]
        lea     rsi, [rbp+0x1978]
        lea     rdx, [rbp+0x12b8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ladd)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x318]
        lea     rdx, [rbp+0x480]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x318]
        lea     rdx, [rbp+0x1348]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x318]
        lea     rdx, [rbp+0x510]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x558]
        lea     rsi, [rbp+0x318]
        lea     rdx, [rbp+0x240]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x3f0]
        lea     rdx, [rbp+0x480]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x1108]
        lea     rsi, [rbp+0x3f0]
        lea     rdx, [rbp+0x1348]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x1150]
        lea     rsi, [rbp+0x3f0]
        lea     rdx, [rbp+0x510]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x1198]
        lea     rsi, [rbp+0x3f0]
        lea     rdx, [rbp+0x240]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x1228]
        lea     rsi, [rbp+0x360]
        lea     rdx, [rbp+0x480]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x1390]
        lea     rsi, [rbp+0x360]
        lea     rdx, [rbp+0x1348]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x13d8]
        lea     rsi, [rbp+0x4c8]
        lea     rdx, [rbp+0x480]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x1420]
        lea     rsi, [rbp+0x4c8]
        lea     rdx, [rbp+0x1348]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x1468]
        lea     rsi, [rbp+0x438]
        lea     rdx, [rbp+0x480]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x14b0]
        lea     rsi, [rbp+0x438]
        lea     rdx, [rbp+0x1348]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1618]
        lea     rsi, [rbp+0x1588]
        lea     rcx, [rbp+0x1468]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x16a8]
        lea     rsi, [rbp+0x14b0]
        lea     rcx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x17c8]
        lea     rsi, [rbp+0x1618]
        lea     rcx, [rbp+0x1420]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1810]
        lea     rsi, [rbp+0x16a8]
        lea     rcx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1858]
        lea     rsi, [rbp+0x17c8]
        lea     rcx, [rbp+0x13d8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x18e8]
        lea     rsi, [rbp+0x1810]
        lea     rcx, [rbp+0x5a0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1a50]
        lea     rsi, [rbp+0x1858]
        lea     rcx, [rbp+0x1390]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1a98]
        lea     rsi, [rbp+0x18e8]
        lea     rcx, [rbp+0x1108]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1ae0]
        lea     rsi, [rbp+0x1a50]
        lea     rcx, [rbp+0x1228]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1b28]
        lea     rsi, [rbp+0x1a98]
        lea     rcx, [rbp+0x1150]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1b70]
        lea     rsi, [rbp+0x1ae0]
        lea     rcx, [rbp+0x1198]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1bb8]
        lea     rsi, [rbp+0x1b28]
        lea     rcx, [rbp+0x1198]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1198]
        lea     rsi, [rbp+0x1b70]
        lea     rcx, [rbp+0x1150]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1150]
        lea     rsi, [rbp+0x1bb8]
        lea     rcx, [rbp+0x1228]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1228]
        lea     rsi, [rbp+0x1198]
        lea     rcx, [rbp+0x1108]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1108]
        lea     rsi, [rbp+0x1150]
        lea     rcx, [rbp+0x1390]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1390]
        lea     rsi, [rbp+0x1228]
        lea     rcx, [rbp+0x5a0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x1108]
        lea     rcx, [rbp+0x13d8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x13d8]
        lea     rsi, [rbp+0x1390]
        lea     rcx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x558]
        lea     rsi, [rbp+0x5a0]
        lea     rcx, [rbp+0x1420]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1420]
        lea     rsi, [rbp+0x13d8]
        lea     rcx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x558]
        lea     rcx, [rbp+0x1468]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1468]
        lea     rsi, [rbp+0x1420]
        lea     rcx, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x1468]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x970]
        lea     rsi, [rbp+0x5e8]
        lea     rcx, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x2d0]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x15d0]
        lea     rsi, [rbp+0x1420]
        lea     rcx, [rbp+0x14f8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1660]
        lea     rsi, [rbp+0x14b0]
        lea     rcx, [rbp+0x13d8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x16f0]
        lea     rsi, [rbp+0x16a8]
        lea     rcx, [rbp+0x1390]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1c00]
        lea     rsi, [rbp+0x1810]
        lea     rcx, [rbp+0x1228]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1c90]
        lea     rsi, [rbp+0x18e8]
        lea     rcx, [rbp+0x1198]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1d20]
        lea     rsi, [rbp+0x1a98]
        lea     rcx, [rbp+0x1b70]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1db0]
        lea     rsi, [rbp+0x1b28]
        lea     rcx, [rbp+0x1ae0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x11e0]
        lea     rsi, [rbp+0x1bb8]
        lea     rcx, [rbp+0x1a50]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1270]
        lea     rsi, [rbp+0x1150]
        lea     rcx, [rbp+0x1858]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x18a0]
        lea     rsi, [rbp+0x1108]
        lea     rcx, [rbp+0x17c8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1930]
        lea     rsi, [rbp+0x5a0]
        lea     rcx, [rbp+0x1618]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1f60]
        lea     rsi, [rbp+0x558]
        lea     rcx, [rbp+0x1588]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1300]
        lea     rsi, [rbp+0x318]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1a08]
        lea     rsi, [rbp+0x3f0]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x10c0]
        lea     rsi, [rbp+0x360]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1780]
        lea     rsi, [rbp+0x4c8]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1e88]
        lea     rsi, [rbp+0x438]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0xe80]
        lea     rsi, [rbp+0x480]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0xec8]
        lea     rsi, [rbp+0x1fa8]
        lea     rcx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0xf10]
        lea     rsi, [rbp+0x1348]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0xf58]
        lea     rsi, [rbp+0x2038]
        lea     rcx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0xfa0]
        lea     rsi, [rbp+0x510]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0xfe8]
        lea     rsi, [rbp+0x1d68]
        lea     rcx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1030]
        lea     rsi, [rbp+0x240]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x1078]
        lea     rsi, [rbp+0x1df8]
        lea     rcx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x9b8]
        lea     rsi, [rbp+0x970]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_tmain)

// ****************************************************************************
// Local routine: one level of the table: from xc, vc, xo, yo, vo, l at
// rbp + 576, ... (6 x 72 bytes) the entries C + O and C - O
// (4 x 72 bytes at rbp + 1008).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_level)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_level:
        CFI_START
        lea     rdi, [rbp+0x510]
        lea     rsi, [rbp+0x288]
        lea     rdx, [rbp+0x360]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x558]
        lea     rsi, [rbp+0x288]
        lea     rdx, [rbp+0x360]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ladd)
        lea     rdi, [rbp+0x5a0]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x510]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x510]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x558]
        lea     rsi, [rbp+0x240]
        lea     rdx, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ladd)
        lea     rdi, [rbp+0x3f0]
        lea     rsi, [rbp+0x5a0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x3f0]
        lea     rsi, [rbp+0x3f0]
        lea     rdx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x480]
        lea     rsi, [rbp+0x510]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x480]
        lea     rsi, [rbp+0x480]
        lea     rdx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x558]
        lea     rsi, [rbp+0x2d0]
        lea     rdx, [rbp+0x3f0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x5e8]
        lea     rsi, [rbp+0x2d0]
        lea     rdx, [rbp+0x480]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x5a0]
        lea     rcx, [rbp+0x558]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x438]
        lea     rdx, [rbp+0x318]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x510]
        lea     rcx, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x4c8]
        lea     rsi, [rbp+0x4c8]
        lea     rdx, [rbp+0x318]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ladd)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_level)

// ****************************************************************************
// Local routine: the table of P, 3P, ..., 63P at the common scale F
// (entry j at rbp + 3712 + 144 j: x then y), F and F^2: the main part,
// then the 14 levels (inputs copied to the level slots, outputs copied
// to the entries).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_table)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_table:
        CFI_START
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_tmain)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+4864]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+5944]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3712]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3784]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8104]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+5440]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_level)
        lea     rdi, [rbp+5440]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+5512]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+5296]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+5368]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+4864]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+5944]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3856]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3928]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8248]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+5584]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_level)
        lea     rdi, [rbp+5584]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+5656]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+5152]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+5224]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+4864]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+5944]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+4000]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+4072]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+7528]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+5728]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_level)
        lea     rdi, [rbp+5728]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+5800]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+5008]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+5080]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+4864]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+5944]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+4144]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+4216]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+7672]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+5872]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_level)
        lea     rdi, [rbp+5872]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+5944]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+4864]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+4936]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+6664]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+6592]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3712]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3784]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8104]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+7168]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_level)
        lea     rdi, [rbp+7168]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+7240]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+7024]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+7096]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+6664]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+6592]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3856]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3928]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8248]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+7312]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_level)
        lea     rdi, [rbp+7312]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+7384]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+6880]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+6952]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+6664]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+6592]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+4000]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+4072]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+7528]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+7456]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_level)
        lea     rdi, [rbp+7456]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+7528]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+6736]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+6808]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+6664]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+6592]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+4144]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+4216]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+7672]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+7600]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_level)
        lea     rdi, [rbp+7600]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+7672]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+6592]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+6664]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+4288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+4792]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3712]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3784]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8104]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+4576]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_level)
        lea     rdi, [rbp+4576]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+4648]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+4432]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+4504]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+4288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+4792]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3856]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3928]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8248]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+4720]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_level)
        lea     rdi, [rbp+4720]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+4792]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+4288]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+4360]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+6016]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+6520]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3712]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3784]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8104]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+6304]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_level)
        lea     rdi, [rbp+6304]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+6376]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+6160]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+6232]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+6016]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+6520]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3856]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3928]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8248]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+6448]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_level)
        lea     rdi, [rbp+6448]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+6520]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+6016]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+6088]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+7816]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+7744]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3712]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3784]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8104]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+8032]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_level)
        lea     rdi, [rbp+8032]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+8104]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+7888]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+7960]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+576]
        lea     rsi, [rbp+7816]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+648]
        lea     rsi, [rbp+7744]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+720]
        lea     rsi, [rbp+3856]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+792]
        lea     rsi, [rbp+3928]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+864]
        lea     rsi, [rbp+8248]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+936]
        lea     rsi, [rbp+8176]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_level)
        lea     rdi, [rbp+8176]
        lea     rsi, [rbp+1008]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+8248]
        lea     rsi, [rbp+1080]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+7744]
        lea     rsi, [rbp+1152]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        lea     rdi, [rbp+7816]
        lea     rsi, [rbp+1224]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_copy9)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_table)

// ****************************************************************************
// Local routine: the table to dword planes, group by group.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_planes)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_planes:
        CFI_START
        lea     rsi, [rbp+3712]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_planeg)
        lea     rsi, [rbp+4864]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_planeg)
        lea     rsi, [rbp+6016]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_planeg)
        lea     rsi, [rbp+7168]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_planeg)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_planes)

// ****************************************************************************
// Local routine: the 8 entries (1152 bytes) of a group at rsi to their 36
// dword planes (plane q = dword q of the 8 entries, at rsi + 32 q), through
// the buffer at rbp + 2560.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_planeg)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_planeg:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_planeg)

// ****************************************************************************
// Local routine: the digit bytes (index and sign) from u at rbp + 720.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_digits)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_digits:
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
Lp521_jscalarmuldouble_VARIABLE_TIME_digits_loop:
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
        jne     Lp521_jscalarmuldouble_VARIABLE_TIME_digits_loop
        mov     byte ptr [rbp+8407], 0
        mov     byte ptr [rbp+8503], 0
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_digits)

// ****************************************************************************
// Local routine: saturated (rsi, value < 2^521) to tight radix 2^58 (rdi).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fromsat)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_fromsat:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fromsat)

// ****************************************************************************
// Local routine: radix 2^58 (rsi, limbs < 2^62) to saturated words (rdi),
// value < 2^521 + 2^60 and congruent mod p_521 (to be reduced).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_tosat)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_tosat:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_tosat)

// ****************************************************************************
// Local routine: the constants of the hybrid kernels at hb + CONST, then the
// start state (V5J slots) to H-form at hb + 0, one carry pass.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_hstart)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_hstart:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_hstart)

// ****************************************************************************
// Local routine: Y, Z and X3 in H-form back to V5J slots (plain copies).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_hstout)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_hstout:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_hstout)

// ****************************************************************************
// Local copy of bignum_mod_n521_9_alt
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_mod_n521_9)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_mod_n521_9:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_mod_n521_9)

// ****************************************************************************
// Local copy of bignum_mod_p521_9
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_mod_p521_9)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_mod_p521_9:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_mod_p521_9)

// ****************************************************************************
// Local copy of bignum_optneg_p521
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_optneg)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_optneg:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_optneg)

// ----------------------------------------------------------------------------
// The local routines of this function.
// ----------------------------------------------------------------------------

// ****************************************************************************
// Local routine: the entry of the digit eax of the scalar (odd, |eax| < 64):
// the table entry (|eax| - 1) / 2 at rbp + 3712 + 144 * ((|eax| - 1) / 2)
// copied to rbp + 432 (x, then y), y negated as 2p - y if eax < 0.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_entp)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_entp:
        CFI_START
        mov     edx, eax
        sar     edx, 31
        xor     eax, edx
        sub     eax, edx
        shr     eax, 1
        imul    eax, eax, 144
        lea     rsi, [rbp+rax+3712]
        mov     rax, [rsi]
        mov     [rbp+432], rax
        mov     rax, [rsi+8]
        mov     [rbp+440], rax
        mov     rax, [rsi+16]
        mov     [rbp+448], rax
        mov     rax, [rsi+24]
        mov     [rbp+456], rax
        mov     rax, [rsi+32]
        mov     [rbp+464], rax
        mov     rax, [rsi+40]
        mov     [rbp+472], rax
        mov     rax, [rsi+48]
        mov     [rbp+480], rax
        mov     rax, [rsi+56]
        mov     [rbp+488], rax
        mov     rax, [rsi+64]
        mov     [rbp+496], rax
        mov     rax, [rsi+72]
        mov     rcx, [r15+0x10]
        sub     rcx, rax
        test    edx, edx
        cmovnz  rax, rcx
        mov     [rbp+504], rax
        mov     rax, [rsi+80]
        mov     rcx, [r15+0x10]
        sub     rcx, rax
        test    edx, edx
        cmovnz  rax, rcx
        mov     [rbp+512], rax
        mov     rax, [rsi+88]
        mov     rcx, [r15+0x10]
        sub     rcx, rax
        test    edx, edx
        cmovnz  rax, rcx
        mov     [rbp+520], rax
        mov     rax, [rsi+96]
        mov     rcx, [r15+0x10]
        sub     rcx, rax
        test    edx, edx
        cmovnz  rax, rcx
        mov     [rbp+528], rax
        mov     rax, [rsi+104]
        mov     rcx, [r15+0x10]
        sub     rcx, rax
        test    edx, edx
        cmovnz  rax, rcx
        mov     [rbp+536], rax
        mov     rax, [rsi+112]
        mov     rcx, [r15+0x10]
        sub     rcx, rax
        test    edx, edx
        cmovnz  rax, rcx
        mov     [rbp+544], rax
        mov     rax, [rsi+120]
        mov     rcx, [r15+0x10]
        sub     rcx, rax
        test    edx, edx
        cmovnz  rax, rcx
        mov     [rbp+552], rax
        mov     rax, [rsi+128]
        mov     rcx, [r15+0x10]
        sub     rcx, rax
        test    edx, edx
        cmovnz  rax, rcx
        mov     [rbp+560], rax
        mov     rax, [rsi+136]
        mov     rcx, [r15+0x38]
        sub     rcx, rax
        test    edx, edx
        cmovnz  rax, rcx
        mov     [rbp+568], rax
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_entp)

// ****************************************************************************
// Local routine: the entry of the digit eax of bscalar (odd, |eax| < 512):
// the affine point (x, y) = |eax| * G (entry (|eax| - 1) / 2 of the radix
// 2^58 part of the table) at the scale F, x * F^2 and y * F^3 (with -F^3
// at rbp + 15584 if eax < 0, else F^3 at rbp + 15512; F^2 at rbp + 2488), into
// rbp + 432.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_entg)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_entg:
        CFI_START
        mov     edx, eax
        sar     edx, 31
        xor     eax, edx
        sub     eax, edx
        shr     eax, 1
        imul    eax, eax, 144
        lea     rsi, [rip+S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_table)]
        lea     rsi, [rsi+rax+4608]
        lea     rcx, [rbp+15512]
        lea     rax, [rbp+15584]
        test    edx, edx
        cmovnz  rcx, rax
        mov     [rbp+15480], rsi
        mov     [rbp+15488], rcx
        lea     rdi, [rbp+432]
        lea     rcx, [rbp+2488]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        mov     rsi, [rbp+15480]
        add     rsi, 72
        mov     rcx, [rbp+15488]
        lea     rdi, [rbp+504]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_entg)

// ****************************************************************************
// Local routine: the Jacobian point (X, Y, Z) (at rbp + 1512, + 288, + 360)
// plus the entry (x, y) at rbp + 432 (both at the scale F): the chain state
// (nu, m, Un, k, Y, Z) of the sum (8M + 3S, then the tangent identity, 5
// products and a halving), in the integer form; kernels called.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_j2s)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_j2s:
        CFI_START
        lea     rdi, [rbp+0x240]
        lea     rsi, [rbp+0x168]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x1b0]
        lea     rcx, [rbp+0x240]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x288]
        lea     rdx, [rbp+0x5e8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x1f8]
        lea     rcx, [rbp+0x168]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x318]
        lea     rsi, [rbp+0x2d0]
        lea     rcx, [rbp+0x240]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x318]
        lea     rsi, [rbp+0x318]
        lea     rdx, [rbp+0x120]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x240]
        lea     rsi, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x2d0]
        lea     rsi, [rbp+0x288]
        lea     rcx, [rbp+0x240]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x360]
        lea     rsi, [rbp+0x5e8]
        lea     rcx, [rbp+0x240]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x240]
        lea     rsi, [rbp+0x318]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        mov     r8, [rbp+0x240]
        add     r8, [r15-0x28]
        sub     r8, [rbp+0x2d0]
        sub     r8, [rbp+0x360]
        sub     r8, [rbp+0x360]
        mov     r9, [rbp+0x248]
        add     r9, [r15-0x28]
        sub     r9, [rbp+0x2d8]
        sub     r9, [rbp+0x368]
        sub     r9, [rbp+0x368]
        mov     r10, [rbp+0x250]
        add     r10, [r15-0x28]
        sub     r10, [rbp+0x2e0]
        sub     r10, [rbp+0x370]
        sub     r10, [rbp+0x370]
        mov     r11, [rbp+0x258]
        add     r11, [r15-0x28]
        sub     r11, [rbp+0x2e8]
        sub     r11, [rbp+0x378]
        sub     r11, [rbp+0x378]
        mov     r12, [rbp+0x260]
        add     r12, [r15-0x28]
        sub     r12, [rbp+0x2f0]
        sub     r12, [rbp+0x380]
        sub     r12, [rbp+0x380]
        mov     r13, [rbp+0x268]
        add     r13, [r15-0x28]
        sub     r13, [rbp+0x2f8]
        sub     r13, [rbp+0x388]
        sub     r13, [rbp+0x388]
        mov     rax, [rbp+0x270]
        add     rax, [r15-0x28]
        sub     rax, [rbp+0x300]
        sub     rax, [rbp+0x390]
        sub     rax, [rbp+0x390]
        mov     rcx, [rbp+0x278]
        add     rcx, [r15-0x28]
        sub     rcx, [rbp+0x308]
        sub     rcx, [rbp+0x398]
        sub     rcx, [rbp+0x398]
        mov     rdi, [rbp+0x280]
        add     rdi, [r15+0x118]
        sub     rdi, [rbp+0x310]
        sub     rdi, [rbp+0x3a0]
        sub     rdi, [rbp+0x3a0]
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
        lea     rdi, [rbp+0x3a8]
        lea     rsi, [rbp+0x360]
        lea     rdx, [rbp+0x240]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x3f0]
        lea     rsi, [rbp+0x120]
        lea     rcx, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x120]
        lea     rsi, [rbp+0x318]
        lea     rcx, [rbp+0x3a8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x120]
        lea     rsi, [rbp+0x120]
        lea     rdx, [rbp+0x3f0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_lsub)
        lea     rdi, [rbp+0x3f0]
        lea     rsi, [rbp+0x288]
        lea     rcx, [rbp+0x168]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x3a8]
        lea     rdx, [rbp+0x2d0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ladd)
        lea     rdi, [rbp+0x438]
        lea     rsi, [rbp+0x3a8]
        lea     rcx, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
        lea     rdi, [rbp+0x288]
        lea     rsi, [rbp+0x318]
        lea     rdx, [rbp+0x120]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ladd)
        lea     rdi, [rbp+0xd8]
        lea     rsi, [rbp+0x120]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x318]
        lea     rsi, [rbp+0x288]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        mov     r8, [rbp+0x318]
        add     r8, [r15+0x78]
        sub     r8, [rbp+0x240]
        sub     r8, [rbp+0x2d0]
        sub     r8, [rbp+0x360]
        sub     r8, [rbp+0x360]
        sub     r8, [rbp+0xd8]
        sub     r8, [rbp+0x438]
        mov     r9, [rbp+0x320]
        add     r9, [r15+0x78]
        sub     r9, [rbp+0x248]
        sub     r9, [rbp+0x2d8]
        sub     r9, [rbp+0x368]
        sub     r9, [rbp+0x368]
        sub     r9, [rbp+0xe0]
        sub     r9, [rbp+0x440]
        mov     r10, [rbp+0x328]
        add     r10, [r15+0x78]
        sub     r10, [rbp+0x250]
        sub     r10, [rbp+0x2e0]
        sub     r10, [rbp+0x370]
        sub     r10, [rbp+0x370]
        sub     r10, [rbp+0xe8]
        sub     r10, [rbp+0x448]
        mov     r11, [rbp+0x330]
        add     r11, [r15+0x78]
        sub     r11, [rbp+0x258]
        sub     r11, [rbp+0x2e8]
        sub     r11, [rbp+0x378]
        sub     r11, [rbp+0x378]
        sub     r11, [rbp+0xf0]
        sub     r11, [rbp+0x450]
        mov     r12, [rbp+0x338]
        add     r12, [r15+0x78]
        sub     r12, [rbp+0x260]
        sub     r12, [rbp+0x2f0]
        sub     r12, [rbp+0x380]
        sub     r12, [rbp+0x380]
        sub     r12, [rbp+0xf8]
        sub     r12, [rbp+0x458]
        mov     r13, [rbp+0x340]
        add     r13, [r15+0x78]
        sub     r13, [rbp+0x268]
        sub     r13, [rbp+0x2f8]
        sub     r13, [rbp+0x388]
        sub     r13, [rbp+0x388]
        sub     r13, [rbp+0x100]
        sub     r13, [rbp+0x460]
        mov     rax, [rbp+0x348]
        add     rax, [r15+0x78]
        sub     rax, [rbp+0x270]
        sub     rax, [rbp+0x300]
        sub     rax, [rbp+0x390]
        sub     rax, [rbp+0x390]
        sub     rax, [rbp+0x108]
        sub     rax, [rbp+0x468]
        mov     rcx, [rbp+0x350]
        add     rcx, [r15+0x78]
        sub     rcx, [rbp+0x278]
        sub     rcx, [rbp+0x308]
        sub     rcx, [rbp+0x398]
        sub     rcx, [rbp+0x398]
        sub     rcx, [rbp+0x110]
        sub     rcx, [rbp+0x470]
        mov     rdi, [rbp+0x358]
        add     rdi, [r15+0x120]
        sub     rdi, [rbp+0x280]
        sub     rdi, [rbp+0x310]
        sub     rdi, [rbp+0x3a0]
        sub     rdi, [rbp+0x3a0]
        sub     rdi, [rbp+0x118]
        sub     rdi, [rbp+0x478]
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
        mov     [rbp+0x318], r8
        mov     [rbp+0x320], r9
        mov     [rbp+0x328], r10
        mov     [rbp+0x330], r11
        mov     [rbp+0x338], r12
        mov     [rbp+0x340], r13
        mov     [rbp+0x348], rax
        mov     [rbp+0x350], rcx
        mov     [rbp+0x358], rdi
        mov     r8, [rbp+0x318]
        mov     r9, [rbp+0x320]
        mov     r10, [rbp+0x328]
        mov     r11, [rbp+0x330]
        mov     r12, [rbp+0x338]
        mov     r13, [rbp+0x340]
        mov     rax, [rbp+0x348]
        mov     rbx, [rbp+0x350]
        mov     rdx, [rbp+0x358]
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
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_ksqr)
        lea     rdi, [rbp+0x90]
        lea     rsi, [rbp+0x240]
        lea     rcx, [rbp+0xd8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_kmul)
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
        mov     rax, [rbp+0x3f0]
        mov     [rbp+0x168], rax
        mov     rax, [rbp+0x3f8]
        mov     [rbp+0x170], rax
        mov     rax, [rbp+0x400]
        mov     [rbp+0x178], rax
        mov     rax, [rbp+0x408]
        mov     [rbp+0x180], rax
        mov     rax, [rbp+0x410]
        mov     [rbp+0x188], rax
        mov     rax, [rbp+0x418]
        mov     [rbp+0x190], rax
        mov     rax, [rbp+0x420]
        mov     [rbp+0x198], rax
        mov     rax, [rbp+0x428]
        mov     [rbp+0x1a0], rax
        mov     rax, [rbp+0x430]
        mov     [rbp+0x1a8], rax
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_j2s)

// ****************************************************************************
// Local routine: the signed digits of both scalars. RDI points at the
// output, 522 dwords; RSI at n' and RDX at m' (9 words each, < 2^521); R8
// and R9 are their flip masks (0 or -1). The wNAF recoding of the previous
// version (a window "win" of bits of the remaining number, between 0 and
// 2^w: if it is odd the digit is its signed residue mod 2^w and the window
// becomes 0 or 2^w, otherwise the digit is 0; then it is halved and the
// next bit added at the top), with width 7 for n' and 10 for m'. Each digit
// is multiplied by (-1)^i and negated if its flip mask is set, and dword i
// is the 16-bit digit of n' plus 2^16 times the 16-bit digit of m'.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_recode)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_recode:
        CFI_START
        mov     r12, r8
        mov     r13, r9
        mov     r9, rdx
        xor     r8d, r8d
        mov     rax, [rsi]
        and     rax, 127
        mov     rbx, [r9]
        and     rbx, 1023
        xor     r11d, r11d
Lp521_jscalarmuldouble_VARIABLE_TIME_recode_loop:
        mov     rcx, rax
        and     rcx, 64
        lea     rdx, [rcx+rcx]
        neg     rdx
        add     rdx, rax
        shr     rax, 1
        cmovc   rax, rcx
        cmovnc  rdx, r8
        mov     r10, r11
        and     r10, 1
        neg     r10
        xor     r10, r12
        xor     rdx, r10
        sub     rdx, r10
        movzx   r10d, dx
        mov     rcx, rbx
        and     rcx, 512
        lea     rdx, [rcx+rcx]
        neg     rdx
        add     rdx, rbx
        shr     rbx, 1
        cmovc   rbx, rcx
        cmovnc  rdx, r8
        mov     rcx, r11
        and     rcx, 1
        neg     rcx
        xor     rcx, r13
        xor     rdx, rcx
        sub     rdx, rcx
        shl     edx, 16
        or      edx, r10d
        mov     [rdi+4*r11], edx
        lea     rcx, [r11+7]
        mov     rdx, rcx
        shr     rdx, 6
        mov     rdx, [rsi+8*rdx]
        shr     rdx, cl
        and     edx, 1
        neg     rdx
        and     rdx, 64
        add     rax, rdx
        lea     rcx, [r11+10]
        mov     rdx, rcx
        shr     rdx, 6
        mov     rdx, [r9+8*rdx]
        shr     rdx, cl
        and     edx, 1
        neg     rdx
        and     rdx, 512
        add     rbx, rdx
        inc     r11
        cmp     r11, 522
        jnz     Lp521_jscalarmuldouble_VARIABLE_TIME_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_recode)

// ----------------------------------------------------------------------------
// The fallback: a byte-identical copy of the standard ABI code of the
// implementation of this function before the chain, up to the address of
// its table, which is the first 4608 bytes (G, 3G, ..., 63G) of the table
// of this function. It is entered by a jump with the original arguments
// and returns to the caller. It starts at 4 mod 64, as the library code
// after its ENDBR64.
// ----------------------------------------------------------------------------

        .balign 64, 0x90
        .skip   4, 0x90

// Size of individual field elements and points

#define NUMSIZE 72
#define JACSIZE (3*NUMSIZE)
#define AFFSIZE (2*NUMSIZE)

// Variables kept in callee-saved registers across the local subroutine calls

#define gtab rbx
#define j rbp
#define res r12
#define digq r13
#define digg r14

// Intermediate variables on the stack. The first five are the ones used by
// the local subroutine "addchk" (checked mixed addition). Inside addchk the
// stack pointer is 8 lower because of the pushed return address, so those
// five also have "_C" versions with the offsets adjusted.

#define ACC 0
#define TMP 216
#define TABENT 432
#define ZZ2 576
#define ZZ3 648

#define ACC_C (8+ACC)
#define TMP_C (8+TMP)
#define TABENT_C (8+TABENT)
#define ZZ2_C (8+ZZ2)
#define ZZ3_C (8+ZZ3)

// The Jacobian table of P, 3 * P, ..., 15 * P, the same points in affine form,
// and the temporaries used for the conversion to affine form: the prefix
// products of the z coordinates, the running inverse and the inverse of the
// current z coordinate together with its square and cube.

#define JTAB 720
#define ATAB 2448
#define PRODZ 3600
#define INVP 4104
#define INVZ 4176
#define INVZ2 4248
#define INVZ3 4320

// The scalars reduced modulo n_521 and their wNAF digits (one signed byte
// per digit, 522 digits each)

#define SCALARQ 4392
#define SCALARG 4464
#define DIGQ 4536
#define DIGG 5058

#define NSPACE 5584

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb)

Lp521_jscalarmuldouble_VARIABLE_TIME_fb:
        CFI_START

// Real start of the standard ABI code.

        CFI_PUSH(r15)
        CFI_PUSH(r14)
        CFI_PUSH(r13)
        CFI_PUSH(r12)
        CFI_PUSH(rbp)
        CFI_PUSH(rbx)

        CFI_DEC_RSP(NSPACE)

// Preserve the "res" input argument, keep the "point" and "bscalar" ones
// in r13 and r14 for now, and point at the table of G multiples

        mov     res, rdi
        mov     r13, rdx
        mov     r14, rcx
        lea     gtab, [rip+S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_table)]

// Reduce the scalars modulo n_521, writing them to "scalarq" and "scalarg"

        lea     rdi, [rsp+SCALARQ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mod_n521_9)

        lea     rdi, [rsp+SCALARG]
        mov     rsi, r14
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mod_n521_9)

// Test whether the input point is the point at infinity (z = 0). In that
// case replace the point by G and the scalar by 0: this gives the same
// result, and the point used for the table then always has order n_521.
// In the following, ZF is set iff the point is at infinity, and then rax
// is zero.

        mov     rax, [r13+144]
        or      rax, [r13+152]
        or      rax, [r13+160]
        or      rax, [r13+168]
        or      rax, [r13+176]
        or      rax, [r13+184]
        or      rax, [r13+192]
        or      rax, [r13+200]
        or      rax, [r13+208]

// Replace the reduced scalar by 0 in that case

        mov     r8, [rsp+SCALARQ]
        cmovz   r8, rax
        mov     [rsp+SCALARQ], r8
        mov     r8, [rsp+SCALARQ+8]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+8], r8
        mov     r8, [rsp+SCALARQ+16]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+16], r8
        mov     r8, [rsp+SCALARQ+24]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+24], r8
        mov     r8, [rsp+SCALARQ+32]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+32], r8
        mov     r8, [rsp+SCALARQ+40]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+40], r8
        mov     r8, [rsp+SCALARQ+48]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+48], r8
        mov     r8, [rsp+SCALARQ+56]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+56], r8
        mov     r8, [rsp+SCALARQ+64]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+64], r8

// Set the first Jacobian table entry to the point, or to G with z = 1

        mov     r8, [r13]
        cmovz   r8, [gtab]
        mov     [rsp+JTAB], r8
        mov     r8, [r13+8]
        cmovz   r8, [gtab+8]
        mov     [rsp+JTAB+8], r8
        mov     r8, [r13+16]
        cmovz   r8, [gtab+16]
        mov     [rsp+JTAB+16], r8
        mov     r8, [r13+24]
        cmovz   r8, [gtab+24]
        mov     [rsp+JTAB+24], r8
        mov     r8, [r13+32]
        cmovz   r8, [gtab+32]
        mov     [rsp+JTAB+32], r8
        mov     r8, [r13+40]
        cmovz   r8, [gtab+40]
        mov     [rsp+JTAB+40], r8
        mov     r8, [r13+48]
        cmovz   r8, [gtab+48]
        mov     [rsp+JTAB+48], r8
        mov     r8, [r13+56]
        cmovz   r8, [gtab+56]
        mov     [rsp+JTAB+56], r8
        mov     r8, [r13+64]
        cmovz   r8, [gtab+64]
        mov     [rsp+JTAB+64], r8
        mov     r8, [r13+72]
        cmovz   r8, [gtab+72]
        mov     [rsp+JTAB+72], r8
        mov     r8, [r13+80]
        cmovz   r8, [gtab+80]
        mov     [rsp+JTAB+80], r8
        mov     r8, [r13+88]
        cmovz   r8, [gtab+88]
        mov     [rsp+JTAB+88], r8
        mov     r8, [r13+96]
        cmovz   r8, [gtab+96]
        mov     [rsp+JTAB+96], r8
        mov     r8, [r13+104]
        cmovz   r8, [gtab+104]
        mov     [rsp+JTAB+104], r8
        mov     r8, [r13+112]
        cmovz   r8, [gtab+112]
        mov     [rsp+JTAB+112], r8
        mov     r8, [r13+120]
        cmovz   r8, [gtab+120]
        mov     [rsp+JTAB+120], r8
        mov     r8, [r13+128]
        cmovz   r8, [gtab+128]
        mov     [rsp+JTAB+128], r8
        mov     r8, [r13+136]
        cmovz   r8, [gtab+136]
        mov     [rsp+JTAB+136], r8
        mov     r8, [r13+144]
        mov     r9, 0x0000000000000001
        cmovz   r8, r9
        mov     [rsp+JTAB+144], r8
        mov     r8, [r13+152]
        cmovz   r8, rax
        mov     [rsp+JTAB+152], r8
        mov     r8, [r13+160]
        cmovz   r8, rax
        mov     [rsp+JTAB+160], r8
        mov     r8, [r13+168]
        cmovz   r8, rax
        mov     [rsp+JTAB+168], r8
        mov     r8, [r13+176]
        cmovz   r8, rax
        mov     [rsp+JTAB+176], r8
        mov     r8, [r13+184]
        cmovz   r8, rax
        mov     [rsp+JTAB+184], r8
        mov     r8, [r13+192]
        cmovz   r8, rax
        mov     [rsp+JTAB+192], r8
        mov     r8, [r13+200]
        cmovz   r8, rax
        mov     [rsp+JTAB+200], r8
        mov     r8, [r13+208]
        cmovz   r8, rax
        mov     [rsp+JTAB+208], r8

// Recode the scalars in wNAF form, width 5 for scalar and 7 for bscalar

        lea     rdi, [rsp+DIGQ]
        lea     rsi, [rsp+SCALARQ]
        mov     edx, 5
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_recode)

        lea     rdi, [rsp+DIGG]
        lea     rsi, [rsp+SCALARG]
        mov     edx, 7
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_recode)

// Compute the odd multiples P, 3 * P, ..., 15 * P in Jacobian form as
// successive sums with 2 * P, which is put in "tmp". Since P has order
// n_521, none of these additions is exceptional.

        lea     rdi, [rsp+TMP]
        lea     rsi, [rsp+JTAB]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jdouble)

        lea     rdi, [rsp+JTAB+JACSIZE*1]
        lea     rsi, [rsp+JTAB]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jadd)

        lea     rdi, [rsp+JTAB+JACSIZE*2]
        lea     rsi, [rsp+JTAB+JACSIZE*1]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jadd)

        lea     rdi, [rsp+JTAB+JACSIZE*3]
        lea     rsi, [rsp+JTAB+JACSIZE*2]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jadd)

        lea     rdi, [rsp+JTAB+JACSIZE*4]
        lea     rsi, [rsp+JTAB+JACSIZE*3]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jadd)

        lea     rdi, [rsp+JTAB+JACSIZE*5]
        lea     rsi, [rsp+JTAB+JACSIZE*4]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jadd)

        lea     rdi, [rsp+JTAB+JACSIZE*6]
        lea     rsi, [rsp+JTAB+JACSIZE*5]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jadd)

        lea     rdi, [rsp+JTAB+JACSIZE*7]
        lea     rsi, [rsp+JTAB+JACSIZE*6]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jadd)

// Convert the table entries to affine form in "atab" with a single modular
// inversion (Montgomery's simultaneous inversion trick). All of them are
// finite, so all their z coordinates are nonzero. First compute the prefix
// products z_0 * ... * z_k for k = 1, ..., 7 (modular multiplications).

        lea     rdi, [rsp+PRODZ]
        lea     rsi, [rsp+JTAB+2*NUMSIZE]
        lea     rdx, [rsp+JTAB+JACSIZE*1+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+PRODZ+NUMSIZE*1]
        lea     rsi, [rsp+PRODZ]
        lea     rdx, [rsp+JTAB+JACSIZE*2+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+PRODZ+NUMSIZE*2]
        lea     rsi, [rsp+PRODZ+NUMSIZE*1]
        lea     rdx, [rsp+JTAB+JACSIZE*3+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+PRODZ+NUMSIZE*3]
        lea     rsi, [rsp+PRODZ+NUMSIZE*2]
        lea     rdx, [rsp+JTAB+JACSIZE*4+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+PRODZ+NUMSIZE*4]
        lea     rsi, [rsp+PRODZ+NUMSIZE*3]
        lea     rdx, [rsp+JTAB+JACSIZE*5+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+PRODZ+NUMSIZE*5]
        lea     rsi, [rsp+PRODZ+NUMSIZE*4]
        lea     rdx, [rsp+JTAB+JACSIZE*6+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+PRODZ+NUMSIZE*6]
        lea     rsi, [rsp+PRODZ+NUMSIZE*5]
        lea     rdx, [rsp+JTAB+JACSIZE*7+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

// Invert the full product

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+PRODZ+NUMSIZE*6]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_inv_p521)

// Now for k = 7, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert entry k, x := x / z_k^2 and y := y / z_k^3,
// and finally convert entry 0 the same way using invp = 1 / z_0.

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*5]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*7+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

// Convert entry 7

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*7]
        lea     rsi, [rsp+JTAB+JACSIZE*7]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*7+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*7+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*4]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*6+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

// Convert entry 6

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*6]
        lea     rsi, [rsp+JTAB+JACSIZE*6]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*6+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*6+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*3]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*5+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

// Convert entry 5

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*5]
        lea     rsi, [rsp+JTAB+JACSIZE*5]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*5+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*5+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*2]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*4+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

// Convert entry 4

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*4]
        lea     rsi, [rsp+JTAB+JACSIZE*4]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*4+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*4+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*1]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*3+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

// Convert entry 3

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*3]
        lea     rsi, [rsp+JTAB+JACSIZE*3]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*3+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*3+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*2+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

// Convert entry 2

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*2]
        lea     rsi, [rsp+JTAB+JACSIZE*2]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*2+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*2+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*1+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

// Convert entry 1

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*1]
        lea     rsi, [rsp+JTAB+JACSIZE*1]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*1+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*1+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

// Convert entry 0

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+INVP]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVP]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+ATAB]
        lea     rsi, [rsp+JTAB]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+NUMSIZE]
        lea     rsi, [rsp+JTAB+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

// Initialize the accumulator to the point at infinity (all zeros)

        xor     eax, eax
        mov     [rsp+ACC], rax
        mov     [rsp+ACC+8], rax
        mov     [rsp+ACC+16], rax
        mov     [rsp+ACC+24], rax
        mov     [rsp+ACC+32], rax
        mov     [rsp+ACC+40], rax
        mov     [rsp+ACC+48], rax
        mov     [rsp+ACC+56], rax
        mov     [rsp+ACC+64], rax
        mov     [rsp+ACC+72], rax
        mov     [rsp+ACC+80], rax
        mov     [rsp+ACC+88], rax
        mov     [rsp+ACC+96], rax
        mov     [rsp+ACC+104], rax
        mov     [rsp+ACC+112], rax
        mov     [rsp+ACC+120], rax
        mov     [rsp+ACC+128], rax
        mov     [rsp+ACC+136], rax
        mov     [rsp+ACC+144], rax
        mov     [rsp+ACC+152], rax
        mov     [rsp+ACC+160], rax
        mov     [rsp+ACC+168], rax
        mov     [rsp+ACC+176], rax
        mov     [rsp+ACC+184], rax
        mov     [rsp+ACC+192], rax
        mov     [rsp+ACC+200], rax
        mov     [rsp+ACC+208], rax

// Main loop over the digit positions from the top, j = 521, ..., 0: double
// the accumulator, then add the signed table entries for the two digits
// at position j (if they are nonzero) with checked mixed additions. The
// digit bytes are loaded zero-extended and then sign-extended arithmetically.

        lea     digq, [rsp+DIGQ]
        lea     digg, [rsp+DIGG]
        mov     ebp, 521

Lp521_jscalarmuldouble_VARIABLE_TIME_fb_mainloop:
        lea     rdi, [rsp+ACC]
        lea     rsi, [rsp+ACC]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jdouble)

        movzx   esi, BYTE PTR [digq+j]
        test    esi, esi
        jz      Lp521_jscalarmuldouble_VARIABLE_TIME_fb_skipq
        xor     esi, 0x80
        sub     rsi, 0x80
        lea     rdi, [rsp+ATAB]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_addchk)
Lp521_jscalarmuldouble_VARIABLE_TIME_fb_skipq:

        movzx   esi, BYTE PTR [digg+j]
        test    esi, esi
        jz      Lp521_jscalarmuldouble_VARIABLE_TIME_fb_skipg
        xor     esi, 0x80
        sub     rsi, 0x80
        mov     rdi, gtab
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_addchk)
Lp521_jscalarmuldouble_VARIABLE_TIME_fb_skipg:

        sub     j, 1
        jnc     Lp521_jscalarmuldouble_VARIABLE_TIME_fb_mainloop

// Copy the result to the output

        mov     rax, [rsp+ACC]
        mov     [res], rax
        mov     rax, [rsp+ACC+8]
        mov     [res+8], rax
        mov     rax, [rsp+ACC+16]
        mov     [res+16], rax
        mov     rax, [rsp+ACC+24]
        mov     [res+24], rax
        mov     rax, [rsp+ACC+32]
        mov     [res+32], rax
        mov     rax, [rsp+ACC+40]
        mov     [res+40], rax
        mov     rax, [rsp+ACC+48]
        mov     [res+48], rax
        mov     rax, [rsp+ACC+56]
        mov     [res+56], rax
        mov     rax, [rsp+ACC+64]
        mov     [res+64], rax
        mov     rax, [rsp+ACC+72]
        mov     [res+72], rax
        mov     rax, [rsp+ACC+80]
        mov     [res+80], rax
        mov     rax, [rsp+ACC+88]
        mov     [res+88], rax
        mov     rax, [rsp+ACC+96]
        mov     [res+96], rax
        mov     rax, [rsp+ACC+104]
        mov     [res+104], rax
        mov     rax, [rsp+ACC+112]
        mov     [res+112], rax
        mov     rax, [rsp+ACC+120]
        mov     [res+120], rax
        mov     rax, [rsp+ACC+128]
        mov     [res+128], rax
        mov     rax, [rsp+ACC+136]
        mov     [res+136], rax
        mov     rax, [rsp+ACC+144]
        mov     [res+144], rax
        mov     rax, [rsp+ACC+152]
        mov     [res+152], rax
        mov     rax, [rsp+ACC+160]
        mov     [res+160], rax
        mov     rax, [rsp+ACC+168]
        mov     [res+168], rax
        mov     rax, [rsp+ACC+176]
        mov     [res+176], rax
        mov     rax, [rsp+ACC+184]
        mov     [res+184], rax
        mov     rax, [rsp+ACC+192]
        mov     [res+192], rax
        mov     rax, [rsp+ACC+200]
        mov     [res+200], rax
        mov     rax, [rsp+ACC+208]
        mov     [res+208], rax

// Restore stack and registers and return

        CFI_INC_RSP(NSPACE)
        CFI_POP(rbx)
        CFI_POP(rbp)
        CFI_POP(r12)
        CFI_POP(r13)
        CFI_POP(r14)
        CFI_POP(r15)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb)

// ----------------------------------------------------------------------------
// Local subroutine: wNAF recoding of a scalar k < 2^521. RDI points at the
// output, 522 signed bytes d_0, ..., d_521; RSI at k as 9 words; RDX is
// the width w (2 <= w <= 8). The digits are each zero or odd with
// |d_i| < 2^(w-1), and k = sum_i d_i * 2^i. A window "win" of bits of the
// remaining number (between 0 and 2^w) is kept: if it is odd the digit is
// its signed residue mod 2^w and the window becomes 0 or 2^w, otherwise the
// digit is 0; then it is halved and the next bit of k added at the top.
// Registers: r8 = w, r9 = 0, r10 = 2^(w-1), r11 = i, rax = win.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_recode)

Lp521_jscalarmuldouble_VARIABLE_TIME_fb_recode:
        CFI_START
        mov     r8, rdx
        mov     ecx, edx
        mov     r9d, 1
        shl     r9, cl
        dec     ecx
        mov     r10d, 1
        shl     r10, cl
        dec     r9
        mov     rax, [rsi]
        and     rax, r9
        xor     r9d, r9d
        xor     r11d, r11d
Lp521_jscalarmuldouble_VARIABLE_TIME_fb_recode_loop:
        mov     rcx, rax
        and     rcx, r10
        lea     rdx, [rcx+rcx]
        neg     rdx
        add     rdx, rax
        shr     rax, 1
        cmovc   rax, rcx
        cmovnc  rdx, r9
        mov     [rdi+r11], dl
        lea     rcx, [r11+r8]
        mov     rdx, rcx
        shr     rdx, 6
        mov     rdx, [rsi+8*rdx]
        shr     rdx, cl
        and     edx, 1
        neg     rdx
        and     rdx, r10
        add     rax, rdx
        inc     r11
        cmp     r11, 522
        jnz     Lp521_jscalarmuldouble_VARIABLE_TIME_fb_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_recode)

// ----------------------------------------------------------------------------
// Local subroutine: checked mixed addition acc := acc + T or acc - T, where
// RDI points at an affine table whose entry i (at RDI + 144 * i) is
// (2 * i + 1) times some point, RSI is a nonzero odd digit d, and T is the
// entry (|d| - 1) / 2, subtracted if d < 0. All cases are handled (in
// variable time): the mixed addition gives z = 0 exactly when acc = T or
// acc = -T, and those two cases are distinguished by comparing the y
// coordinates. Only rax, rcx, rdx, rsi and rdi are modified here; the local
// subroutines called preserve rbx, rbp and r12-r15.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_addchk)

Lp521_jscalarmuldouble_VARIABLE_TIME_fb_addchk:
        CFI_START

// Point at the table entry, RDI + 144 * (|d| >> 1)

        mov     rax, rsi
        neg     rax
        cmovs   rax, rsi
        shr     rax, 1
        lea     rax, [rax+8*rax]
        shl     rax, 4
        add     rdi, rax

// Copy it to "tabent", with y replaced by p_521 - y if d < 0. Since y is
// at most p_521 = 2^521 - 1, p_521 - y is y with its 521 bits complemented,
// i.e. NOT applied to the low 8 words and XOR 0x1FF to the top one. The
// top word is done first since the XOR changes the flags.

        mov     rax, [rdi]
        mov     [rsp+TABENT_C], rax
        mov     rax, [rdi+8]
        mov     [rsp+TABENT_C+8], rax
        mov     rax, [rdi+16]
        mov     [rsp+TABENT_C+16], rax
        mov     rax, [rdi+24]
        mov     [rsp+TABENT_C+24], rax
        mov     rax, [rdi+32]
        mov     [rsp+TABENT_C+32], rax
        mov     rax, [rdi+40]
        mov     [rsp+TABENT_C+40], rax
        mov     rax, [rdi+48]
        mov     [rsp+TABENT_C+48], rax
        mov     rax, [rdi+56]
        mov     [rsp+TABENT_C+56], rax
        mov     rax, [rdi+64]
        mov     [rsp+TABENT_C+64], rax
        mov     rax, [rdi+136]
        mov     rcx, rax
        xor     rcx, 0x1ff
        test    rsi, rsi
        cmovs   rax, rcx
        mov     [rsp+TABENT_C+136], rax
        mov     rax, [rdi+72]
        mov     rcx, rax
        not     rcx
        cmovs   rax, rcx
        mov     [rsp+TABENT_C+72], rax
        mov     rax, [rdi+80]
        mov     rcx, rax
        not     rcx
        cmovs   rax, rcx
        mov     [rsp+TABENT_C+80], rax
        mov     rax, [rdi+88]
        mov     rcx, rax
        not     rcx
        cmovs   rax, rcx
        mov     [rsp+TABENT_C+88], rax
        mov     rax, [rdi+96]
        mov     rcx, rax
        not     rcx
        cmovs   rax, rcx
        mov     [rsp+TABENT_C+96], rax
        mov     rax, [rdi+104]
        mov     rcx, rax
        not     rcx
        cmovs   rax, rcx
        mov     [rsp+TABENT_C+104], rax
        mov     rax, [rdi+112]
        mov     rcx, rax
        not     rcx
        cmovs   rax, rcx
        mov     [rsp+TABENT_C+112], rax
        mov     rax, [rdi+120]
        mov     rcx, rax
        not     rcx
        cmovs   rax, rcx
        mov     [rsp+TABENT_C+120], rax
        mov     rax, [rdi+128]
        mov     rcx, rax
        not     rcx
        cmovs   rax, rcx
        mov     [rsp+TABENT_C+128], rax

// Mixed addition tmp := acc + tabent

        lea     rdi, [rsp+TMP_C]
        lea     rsi, [rsp+ACC_C]
        lea     rdx, [rsp+TABENT_C]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jmixadd)

// If its z coordinate is nonzero, it is the sum: copy it to acc

        mov     rax, [rsp+TMP_C+144]
        or      rax, [rsp+TMP_C+152]
        or      rax, [rsp+TMP_C+160]
        or      rax, [rsp+TMP_C+168]
        or      rax, [rsp+TMP_C+176]
        or      rax, [rsp+TMP_C+184]
        or      rax, [rsp+TMP_C+192]
        or      rax, [rsp+TMP_C+200]
        or      rax, [rsp+TMP_C+208]
        jnz     Lp521_jscalarmuldouble_VARIABLE_TIME_fb_addchk_copy

// Otherwise acc = T or acc = -T. If y(acc) = y(T) * z(acc)^3 then acc = T
// and the sum is 2 * acc, computed in place. Otherwise acc = -T and the sum
// is the point at infinity, which "tmp" already represents (z = 0).

        lea     rdi, [rsp+ZZ2_C]
        lea     rsi, [rsp+ACC_C+144]
        lea     rdx, [rsp+ACC_C+144]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+ZZ3_C]
        lea     rsi, [rsp+ZZ2_C]
        lea     rdx, [rsp+ACC_C+144]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        lea     rdi, [rsp+ZZ2_C]
        lea     rsi, [rsp+TABENT_C+72]
        lea     rdx, [rsp+ZZ3_C]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

        mov     rax, [rsp+ZZ2_C]
        xor     rax, [rsp+ACC_C+72]
        mov     rcx, [rsp+ZZ2_C+8]
        xor     rcx, [rsp+ACC_C+80]
        or      rax, rcx
        mov     rcx, [rsp+ZZ2_C+16]
        xor     rcx, [rsp+ACC_C+88]
        or      rax, rcx
        mov     rcx, [rsp+ZZ2_C+24]
        xor     rcx, [rsp+ACC_C+96]
        or      rax, rcx
        mov     rcx, [rsp+ZZ2_C+32]
        xor     rcx, [rsp+ACC_C+104]
        or      rax, rcx
        mov     rcx, [rsp+ZZ2_C+40]
        xor     rcx, [rsp+ACC_C+112]
        or      rax, rcx
        mov     rcx, [rsp+ZZ2_C+48]
        xor     rcx, [rsp+ACC_C+120]
        or      rax, rcx
        mov     rcx, [rsp+ZZ2_C+56]
        xor     rcx, [rsp+ACC_C+128]
        or      rax, rcx
        mov     rcx, [rsp+ZZ2_C+64]
        xor     rcx, [rsp+ACC_C+136]
        or      rax, rcx
        jnz     Lp521_jscalarmuldouble_VARIABLE_TIME_fb_addchk_copy

        lea     rdi, [rsp+ACC_C]
        lea     rsi, [rsp+ACC_C]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jdouble)
        jmp     Lp521_jscalarmuldouble_VARIABLE_TIME_fb_addchk_end

Lp521_jscalarmuldouble_VARIABLE_TIME_fb_addchk_copy:
        mov     rax, [rsp+TMP_C]
        mov     [rsp+ACC_C], rax
        mov     rax, [rsp+TMP_C+8]
        mov     [rsp+ACC_C+8], rax
        mov     rax, [rsp+TMP_C+16]
        mov     [rsp+ACC_C+16], rax
        mov     rax, [rsp+TMP_C+24]
        mov     [rsp+ACC_C+24], rax
        mov     rax, [rsp+TMP_C+32]
        mov     [rsp+ACC_C+32], rax
        mov     rax, [rsp+TMP_C+40]
        mov     [rsp+ACC_C+40], rax
        mov     rax, [rsp+TMP_C+48]
        mov     [rsp+ACC_C+48], rax
        mov     rax, [rsp+TMP_C+56]
        mov     [rsp+ACC_C+56], rax
        mov     rax, [rsp+TMP_C+64]
        mov     [rsp+ACC_C+64], rax
        mov     rax, [rsp+TMP_C+72]
        mov     [rsp+ACC_C+72], rax
        mov     rax, [rsp+TMP_C+80]
        mov     [rsp+ACC_C+80], rax
        mov     rax, [rsp+TMP_C+88]
        mov     [rsp+ACC_C+88], rax
        mov     rax, [rsp+TMP_C+96]
        mov     [rsp+ACC_C+96], rax
        mov     rax, [rsp+TMP_C+104]
        mov     [rsp+ACC_C+104], rax
        mov     rax, [rsp+TMP_C+112]
        mov     [rsp+ACC_C+112], rax
        mov     rax, [rsp+TMP_C+120]
        mov     [rsp+ACC_C+120], rax
        mov     rax, [rsp+TMP_C+128]
        mov     [rsp+ACC_C+128], rax
        mov     rax, [rsp+TMP_C+136]
        mov     [rsp+ACC_C+136], rax
        mov     rax, [rsp+TMP_C+144]
        mov     [rsp+ACC_C+144], rax
        mov     rax, [rsp+TMP_C+152]
        mov     [rsp+ACC_C+152], rax
        mov     rax, [rsp+TMP_C+160]
        mov     [rsp+ACC_C+160], rax
        mov     rax, [rsp+TMP_C+168]
        mov     [rsp+ACC_C+168], rax
        mov     rax, [rsp+TMP_C+176]
        mov     [rsp+ACC_C+176], rax
        mov     rax, [rsp+TMP_C+184]
        mov     [rsp+ACC_C+184], rax
        mov     rax, [rsp+TMP_C+192]
        mov     [rsp+ACC_C+192], rax
        mov     rax, [rsp+TMP_C+200]
        mov     [rsp+ACC_C+200], rax
        mov     rax, [rsp+TMP_C+208]
        mov     [rsp+ACC_C+208], rax

Lp521_jscalarmuldouble_VARIABLE_TIME_fb_addchk_end:
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_addchk)

// Local copies of subroutines. The point additions p521_jadd and
// p521_jmixadd are the library code with each field multiplication and
// squaring (also the weak one in p521_jadd_alt, which here is fully reduced)
// done by a call of the local copy of bignum_mul_p521 or
// bignum_sqr_p521, followed by a reload of the pointers that the call
// overwrites, which are kept in the area otherwise used as temporary
// storage by those operations; the other subroutines, including the more
// frequent p521_jdouble, are complete clones.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jadd)

Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jadd:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(584)
        mov     rcx, rdx
        mov     [rsp+0x1f8], rdi
        mov     [rsp+0x200], rsi
        mov     [rsp+0x208], rcx
        lea     rdi, [rsp]
        lea     rsi, [rsi+0x90]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        mov     rax, [rsi+0x90]
        mov     rdx, [rsi+0x98]
        or      rax, [rsi+0xa0]
        or      rdx, [rsi+0xa8]
        or      rax, [rsi+0xb0]
        or      rdx, [rsi+0xb8]
        or      rax, [rsi+0xc0]
        or      rdx, [rsi+0xc8]
        or      rax, [rsi+0xd0]
        or      rax, rdx
        neg     rax
        sbb     rax, rax
        mov     [rsp+0x238], rax
        mov     rax, [rcx+0x90]
        mov     rdx, [rcx+0x98]
        or      rax, [rcx+0xa0]
        or      rdx, [rcx+0xa8]
        or      rax, [rcx+0xb0]
        or      rdx, [rcx+0xb8]
        or      rax, [rcx+0xc0]
        or      rdx, [rcx+0xc8]
        or      rax, [rcx+0xd0]
        or      rax, rdx
        neg     rax
        sbb     rax, rax
        mov     [rsp+0x240], rax
        lea     rdi, [rsp+0x48]
        lea     rsi, [rcx+0x90]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdx, [rsi+0x48]
        lea     rdi, [rsp+0x90]
        lea     rsi, [rcx+0x90]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdx, [rcx+0x48]
        lea     rdi, [rsp+0xd8]
        lea     rsi, [rsi+0x90]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdx, [rcx]
        lea     rdi, [rsp+0x120]
        lea     rsi, [rsp]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdx, [rsi]
        lea     rdi, [rsp+0x168]
        lea     rsi, [rsp+0x48]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdx, [rsp+0xd8]
        lea     rdi, [rsp]
        lea     rsi, [rsp]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdx, [rsp+0x90]
        lea     rdi, [rsp+0x48]
        lea     rsi, [rsp+0x48]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        mov     rax, [rsp+0x120]
        sub     rax, [rsp+0x168]
        mov     rdx, [rsp+0x128]
        sbb     rdx, [rsp+0x170]
        mov     r8, [rsp+0x130]
        sbb     r8, [rsp+0x178]
        mov     r9, [rsp+0x138]
        sbb     r9, [rsp+0x180]
        mov     r10, [rsp+0x140]
        sbb     r10, [rsp+0x188]
        mov     r11, [rsp+0x148]
        sbb     r11, [rsp+0x190]
        mov     r12, [rsp+0x150]
        sbb     r12, [rsp+0x198]
        mov     r13, [rsp+0x158]
        sbb     r13, [rsp+0x1a0]
        mov     r14, [rsp+0x160]
        sbb     r14, [rsp+0x1a8]
        sbb     rax, 0x0
        mov     [rsp+0x90], rax
        sbb     rdx, 0x0
        mov     [rsp+0x98], rdx
        sbb     r8, 0x0
        mov     [rsp+0xa0], r8
        sbb     r9, 0x0
        mov     [rsp+0xa8], r9
        sbb     r10, 0x0
        mov     [rsp+0xb0], r10
        sbb     r11, 0x0
        mov     [rsp+0xb8], r11
        sbb     r12, 0x0
        mov     [rsp+0xc0], r12
        sbb     r13, 0x0
        mov     [rsp+0xc8], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0xd0], r14
        mov     rax, [rsp]
        sub     rax, [rsp+0x48]
        mov     rdx, [rsp+0x8]
        sbb     rdx, [rsp+0x50]
        mov     r8, [rsp+0x10]
        sbb     r8, [rsp+0x58]
        mov     r9, [rsp+0x18]
        sbb     r9, [rsp+0x60]
        mov     r10, [rsp+0x20]
        sbb     r10, [rsp+0x68]
        mov     r11, [rsp+0x28]
        sbb     r11, [rsp+0x70]
        mov     r12, [rsp+0x30]
        sbb     r12, [rsp+0x78]
        mov     r13, [rsp+0x38]
        sbb     r13, [rsp+0x80]
        mov     r14, [rsp+0x40]
        sbb     r14, [rsp+0x88]
        sbb     rax, 0x0
        mov     [rsp], rax
        sbb     rdx, 0x0
        mov     [rsp+0x8], rdx
        sbb     r8, 0x0
        mov     [rsp+0x10], r8
        sbb     r9, 0x0
        mov     [rsp+0x18], r9
        sbb     r10, 0x0
        mov     [rsp+0x20], r10
        sbb     r11, 0x0
        mov     [rsp+0x28], r11
        sbb     r12, 0x0
        mov     [rsp+0x30], r12
        sbb     r13, 0x0
        mov     [rsp+0x38], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x40], r14
        lea     rdi, [rsp+0xd8]
        lea     rsi, [rsp+0x90]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdi, [rsp+0x1b0]
        lea     rsi, [rsp]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdx, [rsp+0x168]
        lea     rdi, [rsp+0x168]
        lea     rsi, [rsp+0xd8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdx, [rsp+0x120]
        lea     rdi, [rsp+0xd8]
        lea     rsi, [rsp+0xd8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        mov     rax, [rsp+0x1b0]
        sub     rax, [rsp+0x168]
        mov     rdx, [rsp+0x1b8]
        sbb     rdx, [rsp+0x170]
        mov     r8, [rsp+0x1c0]
        sbb     r8, [rsp+0x178]
        mov     r9, [rsp+0x1c8]
        sbb     r9, [rsp+0x180]
        mov     r10, [rsp+0x1d0]
        sbb     r10, [rsp+0x188]
        mov     r11, [rsp+0x1d8]
        sbb     r11, [rsp+0x190]
        mov     r12, [rsp+0x1e0]
        sbb     r12, [rsp+0x198]
        mov     r13, [rsp+0x1e8]
        sbb     r13, [rsp+0x1a0]
        mov     r14, [rsp+0x1f0]
        sbb     r14, [rsp+0x1a8]
        sbb     rax, 0x0
        mov     [rsp+0x120], rax
        sbb     rdx, 0x0
        mov     [rsp+0x128], rdx
        sbb     r8, 0x0
        mov     [rsp+0x130], r8
        sbb     r9, 0x0
        mov     [rsp+0x138], r9
        sbb     r10, 0x0
        mov     [rsp+0x140], r10
        sbb     r11, 0x0
        mov     [rsp+0x148], r11
        sbb     r12, 0x0
        mov     [rsp+0x150], r12
        sbb     r13, 0x0
        mov     [rsp+0x158], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x160], r14
        mov     rax, [rsp+0xd8]
        sub     rax, [rsp+0x168]
        mov     rdx, [rsp+0xe0]
        sbb     rdx, [rsp+0x170]
        mov     r8, [rsp+0xe8]
        sbb     r8, [rsp+0x178]
        mov     r9, [rsp+0xf0]
        sbb     r9, [rsp+0x180]
        mov     r10, [rsp+0xf8]
        sbb     r10, [rsp+0x188]
        mov     r11, [rsp+0x100]
        sbb     r11, [rsp+0x190]
        mov     r12, [rsp+0x108]
        sbb     r12, [rsp+0x198]
        mov     r13, [rsp+0x110]
        sbb     r13, [rsp+0x1a0]
        mov     r14, [rsp+0x118]
        sbb     r14, [rsp+0x1a8]
        sbb     rax, 0x0
        mov     [rsp+0x1b0], rax
        sbb     rdx, 0x0
        mov     [rsp+0x1b8], rdx
        sbb     r8, 0x0
        mov     [rsp+0x1c0], r8
        sbb     r9, 0x0
        mov     [rsp+0x1c8], r9
        sbb     r10, 0x0
        mov     [rsp+0x1d0], r10
        sbb     r11, 0x0
        mov     [rsp+0x1d8], r11
        sbb     r12, 0x0
        mov     [rsp+0x1e0], r12
        sbb     r13, 0x0
        mov     [rsp+0x1e8], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x1f0], r14
        lea     rdx, [rsi+0x90]
        lea     rdi, [rsp+0x90]
        lea     rsi, [rsp+0x90]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        mov     rax, [rsp+0x120]
        sub     rax, [rsp+0xd8]
        mov     rdx, [rsp+0x128]
        sbb     rdx, [rsp+0xe0]
        mov     r8, [rsp+0x130]
        sbb     r8, [rsp+0xe8]
        mov     r9, [rsp+0x138]
        sbb     r9, [rsp+0xf0]
        mov     r10, [rsp+0x140]
        sbb     r10, [rsp+0xf8]
        mov     r11, [rsp+0x148]
        sbb     r11, [rsp+0x100]
        mov     r12, [rsp+0x150]
        sbb     r12, [rsp+0x108]
        mov     r13, [rsp+0x158]
        sbb     r13, [rsp+0x110]
        mov     r14, [rsp+0x160]
        sbb     r14, [rsp+0x118]
        sbb     rax, 0x0
        mov     [rsp+0xd8], rax
        sbb     rdx, 0x0
        mov     [rsp+0xe0], rdx
        sbb     r8, 0x0
        mov     [rsp+0xe8], r8
        sbb     r9, 0x0
        mov     [rsp+0xf0], r9
        sbb     r10, 0x0
        mov     [rsp+0xf8], r10
        sbb     r11, 0x0
        mov     [rsp+0x100], r11
        sbb     r12, 0x0
        mov     [rsp+0x108], r12
        sbb     r13, 0x0
        mov     [rsp+0x110], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x118], r14
        mov     rax, [rsp+0x168]
        sub     rax, [rsp+0xd8]
        mov     rdx, [rsp+0x170]
        sbb     rdx, [rsp+0xe0]
        mov     r8, [rsp+0x178]
        sbb     r8, [rsp+0xe8]
        mov     r9, [rsp+0x180]
        sbb     r9, [rsp+0xf0]
        mov     r10, [rsp+0x188]
        sbb     r10, [rsp+0xf8]
        mov     r11, [rsp+0x190]
        sbb     r11, [rsp+0x100]
        mov     r12, [rsp+0x198]
        sbb     r12, [rsp+0x108]
        mov     r13, [rsp+0x1a0]
        sbb     r13, [rsp+0x110]
        mov     r14, [rsp+0x1a8]
        sbb     r14, [rsp+0x118]
        sbb     rax, 0x0
        mov     [rsp+0x120], rax
        sbb     rdx, 0x0
        mov     [rsp+0x128], rdx
        sbb     r8, 0x0
        mov     [rsp+0x130], r8
        sbb     r9, 0x0
        mov     [rsp+0x138], r9
        sbb     r10, 0x0
        mov     [rsp+0x140], r10
        sbb     r11, 0x0
        mov     [rsp+0x148], r11
        sbb     r12, 0x0
        mov     [rsp+0x150], r12
        sbb     r13, 0x0
        mov     [rsp+0x158], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x160], r14
        lea     rdx, [rsp+0x48]
        lea     rdi, [rsp+0x48]
        lea     rsi, [rsp+0x1b0]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdx, [rcx+0x90]
        lea     rdi, [rsp+0x90]
        lea     rsi, [rsp+0x90]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdx, [rsp+0x120]
        lea     rdi, [rsp]
        lea     rsi, [rsp]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        mov     rax, [rsp]
        sub     rax, [rsp+0x48]
        mov     rdx, [rsp+0x8]
        sbb     rdx, [rsp+0x50]
        mov     r8, [rsp+0x10]
        sbb     r8, [rsp+0x58]
        mov     r9, [rsp+0x18]
        sbb     r9, [rsp+0x60]
        mov     r10, [rsp+0x20]
        sbb     r10, [rsp+0x68]
        mov     r11, [rsp+0x28]
        sbb     r11, [rsp+0x70]
        mov     r12, [rsp+0x30]
        sbb     r12, [rsp+0x78]
        mov     r13, [rsp+0x38]
        sbb     r13, [rsp+0x80]
        mov     r14, [rsp+0x40]
        sbb     r14, [rsp+0x88]
        sbb     rax, 0x0
        mov     [rsp], rax
        sbb     rdx, 0x0
        mov     [rsp+0x8], rdx
        sbb     r8, 0x0
        mov     [rsp+0x10], r8
        sbb     r9, 0x0
        mov     [rsp+0x18], r9
        sbb     r10, 0x0
        mov     [rsp+0x20], r10
        sbb     r11, 0x0
        mov     [rsp+0x28], r11
        sbb     r12, 0x0
        mov     [rsp+0x30], r12
        sbb     r13, 0x0
        mov     [rsp+0x38], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x40], r14
        mov     rax, [rsp+0x238]
        mov     r8, [rsp]
        mov     r9, [rsp+0x8]
        mov     r10, [rsp+0x10]
        mov     r11, [rsp+0x18]
        mov     r12, [rsp+0x20]
        mov     r13, [rsp+0x28]
        mov     r14, [rsp+0x30]
        mov     r15, [rsp+0x38]
        mov     rbp, [rsp+0x40]
        cmp     [rsp+0x240], rax
        cmovc   r8, [rsi+0x48]
        cmovc   r9, [rsi+0x50]
        cmovc   r10, [rsi+0x58]
        cmovc   r11, [rsi+0x60]
        cmovc   r12, [rsi+0x68]
        cmovc   r13, [rsi+0x70]
        cmovc   r14, [rsi+0x78]
        cmovc   r15, [rsi+0x80]
        cmovc   rbp, [rsi+0x88]
        cmp     rax, [rsp+0x240]
        cmovc   r8, [rcx+0x48]
        cmovc   r9, [rcx+0x50]
        cmovc   r10, [rcx+0x58]
        cmovc   r11, [rcx+0x60]
        cmovc   r12, [rcx+0x68]
        cmovc   r13, [rcx+0x70]
        cmovc   r14, [rcx+0x78]
        cmovc   r15, [rcx+0x80]
        cmovc   rbp, [rcx+0x88]
        mov     [rsp], r8
        mov     [rsp+0x8], r9
        mov     [rsp+0x10], r10
        mov     [rsp+0x18], r11
        mov     [rsp+0x20], r12
        mov     [rsp+0x28], r13
        mov     [rsp+0x30], r14
        mov     [rsp+0x38], r15
        mov     [rsp+0x40], rbp
        mov     rax, [rsp+0x238]
        mov     r8, [rsp+0x90]
        mov     r9, [rsp+0x98]
        mov     r10, [rsp+0xa0]
        mov     r11, [rsp+0xa8]
        mov     r12, [rsp+0xb0]
        mov     r13, [rsp+0xb8]
        mov     r14, [rsp+0xc0]
        mov     r15, [rsp+0xc8]
        mov     rbp, [rsp+0xd0]
        cmp     [rsp+0x240], rax
        cmovc   r8, [rsi+0x90]
        cmovc   r9, [rsi+0x98]
        cmovc   r10, [rsi+0xa0]
        cmovc   r11, [rsi+0xa8]
        cmovc   r12, [rsi+0xb0]
        cmovc   r13, [rsi+0xb8]
        cmovc   r14, [rsi+0xc0]
        cmovc   r15, [rsi+0xc8]
        cmovc   rbp, [rsi+0xd0]
        cmp     rax, [rsp+0x240]
        cmovc   r8, [rcx+0x90]
        cmovc   r9, [rcx+0x98]
        cmovc   r10, [rcx+0xa0]
        cmovc   r11, [rcx+0xa8]
        cmovc   r12, [rcx+0xb0]
        cmovc   r13, [rcx+0xb8]
        cmovc   r14, [rcx+0xc0]
        cmovc   r15, [rcx+0xc8]
        cmovc   rbp, [rcx+0xd0]
        mov     [rsp+0x90], r8
        mov     [rsp+0x98], r9
        mov     [rsp+0xa0], r10
        mov     [rsp+0xa8], r11
        mov     [rsp+0xb0], r12
        mov     [rsp+0xb8], r13
        mov     [rsp+0xc0], r14
        mov     [rsp+0xc8], r15
        mov     [rsp+0xd0], rbp
        mov     rax, [rsp+0x238]
        mov     r8, [rsp+0xd8]
        mov     r9, [rsp+0xe0]
        mov     r10, [rsp+0xe8]
        mov     r11, [rsp+0xf0]
        mov     r12, [rsp+0xf8]
        mov     r13, [rsp+0x100]
        mov     r14, [rsp+0x108]
        mov     r15, [rsp+0x110]
        mov     rbp, [rsp+0x118]
        cmp     [rsp+0x240], rax
        cmovc   r8, [rsi]
        cmovc   r9, [rsi+0x8]
        cmovc   r10, [rsi+0x10]
        cmovc   r11, [rsi+0x18]
        cmovc   r12, [rsi+0x20]
        cmovc   r13, [rsi+0x28]
        cmovc   r14, [rsi+0x30]
        cmovc   r15, [rsi+0x38]
        cmovc   rbp, [rsi+0x40]
        cmp     rax, [rsp+0x240]
        cmovc   r8, [rcx]
        cmovc   r9, [rcx+0x8]
        cmovc   r10, [rcx+0x10]
        cmovc   r11, [rcx+0x18]
        cmovc   r12, [rcx+0x20]
        cmovc   r13, [rcx+0x28]
        cmovc   r14, [rcx+0x30]
        cmovc   r15, [rcx+0x38]
        cmovc   rbp, [rcx+0x40]
        mov     [rdi], r8
        mov     [rdi+0x8], r9
        mov     [rdi+0x10], r10
        mov     [rdi+0x18], r11
        mov     [rdi+0x20], r12
        mov     [rdi+0x28], r13
        mov     [rdi+0x30], r14
        mov     [rdi+0x38], r15
        mov     [rdi+0x40], rbp
        mov     rax, [rsp]
        mov     [rdi+0x48], rax
        mov     rax, [rsp+0x8]
        mov     [rdi+0x50], rax
        mov     rax, [rsp+0x10]
        mov     [rdi+0x58], rax
        mov     rax, [rsp+0x18]
        mov     [rdi+0x60], rax
        mov     rax, [rsp+0x20]
        mov     [rdi+0x68], rax
        mov     rax, [rsp+0x28]
        mov     [rdi+0x70], rax
        mov     rax, [rsp+0x30]
        mov     [rdi+0x78], rax
        mov     rax, [rsp+0x38]
        mov     [rdi+0x80], rax
        mov     rax, [rsp+0x40]
        mov     [rdi+0x88], rax
        mov     rax, [rsp+0x90]
        mov     [rdi+0x90], rax
        mov     rax, [rsp+0x98]
        mov     [rdi+0x98], rax
        mov     rax, [rsp+0xa0]
        mov     [rdi+0xa0], rax
        mov     rax, [rsp+0xa8]
        mov     [rdi+0xa8], rax
        mov     rax, [rsp+0xb0]
        mov     [rdi+0xb0], rax
        mov     rax, [rsp+0xb8]
        mov     [rdi+0xb8], rax
        mov     rax, [rsp+0xc0]
        mov     [rdi+0xc0], rax
        mov     rax, [rsp+0xc8]
        mov     [rdi+0xc8], rax
        mov     rax, [rsp+0xd0]
        mov     [rdi+0xd0], rax
        CFI_INC_RSP(584)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jdouble)

Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jdouble:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(568)
        xor     ecx, ecx
        mov     rdx, [rsi+0x90]
        mulx    rax, r9, [rsi+0x98]
        mov     [rsp+0x200], r9
        mulx    rbx, r10, [rsi+0xa0]
        adcx    r10, rax
        mov     [rsp+0x208], r10
        mulx    rax, r11, [rsi+0xa8]
        adcx    r11, rbx
        mulx    rbx, r12, [rsi+0xb0]
        adcx    r12, rax
        mulx    rax, r13, [rsi+0xb8]
        adcx    r13, rbx
        mulx    rbx, r14, [rsi+0xc0]
        adcx    r14, rax
        mulx    r8, r15, [rsi+0xc8]
        adcx    r15, rbx
        adcx    r8, rcx
        xor     ecx, ecx
        mov     rdx, [rsi+0x98]
        mulx    rbx, rax, [rsi+0xa0]
        adcx    r11, rax
        adox    r12, rbx
        mov     [rsp+0x210], r11
        mulx    rbx, rax, [rsi+0xa8]
        adcx    r12, rax
        adox    r13, rbx
        mov     [rsp+0x218], r12
        mulx    rbx, rax, [rsi+0xb0]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+0xb8]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0xc0]
        adcx    r15, rax
        adox    r8, rbx
        mulx    r9, rax, [rsi+0xc8]
        adcx    r8, rax
        adox    r9, rcx
        mov     rdx, [rsi+0xb0]
        mulx    r10, rax, [rsi+0xb8]
        adcx    r9, rax
        adox    r10, rcx
        adcx    r10, rcx
        xor     ecx, ecx
        mov     rdx, [rsi+0xa0]
        mulx    rbx, rax, [rsi+0xa8]
        adcx    r13, rax
        adox    r14, rbx
        mov     [rsp+0x220], r13
        mulx    rbx, rax, [rsi+0xb0]
        adcx    r14, rax
        adox    r15, rbx
        mov     [rsp+0x228], r14
        mulx    rbx, rax, [rsi+0xb8]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+0xc0]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0xc8]
        adcx    r9, rax
        adox    r10, rbx
        mov     rdx, [rsi+0xc0]
        mulx    r11, rax, [rsi+0xb0]
        adcx    r10, rax
        adox    r11, rcx
        mulx    r12, rax, [rsi+0xb8]
        adcx    r11, rax
        adox    r12, rcx
        adcx    r12, rcx
        xor     ecx, ecx
        mov     rdx, [rsi+0xa8]
        mulx    rbx, rax, [rsi+0xb0]
        adcx    r15, rax
        adox    r8, rbx
        mov     [rsp+0x230], r15
        mulx    rbx, rax, [rsi+0xb8]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0xc0]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+0xc8]
        adcx    r10, rax
        adox    r11, rbx
        mov     rdx, [rsi+0xc8]
        mulx    rbx, rax, [rsi+0xb0]
        adcx    r11, rax
        adox    r12, rbx
        mulx    r13, rax, [rsi+0xb8]
        adcx    r12, rax
        adox    r13, rcx
        mulx    r14, rax, [rsi+0xc0]
        adcx    r13, rax
        adox    r14, rcx
        adcx    r14, rcx
        xor     ecx, ecx
        mov     rdx, [rsi+0x90]
        mulx    rbx, rax, rdx
        mov     [rsp+0x1f8], rax
        mov     rax, [rsp+0x200]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x200], rax
        mov     rax, [rsp+0x208]
        mov     rdx, [rsi+0x98]
        mulx    rbx, rdx, rdx
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x208], rax
        mov     rax, [rsp+0x210]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x210], rax
        mov     rax, [rsp+0x218]
        mov     rdx, [rsi+0xa0]
        mulx    rbx, rdx, rdx
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x218], rax
        mov     rax, [rsp+0x220]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x220], rax
        mov     rax, [rsp+0x228]
        mov     rdx, [rsi+0xa8]
        mulx    rbx, rdx, rdx
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x228], rax
        mov     rax, [rsp+0x230]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x230], rax
        mov     rdx, [rsi+0xb0]
        mulx    rbx, rdx, rdx
        adcx    r8, r8
        adox    r8, rdx
        adcx    r9, r9
        adox    r9, rbx
        mov     rdx, [rsi+0xb8]
        mulx    rbx, rdx, rdx
        adcx    r10, r10
        adox    r10, rdx
        adcx    r11, r11
        adox    r11, rbx
        mov     rdx, [rsi+0xc0]
        mulx    rbx, rdx, rdx
        adcx    r12, r12
        adox    r12, rdx
        adcx    r13, r13
        adox    r13, rbx
        mov     rdx, [rsi+0xc8]
        mulx    r15, rdx, rdx
        adcx    r14, r14
        adox    r14, rdx
        adcx    r15, rcx
        adox    r15, rcx
        mov     rdx, [rsi+0xd0]
        mov     rcx, rdx
        imul    rcx, rcx
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x90]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0x98]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+0xa0]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+0xa8]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+0xb0]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+0xb8]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+0xc0]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0xc8]
        adcx    r15, rax
        adox    rcx, rbx
        adc     rcx, 0x0
        mov     rax, r8
        and     rax, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rcx, 0x9
        shr     rcx, 0x9
        add     rcx, rax
        stc
        adc     r8, [rsp+0x1f8]
        adc     r9, [rsp+0x200]
        adc     r10, [rsp+0x208]
        adc     r11, [rsp+0x210]
        adc     r12, [rsp+0x218]
        adc     r13, [rsp+0x220]
        adc     r14, [rsp+0x228]
        adc     r15, [rsp+0x230]
        adc     rcx, 0xfffffffffffffe00
        cmc
        sbb     r8, 0x0
        mov     [rsp], r8
        sbb     r9, 0x0
        mov     [rsp+0x8], r9
        sbb     r10, 0x0
        mov     [rsp+0x10], r10
        sbb     r11, 0x0
        mov     [rsp+0x18], r11
        sbb     r12, 0x0
        mov     [rsp+0x20], r12
        sbb     r13, 0x0
        mov     [rsp+0x28], r13
        sbb     r14, 0x0
        mov     [rsp+0x30], r14
        sbb     r15, 0x0
        mov     [rsp+0x38], r15
        sbb     rcx, 0x0
        and     rcx, 0x1ff
        mov     [rsp+0x40], rcx
        stc
        mov     rax, [rsi]
        adc     rax, [rsp]
        mov     rbx, [rsi+0x8]
        adc     rbx, [rsp+0x8]
        mov     r8, [rsi+0x10]
        adc     r8, [rsp+0x10]
        mov     r9, [rsi+0x18]
        adc     r9, [rsp+0x18]
        mov     r10, [rsi+0x20]
        adc     r10, [rsp+0x20]
        mov     r11, [rsi+0x28]
        adc     r11, [rsp+0x28]
        mov     r12, [rsi+0x30]
        adc     r12, [rsp+0x30]
        mov     r13, [rsi+0x38]
        adc     r13, [rsp+0x38]
        mov     r14, [rsi+0x40]
        adc     r14, [rsp+0x40]
        mov     rdx, 0x200
        and     rdx, r14
        cmp     rdx, 0x200
        sbb     rax, 0x0
        mov     [rsp+0x48], rax
        sbb     rbx, 0x0
        mov     [rsp+0x50], rbx
        sbb     r8, 0x0
        mov     [rsp+0x58], r8
        sbb     r9, 0x0
        mov     [rsp+0x60], r9
        sbb     r10, 0x0
        mov     [rsp+0x68], r10
        sbb     r11, 0x0
        mov     [rsp+0x70], r11
        sbb     r12, 0x0
        mov     [rsp+0x78], r12
        sbb     r13, 0x0
        mov     [rsp+0x80], r13
        sbb     r14, rdx
        mov     [rsp+0x88], r14
        stc
        mov     rax, [rsi+0x48]
        adc     rax, [rsi+0x90]
        mov     rbx, [rsi+0x50]
        adc     rbx, [rsi+0x98]
        mov     r8, [rsi+0x58]
        adc     r8, [rsi+0xa0]
        mov     r9, [rsi+0x60]
        adc     r9, [rsi+0xa8]
        mov     r10, [rsi+0x68]
        adc     r10, [rsi+0xb0]
        mov     r11, [rsi+0x70]
        adc     r11, [rsi+0xb8]
        mov     r12, [rsi+0x78]
        adc     r12, [rsi+0xc0]
        mov     r13, [rsi+0x80]
        adc     r13, [rsi+0xc8]
        mov     r14, [rsi+0x88]
        adc     r14, [rsi+0xd0]
        mov     rdx, 0x200
        and     rdx, r14
        cmp     rdx, 0x200
        sbb     rax, 0x0
        mov     [rsp+0x90], rax
        sbb     rbx, 0x0
        mov     [rsp+0x98], rbx
        sbb     r8, 0x0
        mov     [rsp+0xa0], r8
        sbb     r9, 0x0
        mov     [rsp+0xa8], r9
        sbb     r10, 0x0
        mov     [rsp+0xb0], r10
        sbb     r11, 0x0
        mov     [rsp+0xb8], r11
        sbb     r12, 0x0
        mov     [rsp+0xc0], r12
        sbb     r13, 0x0
        mov     [rsp+0xc8], r13
        sbb     r14, rdx
        mov     [rsp+0xd0], r14
        mov     rax, [rsi]
        sub     rax, [rsp]
        mov     rdx, [rsi+0x8]
        sbb     rdx, [rsp+0x8]
        mov     r8, [rsi+0x10]
        sbb     r8, [rsp+0x10]
        mov     r9, [rsi+0x18]
        sbb     r9, [rsp+0x18]
        mov     r10, [rsi+0x20]
        sbb     r10, [rsp+0x20]
        mov     r11, [rsi+0x28]
        sbb     r11, [rsp+0x28]
        mov     r12, [rsi+0x30]
        sbb     r12, [rsp+0x30]
        mov     r13, [rsi+0x38]
        sbb     r13, [rsp+0x38]
        mov     r14, [rsi+0x40]
        sbb     r14, [rsp+0x40]
        sbb     rax, 0x0
        mov     [rsp+0xd8], rax
        sbb     rdx, 0x0
        mov     [rsp+0xe0], rdx
        sbb     r8, 0x0
        mov     [rsp+0xe8], r8
        sbb     r9, 0x0
        mov     [rsp+0xf0], r9
        sbb     r10, 0x0
        mov     [rsp+0xf8], r10
        sbb     r11, 0x0
        mov     [rsp+0x100], r11
        sbb     r12, 0x0
        mov     [rsp+0x108], r12
        sbb     r13, 0x0
        mov     [rsp+0x110], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x118], r14
        xor     ecx, ecx
        mov     rdx, [rsi+0x48]
        mulx    rax, r9, [rsi+0x50]
        mov     [rsp+0x200], r9
        mulx    rbx, r10, [rsi+0x58]
        adcx    r10, rax
        mov     [rsp+0x208], r10
        mulx    rax, r11, [rsi+0x60]
        adcx    r11, rbx
        mulx    rbx, r12, [rsi+0x68]
        adcx    r12, rax
        mulx    rax, r13, [rsi+0x70]
        adcx    r13, rbx
        mulx    rbx, r14, [rsi+0x78]
        adcx    r14, rax
        mulx    r8, r15, [rsi+0x80]
        adcx    r15, rbx
        adcx    r8, rcx
        xor     ecx, ecx
        mov     rdx, [rsi+0x50]
        mulx    rbx, rax, [rsi+0x58]
        adcx    r11, rax
        adox    r12, rbx
        mov     [rsp+0x210], r11
        mulx    rbx, rax, [rsi+0x60]
        adcx    r12, rax
        adox    r13, rbx
        mov     [rsp+0x218], r12
        mulx    rbx, rax, [rsi+0x68]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+0x70]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0x78]
        adcx    r15, rax
        adox    r8, rbx
        mulx    r9, rax, [rsi+0x80]
        adcx    r8, rax
        adox    r9, rcx
        mov     rdx, [rsi+0x68]
        mulx    r10, rax, [rsi+0x70]
        adcx    r9, rax
        adox    r10, rcx
        adcx    r10, rcx
        xor     ecx, ecx
        mov     rdx, [rsi+0x58]
        mulx    rbx, rax, [rsi+0x60]
        adcx    r13, rax
        adox    r14, rbx
        mov     [rsp+0x220], r13
        mulx    rbx, rax, [rsi+0x68]
        adcx    r14, rax
        adox    r15, rbx
        mov     [rsp+0x228], r14
        mulx    rbx, rax, [rsi+0x70]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+0x78]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0x80]
        adcx    r9, rax
        adox    r10, rbx
        mov     rdx, [rsi+0x78]
        mulx    r11, rax, [rsi+0x68]
        adcx    r10, rax
        adox    r11, rcx
        mulx    r12, rax, [rsi+0x70]
        adcx    r11, rax
        adox    r12, rcx
        adcx    r12, rcx
        xor     ecx, ecx
        mov     rdx, [rsi+0x60]
        mulx    rbx, rax, [rsi+0x68]
        adcx    r15, rax
        adox    r8, rbx
        mov     [rsp+0x230], r15
        mulx    rbx, rax, [rsi+0x70]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0x78]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+0x80]
        adcx    r10, rax
        adox    r11, rbx
        mov     rdx, [rsi+0x80]
        mulx    rbx, rax, [rsi+0x68]
        adcx    r11, rax
        adox    r12, rbx
        mulx    r13, rax, [rsi+0x70]
        adcx    r12, rax
        adox    r13, rcx
        mulx    r14, rax, [rsi+0x78]
        adcx    r13, rax
        adox    r14, rcx
        adcx    r14, rcx
        xor     ecx, ecx
        mov     rdx, [rsi+0x48]
        mulx    rbx, rax, rdx
        mov     [rsp+0x1f8], rax
        mov     rax, [rsp+0x200]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x200], rax
        mov     rax, [rsp+0x208]
        mov     rdx, [rsi+0x50]
        mulx    rbx, rdx, rdx
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x208], rax
        mov     rax, [rsp+0x210]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x210], rax
        mov     rax, [rsp+0x218]
        mov     rdx, [rsi+0x58]
        mulx    rbx, rdx, rdx
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x218], rax
        mov     rax, [rsp+0x220]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x220], rax
        mov     rax, [rsp+0x228]
        mov     rdx, [rsi+0x60]
        mulx    rbx, rdx, rdx
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x228], rax
        mov     rax, [rsp+0x230]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x230], rax
        mov     rdx, [rsi+0x68]
        mulx    rbx, rdx, rdx
        adcx    r8, r8
        adox    r8, rdx
        adcx    r9, r9
        adox    r9, rbx
        mov     rdx, [rsi+0x70]
        mulx    rbx, rdx, rdx
        adcx    r10, r10
        adox    r10, rdx
        adcx    r11, r11
        adox    r11, rbx
        mov     rdx, [rsi+0x78]
        mulx    rbx, rdx, rdx
        adcx    r12, r12
        adox    r12, rdx
        adcx    r13, r13
        adox    r13, rbx
        mov     rdx, [rsi+0x80]
        mulx    r15, rdx, rdx
        adcx    r14, r14
        adox    r14, rdx
        adcx    r15, rcx
        adox    r15, rcx
        mov     rdx, [rsi+0x88]
        mov     rcx, rdx
        imul    rcx, rcx
        add     rdx, rdx
        mulx    rbx, rax, [rsi+0x48]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0x50]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+0x58]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+0x60]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+0x68]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+0x70]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+0x78]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0x80]
        adcx    r15, rax
        adox    rcx, rbx
        adc     rcx, 0x0
        mov     rax, r8
        and     rax, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rcx, 0x9
        shr     rcx, 0x9
        add     rcx, rax
        stc
        adc     r8, [rsp+0x1f8]
        adc     r9, [rsp+0x200]
        adc     r10, [rsp+0x208]
        adc     r11, [rsp+0x210]
        adc     r12, [rsp+0x218]
        adc     r13, [rsp+0x220]
        adc     r14, [rsp+0x228]
        adc     r15, [rsp+0x230]
        adc     rcx, 0xfffffffffffffe00
        cmc
        sbb     r8, 0x0
        mov     [rsp+0x120], r8
        sbb     r9, 0x0
        mov     [rsp+0x128], r9
        sbb     r10, 0x0
        mov     [rsp+0x130], r10
        sbb     r11, 0x0
        mov     [rsp+0x138], r11
        sbb     r12, 0x0
        mov     [rsp+0x140], r12
        sbb     r13, 0x0
        mov     [rsp+0x148], r13
        sbb     r14, 0x0
        mov     [rsp+0x150], r14
        sbb     r15, 0x0
        mov     [rsp+0x158], r15
        sbb     rcx, 0x0
        and     rcx, 0x1ff
        mov     [rsp+0x160], rcx
        xor     ecx, ecx
        mov     rdx, [rsp+0xd8]
        mulx    r9, r8, [rsp+0x48]
        mov     [rsp+0x1f8], r8
        mulx    r10, rbx, [rsp+0x50]
        adc     r9, rbx
        mulx    r11, rbx, [rsp+0x58]
        adc     r10, rbx
        mulx    r12, rbx, [rsp+0x60]
        adc     r11, rbx
        mulx    r13, rbx, [rsp+0x68]
        adc     r12, rbx
        mulx    r14, rbx, [rsp+0x70]
        adc     r13, rbx
        mulx    r15, rbx, [rsp+0x78]
        adc     r14, rbx
        mulx    r8, rbx, [rsp+0x80]
        adc     r15, rbx
        adc     r8, rcx
        mov     rdx, [rsp+0xe0]
        xor     ecx, ecx
        mulx    rbx, rax, [rsp+0x48]
        adcx    r9, rax
        adox    r10, rbx
        mov     [rsp+0x200], r9
        mulx    rbx, rax, [rsp+0x50]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsp+0x58]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsp+0x60]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsp+0x68]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsp+0x70]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0x78]
        adcx    r15, rax
        adox    r8, rbx
        mulx    r9, rax, [rsp+0x80]
        adcx    r8, rax
        adox    r9, rcx
        adc     r9, rcx
        mov     rdx, [rsp+0xe8]
        xor     ecx, ecx
        mulx    rbx, rax, [rsp+0x48]
        adcx    r10, rax
        adox    r11, rbx
        mov     [rsp+0x208], r10
        mulx    rbx, rax, [rsp+0x50]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsp+0x58]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsp+0x60]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsp+0x68]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0x70]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsp+0x78]
        adcx    r8, rax
        adox    r9, rbx
        mulx    r10, rax, [rsp+0x80]
        adcx    r9, rax
        adox    r10, rcx
        adc     r10, rcx
        mov     rdx, [rsp+0xf0]
        xor     ecx, ecx
        mulx    rbx, rax, [rsp+0x48]
        adcx    r11, rax
        adox    r12, rbx
        mov     [rsp+0x210], r11
        mulx    rbx, rax, [rsp+0x50]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsp+0x58]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsp+0x60]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0x68]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsp+0x70]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x78]
        adcx    r9, rax
        adox    r10, rbx
        mulx    r11, rax, [rsp+0x80]
        adcx    r10, rax
        adox    r11, rcx
        adc     r11, rcx
        mov     rdx, [rsp+0xf8]
        xor     ecx, ecx
        mulx    rbx, rax, [rsp+0x48]
        adcx    r12, rax
        adox    r13, rbx
        mov     [rsp+0x218], r12
        mulx    rbx, rax, [rsp+0x50]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsp+0x58]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0x60]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsp+0x68]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x70]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsp+0x78]
        adcx    r10, rax
        adox    r11, rbx
        mulx    r12, rax, [rsp+0x80]
        adcx    r11, rax
        adox    r12, rcx
        adc     r12, rcx
        mov     rdx, [rsp+0x100]
        xor     ecx, ecx
        mulx    rbx, rax, [rsp+0x48]
        adcx    r13, rax
        adox    r14, rbx
        mov     [rsp+0x220], r13
        mulx    rbx, rax, [rsp+0x50]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0x58]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsp+0x60]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x68]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsp+0x70]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsp+0x78]
        adcx    r11, rax
        adox    r12, rbx
        mulx    r13, rax, [rsp+0x80]
        adcx    r12, rax
        adox    r13, rcx
        adc     r13, rcx
        mov     rdx, [rsp+0x108]
        xor     ecx, ecx
        mulx    rbx, rax, [rsp+0x48]
        adcx    r14, rax
        adox    r15, rbx
        mov     [rsp+0x228], r14
        mulx    rbx, rax, [rsp+0x50]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsp+0x58]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x60]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsp+0x68]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsp+0x70]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsp+0x78]
        adcx    r12, rax
        adox    r13, rbx
        mulx    r14, rax, [rsp+0x80]
        adcx    r13, rax
        adox    r14, rcx
        adc     r14, rcx
        mov     rdx, [rsp+0x110]
        xor     ecx, ecx
        mulx    rbx, rax, [rsp+0x48]
        adcx    r15, rax
        adox    r8, rbx
        mov     [rsp+0x230], r15
        mulx    rbx, rax, [rsp+0x50]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x58]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsp+0x60]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsp+0x68]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsp+0x70]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsp+0x78]
        adcx    r13, rax
        adox    r14, rbx
        mulx    r15, rax, [rsp+0x80]
        adcx    r14, rax
        adox    r15, rcx
        adc     r15, rcx
        mov     rdx, [rsp+0x88]
        xor     ecx, ecx
        mulx    rbx, rax, [rsp+0xd8]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0xe0]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsp+0xe8]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsp+0xf0]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsp+0xf8]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsp+0x100]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsp+0x108]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0x110]
        adcx    r15, rax
        adox    rbx, rcx
        adc     rcx, rbx
        mov     rdx, [rsp+0x118]
        xor     eax, eax
        mulx    rbx, rax, [rsp+0x48]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x50]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsp+0x58]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsp+0x60]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsp+0x68]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsp+0x70]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsp+0x78]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0x80]
        adcx    r15, rax
        adox    rcx, rbx
        mulx    rbx, rax, [rsp+0x88]
        adc     rcx, rax
        mov     rax, r8
        and     rax, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rcx, 0x9
        shr     rcx, 0x9
        add     rcx, rax
        stc
        adc     r8, [rsp+0x1f8]
        adc     r9, [rsp+0x200]
        adc     r10, [rsp+0x208]
        adc     r11, [rsp+0x210]
        adc     r12, [rsp+0x218]
        adc     r13, [rsp+0x220]
        adc     r14, [rsp+0x228]
        adc     r15, [rsp+0x230]
        adc     rcx, 0xfffffffffffffe00
        cmc
        sbb     r8, 0x0
        mov     [rsp+0x48], r8
        sbb     r9, 0x0
        mov     [rsp+0x50], r9
        sbb     r10, 0x0
        mov     [rsp+0x58], r10
        sbb     r11, 0x0
        mov     [rsp+0x60], r11
        sbb     r12, 0x0
        mov     [rsp+0x68], r12
        sbb     r13, 0x0
        mov     [rsp+0x70], r13
        sbb     r14, 0x0
        mov     [rsp+0x78], r14
        sbb     r15, 0x0
        mov     [rsp+0x80], r15
        sbb     rcx, 0x0
        and     rcx, 0x1ff
        mov     [rsp+0x88], rcx
        xor     ecx, ecx
        mov     rdx, [rsp+0x120]
        mulx    r9, r8, [rsi]
        mov     [rsp+0x1f8], r8
        mulx    r10, rbx, [rsi+0x8]
        adc     r9, rbx
        mulx    r11, rbx, [rsi+0x10]
        adc     r10, rbx
        mulx    r12, rbx, [rsi+0x18]
        adc     r11, rbx
        mulx    r13, rbx, [rsi+0x20]
        adc     r12, rbx
        mulx    r14, rbx, [rsi+0x28]
        adc     r13, rbx
        mulx    r15, rbx, [rsi+0x30]
        adc     r14, rbx
        mulx    r8, rbx, [rsi+0x38]
        adc     r15, rbx
        adc     r8, rcx
        mov     rdx, [rsp+0x128]
        xor     ecx, ecx
        mulx    rbx, rax, [rsi]
        adcx    r9, rax
        adox    r10, rbx
        mov     [rsp+0x200], r9
        mulx    rbx, rax, [rsi+0x8]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0x30]
        adcx    r15, rax
        adox    r8, rbx
        mulx    r9, rax, [rsi+0x38]
        adcx    r8, rax
        adox    r9, rcx
        adc     r9, rcx
        mov     rdx, [rsp+0x130]
        xor     ecx, ecx
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mov     [rsp+0x208], r10
        mulx    rbx, rax, [rsi+0x8]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+0x30]
        adcx    r8, rax
        adox    r9, rbx
        mulx    r10, rax, [rsi+0x38]
        adcx    r9, rax
        adox    r10, rcx
        adc     r10, rcx
        mov     rdx, [rsp+0x138]
        xor     ecx, ecx
        mulx    rbx, rax, [rsi]
        adcx    r11, rax
        adox    r12, rbx
        mov     [rsp+0x210], r11
        mulx    rbx, rax, [rsi+0x8]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0x30]
        adcx    r9, rax
        adox    r10, rbx
        mulx    r11, rax, [rsi+0x38]
        adcx    r10, rax
        adox    r11, rcx
        adc     r11, rcx
        mov     rdx, [rsp+0x140]
        xor     ecx, ecx
        mulx    rbx, rax, [rsi]
        adcx    r12, rax
        adox    r13, rbx
        mov     [rsp+0x218], r12
        mulx    rbx, rax, [rsi+0x8]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+0x30]
        adcx    r10, rax
        adox    r11, rbx
        mulx    r12, rax, [rsi+0x38]
        adcx    r11, rax
        adox    r12, rcx
        adc     r12, rcx
        mov     rdx, [rsp+0x148]
        xor     ecx, ecx
        mulx    rbx, rax, [rsi]
        adcx    r13, rax
        adox    r14, rbx
        mov     [rsp+0x220], r13
        mulx    rbx, rax, [rsi+0x8]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+0x30]
        adcx    r11, rax
        adox    r12, rbx
        mulx    r13, rax, [rsi+0x38]
        adcx    r12, rax
        adox    r13, rcx
        adc     r13, rcx
        mov     rdx, [rsp+0x150]
        xor     ecx, ecx
        mulx    rbx, rax, [rsi]
        adcx    r14, rax
        adox    r15, rbx
        mov     [rsp+0x228], r14
        mulx    rbx, rax, [rsi+0x8]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+0x30]
        adcx    r12, rax
        adox    r13, rbx
        mulx    r14, rax, [rsi+0x38]
        adcx    r13, rax
        adox    r14, rcx
        adc     r14, rcx
        mov     rdx, [rsp+0x158]
        xor     ecx, ecx
        mulx    rbx, rax, [rsi]
        adcx    r15, rax
        adox    r8, rbx
        mov     [rsp+0x230], r15
        mulx    rbx, rax, [rsi+0x8]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+0x30]
        adcx    r13, rax
        adox    r14, rbx
        mulx    r15, rax, [rsi+0x38]
        adcx    r14, rax
        adox    r15, rcx
        adc     r15, rcx
        mov     rdx, [rsi+0x40]
        xor     ecx, ecx
        mulx    rbx, rax, [rsp+0x120]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x128]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsp+0x130]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsp+0x138]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsp+0x140]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsp+0x148]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsp+0x150]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0x158]
        adcx    r15, rax
        adox    rbx, rcx
        adc     rcx, rbx
        mov     rdx, [rsp+0x160]
        xor     eax, eax
        mulx    rbx, rax, [rsi]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0x8]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+0x30]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0x38]
        adcx    r15, rax
        adox    rcx, rbx
        mulx    rbx, rax, [rsi+0x40]
        adc     rcx, rax
        mov     rax, r8
        and     rax, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rcx, 0x9
        shr     rcx, 0x9
        add     rcx, rax
        add     r8, [rsp+0x1f8]
        mov     [rsp+0xd8], r8
        adc     r9, [rsp+0x200]
        mov     [rsp+0xe0], r9
        adc     r10, [rsp+0x208]
        mov     [rsp+0xe8], r10
        adc     r11, [rsp+0x210]
        mov     [rsp+0xf0], r11
        adc     r12, [rsp+0x218]
        mov     [rsp+0xf8], r12
        adc     r13, [rsp+0x220]
        mov     [rsp+0x100], r13
        adc     r14, [rsp+0x228]
        mov     [rsp+0x108], r14
        adc     r15, [rsp+0x230]
        mov     [rsp+0x110], r15
        adc     rcx, 0x0
        mov     [rsp+0x118], rcx
        xor     ecx, ecx
        mov     rdx, [rsp+0x48]
        mulx    rax, r9, [rsp+0x50]
        mov     [rsp+0x200], r9
        mulx    rbx, r10, [rsp+0x58]
        adcx    r10, rax
        mov     [rsp+0x208], r10
        mulx    rax, r11, [rsp+0x60]
        adcx    r11, rbx
        mulx    rbx, r12, [rsp+0x68]
        adcx    r12, rax
        mulx    rax, r13, [rsp+0x70]
        adcx    r13, rbx
        mulx    rbx, r14, [rsp+0x78]
        adcx    r14, rax
        mulx    r8, r15, [rsp+0x80]
        adcx    r15, rbx
        adcx    r8, rcx
        xor     ecx, ecx
        mov     rdx, [rsp+0x50]
        mulx    rbx, rax, [rsp+0x58]
        adcx    r11, rax
        adox    r12, rbx
        mov     [rsp+0x210], r11
        mulx    rbx, rax, [rsp+0x60]
        adcx    r12, rax
        adox    r13, rbx
        mov     [rsp+0x218], r12
        mulx    rbx, rax, [rsp+0x68]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsp+0x70]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0x78]
        adcx    r15, rax
        adox    r8, rbx
        mulx    r9, rax, [rsp+0x80]
        adcx    r8, rax
        adox    r9, rcx
        mov     rdx, [rsp+0x68]
        mulx    r10, rax, [rsp+0x70]
        adcx    r9, rax
        adox    r10, rcx
        adcx    r10, rcx
        xor     ecx, ecx
        mov     rdx, [rsp+0x58]
        mulx    rbx, rax, [rsp+0x60]
        adcx    r13, rax
        adox    r14, rbx
        mov     [rsp+0x220], r13
        mulx    rbx, rax, [rsp+0x68]
        adcx    r14, rax
        adox    r15, rbx
        mov     [rsp+0x228], r14
        mulx    rbx, rax, [rsp+0x70]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsp+0x78]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x80]
        adcx    r9, rax
        adox    r10, rbx
        mov     rdx, [rsp+0x78]
        mulx    r11, rax, [rsp+0x68]
        adcx    r10, rax
        adox    r11, rcx
        mulx    r12, rax, [rsp+0x70]
        adcx    r11, rax
        adox    r12, rcx
        adcx    r12, rcx
        xor     ecx, ecx
        mov     rdx, [rsp+0x60]
        mulx    rbx, rax, [rsp+0x68]
        adcx    r15, rax
        adox    r8, rbx
        mov     [rsp+0x230], r15
        mulx    rbx, rax, [rsp+0x70]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x78]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsp+0x80]
        adcx    r10, rax
        adox    r11, rbx
        mov     rdx, [rsp+0x80]
        mulx    rbx, rax, [rsp+0x68]
        adcx    r11, rax
        adox    r12, rbx
        mulx    r13, rax, [rsp+0x70]
        adcx    r12, rax
        adox    r13, rcx
        mulx    r14, rax, [rsp+0x78]
        adcx    r13, rax
        adox    r14, rcx
        adcx    r14, rcx
        xor     ecx, ecx
        mov     rdx, [rsp+0x48]
        mulx    rbx, rax, rdx
        mov     [rsp+0x1f8], rax
        mov     rax, [rsp+0x200]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x200], rax
        mov     rax, [rsp+0x208]
        mov     rdx, [rsp+0x50]
        mulx    rbx, rdx, rdx
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x208], rax
        mov     rax, [rsp+0x210]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x210], rax
        mov     rax, [rsp+0x218]
        mov     rdx, [rsp+0x58]
        mulx    rbx, rdx, rdx
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x218], rax
        mov     rax, [rsp+0x220]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x220], rax
        mov     rax, [rsp+0x228]
        mov     rdx, [rsp+0x60]
        mulx    rbx, rdx, rdx
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x228], rax
        mov     rax, [rsp+0x230]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x230], rax
        mov     rdx, [rsp+0x68]
        mulx    rbx, rdx, rdx
        adcx    r8, r8
        adox    r8, rdx
        adcx    r9, r9
        adox    r9, rbx
        mov     rdx, [rsp+0x70]
        mulx    rbx, rdx, rdx
        adcx    r10, r10
        adox    r10, rdx
        adcx    r11, r11
        adox    r11, rbx
        mov     rdx, [rsp+0x78]
        mulx    rbx, rdx, rdx
        adcx    r12, r12
        adox    r12, rdx
        adcx    r13, r13
        adox    r13, rbx
        mov     rdx, [rsp+0x80]
        mulx    r15, rdx, rdx
        adcx    r14, r14
        adox    r14, rdx
        adcx    r15, rcx
        adox    r15, rcx
        mov     rdx, [rsp+0x88]
        mov     rcx, rdx
        imul    rcx, rcx
        add     rdx, rdx
        mulx    rbx, rax, [rsp+0x48]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x50]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsp+0x58]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsp+0x60]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsp+0x68]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsp+0x70]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsp+0x78]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0x80]
        adcx    r15, rax
        adox    rcx, rbx
        adc     rcx, 0x0
        mov     rax, r8
        and     rax, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rcx, 0x9
        shr     rcx, 0x9
        add     rcx, rax
        stc
        adc     r8, [rsp+0x1f8]
        adc     r9, [rsp+0x200]
        adc     r10, [rsp+0x208]
        adc     r11, [rsp+0x210]
        adc     r12, [rsp+0x218]
        adc     r13, [rsp+0x220]
        adc     r14, [rsp+0x228]
        adc     r15, [rsp+0x230]
        adc     rcx, 0xfffffffffffffe00
        cmc
        sbb     r8, 0x0
        mov     [rsp+0x168], r8
        sbb     r9, 0x0
        mov     [rsp+0x170], r9
        sbb     r10, 0x0
        mov     [rsp+0x178], r10
        sbb     r11, 0x0
        mov     [rsp+0x180], r11
        sbb     r12, 0x0
        mov     [rsp+0x188], r12
        sbb     r13, 0x0
        mov     [rsp+0x190], r13
        sbb     r14, 0x0
        mov     [rsp+0x198], r14
        sbb     r15, 0x0
        mov     [rsp+0x1a0], r15
        sbb     rcx, 0x0
        and     rcx, 0x1ff
        mov     [rsp+0x1a8], rcx
        xor     ecx, ecx
        mov     rdx, [rsp+0x90]
        mulx    rax, r9, [rsp+0x98]
        mov     [rsp+0x200], r9
        mulx    rbx, r10, [rsp+0xa0]
        adcx    r10, rax
        mov     [rsp+0x208], r10
        mulx    rax, r11, [rsp+0xa8]
        adcx    r11, rbx
        mulx    rbx, r12, [rsp+0xb0]
        adcx    r12, rax
        mulx    rax, r13, [rsp+0xb8]
        adcx    r13, rbx
        mulx    rbx, r14, [rsp+0xc0]
        adcx    r14, rax
        mulx    r8, r15, [rsp+0xc8]
        adcx    r15, rbx
        adcx    r8, rcx
        xor     ecx, ecx
        mov     rdx, [rsp+0x98]
        mulx    rbx, rax, [rsp+0xa0]
        adcx    r11, rax
        adox    r12, rbx
        mov     [rsp+0x210], r11
        mulx    rbx, rax, [rsp+0xa8]
        adcx    r12, rax
        adox    r13, rbx
        mov     [rsp+0x218], r12
        mulx    rbx, rax, [rsp+0xb0]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsp+0xb8]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0xc0]
        adcx    r15, rax
        adox    r8, rbx
        mulx    r9, rax, [rsp+0xc8]
        adcx    r8, rax
        adox    r9, rcx
        mov     rdx, [rsp+0xb0]
        mulx    r10, rax, [rsp+0xb8]
        adcx    r9, rax
        adox    r10, rcx
        adcx    r10, rcx
        xor     ecx, ecx
        mov     rdx, [rsp+0xa0]
        mulx    rbx, rax, [rsp+0xa8]
        adcx    r13, rax
        adox    r14, rbx
        mov     [rsp+0x220], r13
        mulx    rbx, rax, [rsp+0xb0]
        adcx    r14, rax
        adox    r15, rbx
        mov     [rsp+0x228], r14
        mulx    rbx, rax, [rsp+0xb8]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsp+0xc0]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0xc8]
        adcx    r9, rax
        adox    r10, rbx
        mov     rdx, [rsp+0xc0]
        mulx    r11, rax, [rsp+0xb0]
        adcx    r10, rax
        adox    r11, rcx
        mulx    r12, rax, [rsp+0xb8]
        adcx    r11, rax
        adox    r12, rcx
        adcx    r12, rcx
        xor     ecx, ecx
        mov     rdx, [rsp+0xa8]
        mulx    rbx, rax, [rsp+0xb0]
        adcx    r15, rax
        adox    r8, rbx
        mov     [rsp+0x230], r15
        mulx    rbx, rax, [rsp+0xb8]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0xc0]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsp+0xc8]
        adcx    r10, rax
        adox    r11, rbx
        mov     rdx, [rsp+0xc8]
        mulx    rbx, rax, [rsp+0xb0]
        adcx    r11, rax
        adox    r12, rbx
        mulx    r13, rax, [rsp+0xb8]
        adcx    r12, rax
        adox    r13, rcx
        mulx    r14, rax, [rsp+0xc0]
        adcx    r13, rax
        adox    r14, rcx
        adcx    r14, rcx
        xor     ecx, ecx
        mov     rdx, [rsp+0x90]
        mulx    rbx, rax, rdx
        mov     [rsp+0x1f8], rax
        mov     rax, [rsp+0x200]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x200], rax
        mov     rax, [rsp+0x208]
        mov     rdx, [rsp+0x98]
        mulx    rbx, rdx, rdx
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x208], rax
        mov     rax, [rsp+0x210]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x210], rax
        mov     rax, [rsp+0x218]
        mov     rdx, [rsp+0xa0]
        mulx    rbx, rdx, rdx
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x218], rax
        mov     rax, [rsp+0x220]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x220], rax
        mov     rax, [rsp+0x228]
        mov     rdx, [rsp+0xa8]
        mulx    rbx, rdx, rdx
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x228], rax
        mov     rax, [rsp+0x230]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x230], rax
        mov     rdx, [rsp+0xb0]
        mulx    rbx, rdx, rdx
        adcx    r8, r8
        adox    r8, rdx
        adcx    r9, r9
        adox    r9, rbx
        mov     rdx, [rsp+0xb8]
        mulx    rbx, rdx, rdx
        adcx    r10, r10
        adox    r10, rdx
        adcx    r11, r11
        adox    r11, rbx
        mov     rdx, [rsp+0xc0]
        mulx    rbx, rdx, rdx
        adcx    r12, r12
        adox    r12, rdx
        adcx    r13, r13
        adox    r13, rbx
        mov     rdx, [rsp+0xc8]
        mulx    r15, rdx, rdx
        adcx    r14, r14
        adox    r14, rdx
        adcx    r15, rcx
        adox    r15, rcx
        mov     rdx, [rsp+0xd0]
        mov     rcx, rdx
        imul    rcx, rcx
        add     rdx, rdx
        mulx    rbx, rax, [rsp+0x90]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x98]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsp+0xa0]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsp+0xa8]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsp+0xb0]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsp+0xb8]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsp+0xc0]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0xc8]
        adcx    r15, rax
        adox    rcx, rbx
        adc     rcx, 0x0
        mov     rax, r8
        and     rax, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rcx, 0x9
        shr     rcx, 0x9
        add     rcx, rax
        add     r8, [rsp+0x1f8]
        mov     [rsp+0x90], r8
        adc     r9, [rsp+0x200]
        mov     [rsp+0x98], r9
        adc     r10, [rsp+0x208]
        mov     [rsp+0xa0], r10
        adc     r11, [rsp+0x210]
        mov     [rsp+0xa8], r11
        adc     r12, [rsp+0x218]
        mov     [rsp+0xb0], r12
        adc     r13, [rsp+0x220]
        mov     [rsp+0xb8], r13
        adc     r14, [rsp+0x228]
        mov     [rsp+0xc0], r14
        adc     r15, [rsp+0x230]
        mov     [rsp+0xc8], r15
        adc     rcx, 0x0
        mov     [rsp+0xd0], rcx
        mov     rdx, 0x9
        mov     rbx, [rsp+0x1a8]
        xor     rbx, 0x1ff
        mov     rax, [rsp+0x168]
        not     rax
        mulx    r9, r8, rax
        mov     rax, [rsp+0x170]
        not     rax
        mulx    r10, rax, rax
        add     r9, rax
        mov     rax, [rsp+0x178]
        not     rax
        mulx    r11, rax, rax
        adc     r10, rax
        mov     rax, [rsp+0x180]
        not     rax
        mulx    r12, rax, rax
        adc     r11, rax
        mov     rax, [rsp+0x188]
        not     rax
        mulx    r13, rax, rax
        adc     r12, rax
        mov     rax, [rsp+0x190]
        not     rax
        mulx    r14, rax, rax
        adc     r13, rax
        mov     rax, [rsp+0x198]
        not     rax
        mulx    r15, rax, rax
        adc     r14, rax
        mov     rax, [rsp+0x1a0]
        not     rax
        mulx    rcx, rax, rax
        adc     r15, rax
        mulx    rax, rbx, rbx
        adc     rbx, rcx
        xor     eax, eax
        mov     rdx, 0xc
        mulx    rcx, rax, [rsp+0xd8]
        adcx    r8, rax
        adox    r9, rcx
        mulx    rcx, rax, [rsp+0xe0]
        adcx    r9, rax
        adox    r10, rcx
        mulx    rcx, rax, [rsp+0xe8]
        adcx    r10, rax
        adox    r11, rcx
        mulx    rcx, rax, [rsp+0xf0]
        adcx    r11, rax
        adox    r12, rcx
        mulx    rcx, rax, [rsp+0xf8]
        adcx    r12, rax
        adox    r13, rcx
        mulx    rcx, rax, [rsp+0x100]
        adcx    r13, rax
        adox    r14, rcx
        mulx    rcx, rax, [rsp+0x108]
        adcx    r14, rax
        adox    r15, rcx
        mulx    rcx, rax, [rsp+0x110]
        adcx    r15, rax
        adox    rbx, rcx
        mulx    rcx, rax, [rsp+0x118]
        adcx    rbx, rax
        mov     rax, r9
        and     rax, r10
        and     rax, r11
        and     rax, r12
        and     rax, r13
        and     rax, r14
        and     rax, r15
        mov     rdx, rbx
        shr     rdx, 0x9
        or      rbx, 0xfffffffffffffe00
        lea     rcx, [rdx+0x1]
        add     rcx, r8
        mov     ecx, 0x0
        adc     rax, rcx
        mov     rax, rbx
        adc     rax, rcx
        adc     r8, rdx
        mov     [rsp+0x168], r8
        adc     r9, rcx
        mov     [rsp+0x170], r9
        adc     r10, rcx
        mov     [rsp+0x178], r10
        adc     r11, rcx
        mov     [rsp+0x180], r11
        adc     r12, rcx
        mov     [rsp+0x188], r12
        adc     r13, rcx
        mov     [rsp+0x190], r13
        adc     r14, rcx
        mov     [rsp+0x198], r14
        adc     r15, rcx
        mov     [rsp+0x1a0], r15
        adc     rbx, rcx
        and     rbx, 0x1ff
        mov     [rsp+0x1a8], rbx
        xor     ecx, ecx
        mov     rdx, [rsp+0x120]
        mulx    rax, r9, [rsp+0x128]
        mov     [rsp+0x200], r9
        mulx    rbx, r10, [rsp+0x130]
        adcx    r10, rax
        mov     [rsp+0x208], r10
        mulx    rax, r11, [rsp+0x138]
        adcx    r11, rbx
        mulx    rbx, r12, [rsp+0x140]
        adcx    r12, rax
        mulx    rax, r13, [rsp+0x148]
        adcx    r13, rbx
        mulx    rbx, r14, [rsp+0x150]
        adcx    r14, rax
        mulx    r8, r15, [rsp+0x158]
        adcx    r15, rbx
        adcx    r8, rcx
        xor     ecx, ecx
        mov     rdx, [rsp+0x128]
        mulx    rbx, rax, [rsp+0x130]
        adcx    r11, rax
        adox    r12, rbx
        mov     [rsp+0x210], r11
        mulx    rbx, rax, [rsp+0x138]
        adcx    r12, rax
        adox    r13, rbx
        mov     [rsp+0x218], r12
        mulx    rbx, rax, [rsp+0x140]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsp+0x148]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0x150]
        adcx    r15, rax
        adox    r8, rbx
        mulx    r9, rax, [rsp+0x158]
        adcx    r8, rax
        adox    r9, rcx
        mov     rdx, [rsp+0x140]
        mulx    r10, rax, [rsp+0x148]
        adcx    r9, rax
        adox    r10, rcx
        adcx    r10, rcx
        xor     ecx, ecx
        mov     rdx, [rsp+0x130]
        mulx    rbx, rax, [rsp+0x138]
        adcx    r13, rax
        adox    r14, rbx
        mov     [rsp+0x220], r13
        mulx    rbx, rax, [rsp+0x140]
        adcx    r14, rax
        adox    r15, rbx
        mov     [rsp+0x228], r14
        mulx    rbx, rax, [rsp+0x148]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsp+0x150]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x158]
        adcx    r9, rax
        adox    r10, rbx
        mov     rdx, [rsp+0x150]
        mulx    r11, rax, [rsp+0x140]
        adcx    r10, rax
        adox    r11, rcx
        mulx    r12, rax, [rsp+0x148]
        adcx    r11, rax
        adox    r12, rcx
        adcx    r12, rcx
        xor     ecx, ecx
        mov     rdx, [rsp+0x138]
        mulx    rbx, rax, [rsp+0x140]
        adcx    r15, rax
        adox    r8, rbx
        mov     [rsp+0x230], r15
        mulx    rbx, rax, [rsp+0x148]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x150]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsp+0x158]
        adcx    r10, rax
        adox    r11, rbx
        mov     rdx, [rsp+0x158]
        mulx    rbx, rax, [rsp+0x140]
        adcx    r11, rax
        adox    r12, rbx
        mulx    r13, rax, [rsp+0x148]
        adcx    r12, rax
        adox    r13, rcx
        mulx    r14, rax, [rsp+0x150]
        adcx    r13, rax
        adox    r14, rcx
        adcx    r14, rcx
        xor     ecx, ecx
        mov     rdx, [rsp+0x120]
        mulx    rbx, rax, rdx
        mov     [rsp+0x1f8], rax
        mov     rax, [rsp+0x200]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x200], rax
        mov     rax, [rsp+0x208]
        mov     rdx, [rsp+0x128]
        mulx    rbx, rdx, rdx
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x208], rax
        mov     rax, [rsp+0x210]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x210], rax
        mov     rax, [rsp+0x218]
        mov     rdx, [rsp+0x130]
        mulx    rbx, rdx, rdx
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x218], rax
        mov     rax, [rsp+0x220]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x220], rax
        mov     rax, [rsp+0x228]
        mov     rdx, [rsp+0x138]
        mulx    rbx, rdx, rdx
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x228], rax
        mov     rax, [rsp+0x230]
        adcx    rax, rax
        adox    rax, rbx
        mov     [rsp+0x230], rax
        mov     rdx, [rsp+0x140]
        mulx    rbx, rdx, rdx
        adcx    r8, r8
        adox    r8, rdx
        adcx    r9, r9
        adox    r9, rbx
        mov     rdx, [rsp+0x148]
        mulx    rbx, rdx, rdx
        adcx    r10, r10
        adox    r10, rdx
        adcx    r11, r11
        adox    r11, rbx
        mov     rdx, [rsp+0x150]
        mulx    rbx, rdx, rdx
        adcx    r12, r12
        adox    r12, rdx
        adcx    r13, r13
        adox    r13, rbx
        mov     rdx, [rsp+0x158]
        mulx    r15, rdx, rdx
        adcx    r14, r14
        adox    r14, rdx
        adcx    r15, rcx
        adox    r15, rcx
        mov     rdx, [rsp+0x160]
        mov     rcx, rdx
        imul    rcx, rcx
        add     rdx, rdx
        mulx    rbx, rax, [rsp+0x120]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x128]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsp+0x130]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsp+0x138]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsp+0x140]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsp+0x148]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsp+0x150]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0x158]
        adcx    r15, rax
        adox    rcx, rbx
        adc     rcx, 0x0
        mov     rax, r8
        and     rax, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rcx, 0x9
        shr     rcx, 0x9
        add     rcx, rax
        stc
        adc     r8, [rsp+0x1f8]
        adc     r9, [rsp+0x200]
        adc     r10, [rsp+0x208]
        adc     r11, [rsp+0x210]
        adc     r12, [rsp+0x218]
        adc     r13, [rsp+0x220]
        adc     r14, [rsp+0x228]
        adc     r15, [rsp+0x230]
        adc     rcx, 0xfffffffffffffe00
        cmc
        sbb     r8, 0x0
        mov     [rsp+0x1b0], r8
        sbb     r9, 0x0
        mov     [rsp+0x1b8], r9
        sbb     r10, 0x0
        mov     [rsp+0x1c0], r10
        sbb     r11, 0x0
        mov     [rsp+0x1c8], r11
        sbb     r12, 0x0
        mov     [rsp+0x1d0], r12
        sbb     r13, 0x0
        mov     [rsp+0x1d8], r13
        sbb     r14, 0x0
        mov     [rsp+0x1e0], r14
        sbb     r15, 0x0
        mov     [rsp+0x1e8], r15
        sbb     rcx, 0x0
        and     rcx, 0x1ff
        mov     [rsp+0x1f0], rcx
        xor     eax, eax
        mov     r8, [rsp+0x90]
        mov     rax, [rsp]
        not     rax
        mov     rdx, [rsp+0x120]
        not     rdx
        adcx    r8, rax
        adox    r8, rdx
        mov     r9, [rsp+0x98]
        mov     rax, [rsp+0x8]
        not     rax
        mov     rdx, [rsp+0x128]
        not     rdx
        adcx    r9, rax
        adox    r9, rdx
        mov     r10, [rsp+0xa0]
        mov     rax, [rsp+0x10]
        not     rax
        mov     rdx, [rsp+0x130]
        not     rdx
        adcx    r10, rax
        adox    r10, rdx
        mov     r11, [rsp+0xa8]
        mov     rax, [rsp+0x18]
        not     rax
        mov     rdx, [rsp+0x138]
        not     rdx
        adcx    r11, rax
        adox    r11, rdx
        mov     r12, [rsp+0xb0]
        mov     rax, [rsp+0x20]
        not     rax
        mov     rdx, [rsp+0x140]
        not     rdx
        adcx    r12, rax
        adox    r12, rdx
        mov     r13, [rsp+0xb8]
        mov     rax, [rsp+0x28]
        not     rax
        mov     rdx, [rsp+0x148]
        not     rdx
        adcx    r13, rax
        adox    r13, rdx
        mov     r14, [rsp+0xc0]
        mov     rax, [rsp+0x30]
        not     rax
        mov     rdx, [rsp+0x150]
        not     rdx
        adcx    r14, rax
        adox    r14, rdx
        mov     r15, [rsp+0xc8]
        mov     rax, [rsp+0x38]
        not     rax
        mov     rdx, [rsp+0x158]
        not     rdx
        adcx    r15, rax
        adox    r15, rdx
        mov     rbx, [rsp+0xd0]
        mov     rax, [rsp+0x40]
        not     rax
        mov     rdx, [rsp+0x160]
        not     rdx
        adcx    rbx, rax
        adox    rbx, rdx
        lea     rbx, [rbx+0x400]
        mov     rax, r9
        and     rax, r10
        and     rax, r11
        and     rax, r12
        and     rax, r13
        and     rax, r14
        and     rax, r15
        mov     rdx, rbx
        shr     rdx, 0x9
        or      rbx, 0xfffffffffffffe00
        lea     rcx, [rdx+0x1]
        add     rcx, r8
        mov     ecx, 0x0
        adc     rax, rcx
        mov     rax, rbx
        adc     rax, rcx
        adc     r8, rdx
        mov     [rdi+0x90], r8
        adc     r9, rcx
        mov     [rdi+0x98], r9
        adc     r10, rcx
        mov     [rdi+0xa0], r10
        adc     r11, rcx
        mov     [rdi+0xa8], r11
        adc     r12, rcx
        mov     [rdi+0xb0], r12
        adc     r13, rcx
        mov     [rdi+0xb8], r13
        adc     r14, rcx
        mov     [rdi+0xc0], r14
        adc     r15, rcx
        mov     [rdi+0xc8], r15
        adc     rbx, rcx
        and     rbx, 0x1ff
        mov     [rdi+0xd0], rbx
        xor     ecx, ecx
        mov     rdx, [rsp+0x48]
        mulx    r9, r8, [rsp+0x168]
        mov     [rsp+0x1f8], r8
        mulx    r10, rbx, [rsp+0x170]
        adc     r9, rbx
        mulx    r11, rbx, [rsp+0x178]
        adc     r10, rbx
        mulx    r12, rbx, [rsp+0x180]
        adc     r11, rbx
        mulx    r13, rbx, [rsp+0x188]
        adc     r12, rbx
        mulx    r14, rbx, [rsp+0x190]
        adc     r13, rbx
        mulx    r15, rbx, [rsp+0x198]
        adc     r14, rbx
        mulx    r8, rbx, [rsp+0x1a0]
        adc     r15, rbx
        adc     r8, rcx
        mov     rdx, [rsp+0x50]
        xor     ecx, ecx
        mulx    rbx, rax, [rsp+0x168]
        adcx    r9, rax
        adox    r10, rbx
        mov     [rsp+0x200], r9
        mulx    rbx, rax, [rsp+0x170]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsp+0x178]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsp+0x180]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsp+0x188]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsp+0x190]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0x198]
        adcx    r15, rax
        adox    r8, rbx
        mulx    r9, rax, [rsp+0x1a0]
        adcx    r8, rax
        adox    r9, rcx
        adc     r9, rcx
        mov     rdx, [rsp+0x58]
        xor     ecx, ecx
        mulx    rbx, rax, [rsp+0x168]
        adcx    r10, rax
        adox    r11, rbx
        mov     [rsp+0x208], r10
        mulx    rbx, rax, [rsp+0x170]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsp+0x178]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsp+0x180]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsp+0x188]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0x190]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsp+0x198]
        adcx    r8, rax
        adox    r9, rbx
        mulx    r10, rax, [rsp+0x1a0]
        adcx    r9, rax
        adox    r10, rcx
        adc     r10, rcx
        mov     rdx, [rsp+0x60]
        xor     ecx, ecx
        mulx    rbx, rax, [rsp+0x168]
        adcx    r11, rax
        adox    r12, rbx
        mov     [rsp+0x210], r11
        mulx    rbx, rax, [rsp+0x170]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsp+0x178]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsp+0x180]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0x188]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsp+0x190]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x198]
        adcx    r9, rax
        adox    r10, rbx
        mulx    r11, rax, [rsp+0x1a0]
        adcx    r10, rax
        adox    r11, rcx
        adc     r11, rcx
        mov     rdx, [rsp+0x68]
        xor     ecx, ecx
        mulx    rbx, rax, [rsp+0x168]
        adcx    r12, rax
        adox    r13, rbx
        mov     [rsp+0x218], r12
        mulx    rbx, rax, [rsp+0x170]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsp+0x178]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0x180]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsp+0x188]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x190]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsp+0x198]
        adcx    r10, rax
        adox    r11, rbx
        mulx    r12, rax, [rsp+0x1a0]
        adcx    r11, rax
        adox    r12, rcx
        adc     r12, rcx
        mov     rdx, [rsp+0x70]
        xor     ecx, ecx
        mulx    rbx, rax, [rsp+0x168]
        adcx    r13, rax
        adox    r14, rbx
        mov     [rsp+0x220], r13
        mulx    rbx, rax, [rsp+0x170]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0x178]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsp+0x180]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x188]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsp+0x190]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsp+0x198]
        adcx    r11, rax
        adox    r12, rbx
        mulx    r13, rax, [rsp+0x1a0]
        adcx    r12, rax
        adox    r13, rcx
        adc     r13, rcx
        mov     rdx, [rsp+0x78]
        xor     ecx, ecx
        mulx    rbx, rax, [rsp+0x168]
        adcx    r14, rax
        adox    r15, rbx
        mov     [rsp+0x228], r14
        mulx    rbx, rax, [rsp+0x170]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsp+0x178]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x180]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsp+0x188]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsp+0x190]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsp+0x198]
        adcx    r12, rax
        adox    r13, rbx
        mulx    r14, rax, [rsp+0x1a0]
        adcx    r13, rax
        adox    r14, rcx
        adc     r14, rcx
        mov     rdx, [rsp+0x80]
        xor     ecx, ecx
        mulx    rbx, rax, [rsp+0x168]
        adcx    r15, rax
        adox    r8, rbx
        mov     [rsp+0x230], r15
        mulx    rbx, rax, [rsp+0x170]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x178]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsp+0x180]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsp+0x188]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsp+0x190]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsp+0x198]
        adcx    r13, rax
        adox    r14, rbx
        mulx    r15, rax, [rsp+0x1a0]
        adcx    r14, rax
        adox    r15, rcx
        adc     r15, rcx
        mov     rdx, [rsp+0x1a8]
        xor     ecx, ecx
        mulx    rbx, rax, [rsp+0x48]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x50]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsp+0x58]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsp+0x60]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsp+0x68]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsp+0x70]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsp+0x78]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0x80]
        adcx    r15, rax
        adox    rbx, rcx
        adc     rcx, rbx
        mov     rdx, [rsp+0x88]
        xor     eax, eax
        mulx    rbx, rax, [rsp+0x168]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsp+0x170]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsp+0x178]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsp+0x180]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsp+0x188]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsp+0x190]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsp+0x198]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsp+0x1a0]
        adcx    r15, rax
        adox    rcx, rbx
        mulx    rbx, rax, [rsp+0x1a8]
        adc     rcx, rax
        mov     rax, r8
        and     rax, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rcx, 0x9
        shr     rcx, 0x9
        add     rcx, rax
        add     r8, [rsp+0x1f8]
        mov     [rsp], r8
        adc     r9, [rsp+0x200]
        mov     [rsp+0x8], r9
        adc     r10, [rsp+0x208]
        mov     [rsp+0x10], r10
        adc     r11, [rsp+0x210]
        mov     [rsp+0x18], r11
        adc     r12, [rsp+0x218]
        mov     [rsp+0x20], r12
        adc     r13, [rsp+0x220]
        mov     [rsp+0x28], r13
        adc     r14, [rsp+0x228]
        mov     [rsp+0x30], r14
        adc     r15, [rsp+0x230]
        mov     [rsp+0x38], r15
        adc     rcx, 0x0
        mov     [rsp+0x40], rcx
        mov     rbx, [rsp+0x118]
        mov     r15, [rsp+0x110]
        shld    rbx, r15, 0x2
        mov     r14, [rsp+0x108]
        shld    r15, r14, 0x2
        mov     r13, [rsp+0x100]
        shld    r14, r13, 0x2
        mov     r12, [rsp+0xf8]
        shld    r13, r12, 0x2
        mov     r11, [rsp+0xf0]
        shld    r12, r11, 0x2
        mov     r10, [rsp+0xe8]
        shld    r11, r10, 0x2
        mov     r9, [rsp+0xe0]
        shld    r10, r9, 0x2
        mov     r8, [rsp+0xd8]
        shld    r9, r8, 0x2
        shl     r8, 0x2
        mov     rcx, [rsp+0x1a8]
        xor     rcx, 0x1ff
        mov     rax, [rsp+0x168]
        not     rax
        add     r8, rax
        mov     rax, [rsp+0x170]
        not     rax
        adc     r9, rax
        mov     rax, [rsp+0x178]
        not     rax
        adc     r10, rax
        mov     rax, [rsp+0x180]
        not     rax
        adc     r11, rax
        mov     rax, [rsp+0x188]
        not     rax
        adc     r12, rax
        mov     rax, [rsp+0x190]
        not     rax
        adc     r13, rax
        mov     rax, [rsp+0x198]
        not     rax
        adc     r14, rax
        mov     rax, [rsp+0x1a0]
        not     rax
        adc     r15, rax
        adc     rbx, rcx
        mov     rax, r9
        and     rax, r10
        and     rax, r11
        and     rax, r12
        and     rax, r13
        and     rax, r14
        and     rax, r15
        mov     rdx, rbx
        shr     rdx, 0x9
        or      rbx, 0xfffffffffffffe00
        lea     rcx, [rdx+0x1]
        add     rcx, r8
        mov     ecx, 0x0
        adc     rax, rcx
        mov     rax, rbx
        adc     rax, rcx
        adc     r8, rdx
        mov     [rdi], r8
        adc     r9, rcx
        mov     [rdi+0x8], r9
        adc     r10, rcx
        mov     [rdi+0x10], r10
        adc     r11, rcx
        mov     [rdi+0x18], r11
        adc     r12, rcx
        mov     [rdi+0x20], r12
        adc     r13, rcx
        mov     [rdi+0x28], r13
        adc     r14, rcx
        mov     [rdi+0x30], r14
        adc     r15, rcx
        mov     [rdi+0x38], r15
        adc     rbx, rcx
        and     rbx, 0x1ff
        mov     [rdi+0x40], rbx
        mov     rbx, [rsp+0x1f0]
        xor     rbx, 0x1ff
        mov     r15, [rsp+0x1e8]
        not     r15
        shld    rbx, r15, 0x3
        mov     r14, [rsp+0x1e0]
        not     r14
        shld    r15, r14, 0x3
        mov     r13, [rsp+0x1d8]
        not     r13
        shld    r14, r13, 0x3
        mov     r12, [rsp+0x1d0]
        not     r12
        shld    r13, r12, 0x3
        mov     r11, [rsp+0x1c8]
        not     r11
        shld    r12, r11, 0x3
        mov     r10, [rsp+0x1c0]
        not     r10
        shld    r11, r10, 0x3
        mov     r9, [rsp+0x1b8]
        not     r9
        shld    r10, r9, 0x3
        mov     r8, [rsp+0x1b0]
        not     r8
        shld    r9, r8, 0x3
        shl     r8, 0x3
        mov     rdx, 0x3
        xor     eax, eax
        mulx    rcx, rax, [rsp]
        adcx    r8, rax
        adox    r9, rcx
        mulx    rcx, rax, [rsp+0x8]
        adcx    r9, rax
        adox    r10, rcx
        mulx    rcx, rax, [rsp+0x10]
        adcx    r10, rax
        adox    r11, rcx
        mulx    rcx, rax, [rsp+0x18]
        adcx    r11, rax
        adox    r12, rcx
        mulx    rcx, rax, [rsp+0x20]
        adcx    r12, rax
        adox    r13, rcx
        mulx    rcx, rax, [rsp+0x28]
        adcx    r13, rax
        adox    r14, rcx
        mulx    rcx, rax, [rsp+0x30]
        adcx    r14, rax
        adox    r15, rcx
        mulx    rcx, rax, [rsp+0x38]
        adcx    r15, rax
        adox    rbx, rcx
        mulx    rcx, rax, [rsp+0x40]
        adcx    rbx, rax
        mov     rax, r9
        and     rax, r10
        and     rax, r11
        and     rax, r12
        and     rax, r13
        and     rax, r14
        and     rax, r15
        mov     rdx, rbx
        shr     rdx, 0x9
        or      rbx, 0xfffffffffffffe00
        lea     rcx, [rdx+0x1]
        add     rcx, r8
        mov     ecx, 0x0
        adc     rax, rcx
        mov     rax, rbx
        adc     rax, rcx
        adc     r8, rdx
        mov     [rdi+0x48], r8
        adc     r9, rcx
        mov     [rdi+0x50], r9
        adc     r10, rcx
        mov     [rdi+0x58], r10
        adc     r11, rcx
        mov     [rdi+0x60], r11
        adc     r12, rcx
        mov     [rdi+0x68], r12
        adc     r13, rcx
        mov     [rdi+0x70], r13
        adc     r14, rcx
        mov     [rdi+0x78], r14
        adc     r15, rcx
        mov     [rdi+0x80], r15
        adc     rbx, rcx
        and     rbx, 0x1ff
        mov     [rdi+0x88], rbx
        CFI_INC_RSP(568)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jdouble)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jmixadd)

Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jmixadd:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(496)
        mov     rcx, rdx
        mov     [rsp+0x1b0], rdi
        mov     [rsp+0x1b8], rsi
        mov     [rsp+0x1c0], rcx
        lea     rdi, [rsp]
        lea     rsi, [rsi+0x90]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        lea     rdx, [rcx+0x48]
        lea     rdi, [rsp+0x48]
        lea     rsi, [rsi+0x90]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        lea     rdx, [rcx]
        lea     rdi, [rsp+0x90]
        lea     rsi, [rsp]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        lea     rdx, [rsp+0x48]
        lea     rdi, [rsp+0x48]
        lea     rsi, [rsp]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        mov     rax, [rsp+0x90]
        sub     rax, [rsi]
        mov     rdx, [rsp+0x98]
        sbb     rdx, [rsi+0x8]
        mov     r8, [rsp+0xa0]
        sbb     r8, [rsi+0x10]
        mov     r9, [rsp+0xa8]
        sbb     r9, [rsi+0x18]
        mov     r10, [rsp+0xb0]
        sbb     r10, [rsi+0x20]
        mov     r11, [rsp+0xb8]
        sbb     r11, [rsi+0x28]
        mov     r12, [rsp+0xc0]
        sbb     r12, [rsi+0x30]
        mov     r13, [rsp+0xc8]
        sbb     r13, [rsi+0x38]
        mov     r14, [rsp+0xd0]
        sbb     r14, [rsi+0x40]
        sbb     rax, 0x0
        mov     [rsp+0x168], rax
        sbb     rdx, 0x0
        mov     [rsp+0x170], rdx
        sbb     r8, 0x0
        mov     [rsp+0x178], r8
        sbb     r9, 0x0
        mov     [rsp+0x180], r9
        sbb     r10, 0x0
        mov     [rsp+0x188], r10
        sbb     r11, 0x0
        mov     [rsp+0x190], r11
        sbb     r12, 0x0
        mov     [rsp+0x198], r12
        sbb     r13, 0x0
        mov     [rsp+0x1a0], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x1a8], r14
        mov     rax, [rsp+0x48]
        sub     rax, [rsi+0x48]
        mov     rdx, [rsp+0x50]
        sbb     rdx, [rsi+0x50]
        mov     r8, [rsp+0x58]
        sbb     r8, [rsi+0x58]
        mov     r9, [rsp+0x60]
        sbb     r9, [rsi+0x60]
        mov     r10, [rsp+0x68]
        sbb     r10, [rsi+0x68]
        mov     r11, [rsp+0x70]
        sbb     r11, [rsi+0x70]
        mov     r12, [rsp+0x78]
        sbb     r12, [rsi+0x78]
        mov     r13, [rsp+0x80]
        sbb     r13, [rsi+0x80]
        mov     r14, [rsp+0x88]
        sbb     r14, [rsi+0x88]
        sbb     rax, 0x0
        mov     [rsp+0x48], rax
        sbb     rdx, 0x0
        mov     [rsp+0x50], rdx
        sbb     r8, 0x0
        mov     [rsp+0x58], r8
        sbb     r9, 0x0
        mov     [rsp+0x60], r9
        sbb     r10, 0x0
        mov     [rsp+0x68], r10
        sbb     r11, 0x0
        mov     [rsp+0x70], r11
        sbb     r12, 0x0
        mov     [rsp+0x78], r12
        sbb     r13, 0x0
        mov     [rsp+0x80], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x88], r14
        lea     rdi, [rsp+0xd8]
        lea     rsi, [rsp+0x168]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        lea     rdi, [rsp]
        lea     rsi, [rsp+0x48]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        lea     rdx, [rsi]
        lea     rdi, [rsp+0x120]
        lea     rsi, [rsp+0xd8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        lea     rdx, [rsp+0x90]
        lea     rdi, [rsp+0x90]
        lea     rsi, [rsp+0xd8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        mov     rax, [rsp]
        sub     rax, [rsp+0x120]
        mov     rdx, [rsp+0x8]
        sbb     rdx, [rsp+0x128]
        mov     r8, [rsp+0x10]
        sbb     r8, [rsp+0x130]
        mov     r9, [rsp+0x18]
        sbb     r9, [rsp+0x138]
        mov     r10, [rsp+0x20]
        sbb     r10, [rsp+0x140]
        mov     r11, [rsp+0x28]
        sbb     r11, [rsp+0x148]
        mov     r12, [rsp+0x30]
        sbb     r12, [rsp+0x150]
        mov     r13, [rsp+0x38]
        sbb     r13, [rsp+0x158]
        mov     r14, [rsp+0x40]
        sbb     r14, [rsp+0x160]
        sbb     rax, 0x0
        mov     [rsp], rax
        sbb     rdx, 0x0
        mov     [rsp+0x8], rdx
        sbb     r8, 0x0
        mov     [rsp+0x10], r8
        sbb     r9, 0x0
        mov     [rsp+0x18], r9
        sbb     r10, 0x0
        mov     [rsp+0x20], r10
        sbb     r11, 0x0
        mov     [rsp+0x28], r11
        sbb     r12, 0x0
        mov     [rsp+0x30], r12
        sbb     r13, 0x0
        mov     [rsp+0x38], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x40], r14
        mov     rax, [rsp+0x90]
        sub     rax, [rsp+0x120]
        mov     rdx, [rsp+0x98]
        sbb     rdx, [rsp+0x128]
        mov     r8, [rsp+0xa0]
        sbb     r8, [rsp+0x130]
        mov     r9, [rsp+0xa8]
        sbb     r9, [rsp+0x138]
        mov     r10, [rsp+0xb0]
        sbb     r10, [rsp+0x140]
        mov     r11, [rsp+0xb8]
        sbb     r11, [rsp+0x148]
        mov     r12, [rsp+0xc0]
        sbb     r12, [rsp+0x150]
        mov     r13, [rsp+0xc8]
        sbb     r13, [rsp+0x158]
        mov     r14, [rsp+0xd0]
        sbb     r14, [rsp+0x160]
        sbb     rax, 0x0
        mov     [rsp+0xd8], rax
        sbb     rdx, 0x0
        mov     [rsp+0xe0], rdx
        sbb     r8, 0x0
        mov     [rsp+0xe8], r8
        sbb     r9, 0x0
        mov     [rsp+0xf0], r9
        sbb     r10, 0x0
        mov     [rsp+0xf8], r10
        sbb     r11, 0x0
        mov     [rsp+0x100], r11
        sbb     r12, 0x0
        mov     [rsp+0x108], r12
        sbb     r13, 0x0
        mov     [rsp+0x110], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x118], r14
        lea     rdx, [rsi+0x90]
        lea     rdi, [rsp+0x168]
        lea     rsi, [rsp+0x168]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        mov     rax, [rsp]
        sub     rax, [rsp+0x90]
        mov     rdx, [rsp+0x8]
        sbb     rdx, [rsp+0x98]
        mov     r8, [rsp+0x10]
        sbb     r8, [rsp+0xa0]
        mov     r9, [rsp+0x18]
        sbb     r9, [rsp+0xa8]
        mov     r10, [rsp+0x20]
        sbb     r10, [rsp+0xb0]
        mov     r11, [rsp+0x28]
        sbb     r11, [rsp+0xb8]
        mov     r12, [rsp+0x30]
        sbb     r12, [rsp+0xc0]
        mov     r13, [rsp+0x38]
        sbb     r13, [rsp+0xc8]
        mov     r14, [rsp+0x40]
        sbb     r14, [rsp+0xd0]
        sbb     rax, 0x0
        mov     [rsp], rax
        sbb     rdx, 0x0
        mov     [rsp+0x8], rdx
        sbb     r8, 0x0
        mov     [rsp+0x10], r8
        sbb     r9, 0x0
        mov     [rsp+0x18], r9
        sbb     r10, 0x0
        mov     [rsp+0x20], r10
        sbb     r11, 0x0
        mov     [rsp+0x28], r11
        sbb     r12, 0x0
        mov     [rsp+0x30], r12
        sbb     r13, 0x0
        mov     [rsp+0x38], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x40], r14
        mov     rax, [rsp+0x120]
        sub     rax, [rsp]
        mov     rdx, [rsp+0x128]
        sbb     rdx, [rsp+0x8]
        mov     r8, [rsp+0x130]
        sbb     r8, [rsp+0x10]
        mov     r9, [rsp+0x138]
        sbb     r9, [rsp+0x18]
        mov     r10, [rsp+0x140]
        sbb     r10, [rsp+0x20]
        mov     r11, [rsp+0x148]
        sbb     r11, [rsp+0x28]
        mov     r12, [rsp+0x150]
        sbb     r12, [rsp+0x30]
        mov     r13, [rsp+0x158]
        sbb     r13, [rsp+0x38]
        mov     r14, [rsp+0x160]
        sbb     r14, [rsp+0x40]
        sbb     rax, 0x0
        mov     [rsp+0x120], rax
        sbb     rdx, 0x0
        mov     [rsp+0x128], rdx
        sbb     r8, 0x0
        mov     [rsp+0x130], r8
        sbb     r9, 0x0
        mov     [rsp+0x138], r9
        sbb     r10, 0x0
        mov     [rsp+0x140], r10
        sbb     r11, 0x0
        mov     [rsp+0x148], r11
        sbb     r12, 0x0
        mov     [rsp+0x150], r12
        sbb     r13, 0x0
        mov     [rsp+0x158], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x160], r14
        lea     rdx, [rsi+0x48]
        lea     rdi, [rsp+0xd8]
        lea     rsi, [rsp+0xd8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        lea     rdx, [rsp+0x120]
        lea     rdi, [rsp+0x120]
        lea     rsi, [rsp+0x48]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        mov     rax, [rsp+0x120]
        sub     rax, [rsp+0xd8]
        mov     rdx, [rsp+0x128]
        sbb     rdx, [rsp+0xe0]
        mov     r8, [rsp+0x130]
        sbb     r8, [rsp+0xe8]
        mov     r9, [rsp+0x138]
        sbb     r9, [rsp+0xf0]
        mov     r10, [rsp+0x140]
        sbb     r10, [rsp+0xf8]
        mov     r11, [rsp+0x148]
        sbb     r11, [rsp+0x100]
        mov     r12, [rsp+0x150]
        sbb     r12, [rsp+0x108]
        mov     r13, [rsp+0x158]
        sbb     r13, [rsp+0x110]
        mov     r14, [rsp+0x160]
        sbb     r14, [rsp+0x118]
        sbb     rax, 0x0
        mov     [rsp+0x120], rax
        sbb     rdx, 0x0
        mov     [rsp+0x128], rdx
        sbb     r8, 0x0
        mov     [rsp+0x130], r8
        sbb     r9, 0x0
        mov     [rsp+0x138], r9
        sbb     r10, 0x0
        mov     [rsp+0x140], r10
        sbb     r11, 0x0
        mov     [rsp+0x148], r11
        sbb     r12, 0x0
        mov     [rsp+0x150], r12
        sbb     r13, 0x0
        mov     [rsp+0x158], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x160], r14
        mov     rax, [rsi+0x90]
        mov     rbx, [rsi+0x98]
        mov     rdx, [rsi+0xa0]
        mov     rbp, [rsi+0xa8]
        or      rax, [rsi+0xb0]
        or      rbx, [rsi+0xb8]
        or      rdx, [rsi+0xc0]
        or      rbp, [rsi+0xc8]
        or      rax, rbx
        or      rdx, rbp
        or      rax, [rsi+0xd0]
        or      rax, rdx
        mov     rax, [rsp]
        mov     rbx, [rcx]
        cmovz   rax, rbx
        mov     [rsp], rax
        mov     rax, [rsp+0x8]
        mov     rbx, [rcx+0x8]
        cmovz   rax, rbx
        mov     [rsp+0x8], rax
        mov     rax, [rsp+0x10]
        mov     rbx, [rcx+0x10]
        cmovz   rax, rbx
        mov     [rsp+0x10], rax
        mov     rax, [rsp+0x18]
        mov     rbx, [rcx+0x18]
        cmovz   rax, rbx
        mov     [rsp+0x18], rax
        mov     rax, [rsp+0x20]
        mov     rbx, [rcx+0x20]
        cmovz   rax, rbx
        mov     [rsp+0x20], rax
        mov     rax, [rsp+0x28]
        mov     rbx, [rcx+0x28]
        cmovz   rax, rbx
        mov     [rsp+0x28], rax
        mov     rax, [rsp+0x30]
        mov     rbx, [rcx+0x30]
        cmovz   rax, rbx
        mov     [rsp+0x30], rax
        mov     rax, [rsp+0x38]
        mov     rbx, [rcx+0x38]
        cmovz   rax, rbx
        mov     [rsp+0x38], rax
        mov     rax, [rsp+0x40]
        mov     rbx, [rcx+0x40]
        cmovz   rax, rbx
        mov     [rsp+0x40], rax
        mov     rax, [rsp+0x120]
        mov     rbx, [rcx+0x48]
        cmovz   rax, rbx
        mov     [rsp+0x120], rax
        mov     rax, [rsp+0x128]
        mov     rbx, [rcx+0x50]
        cmovz   rax, rbx
        mov     [rsp+0x128], rax
        mov     rax, [rsp+0x130]
        mov     rbx, [rcx+0x58]
        cmovz   rax, rbx
        mov     [rsp+0x130], rax
        mov     rax, [rsp+0x138]
        mov     rbx, [rcx+0x60]
        cmovz   rax, rbx
        mov     [rsp+0x138], rax
        mov     rax, [rsp+0x140]
        mov     rbx, [rcx+0x68]
        cmovz   rax, rbx
        mov     [rsp+0x140], rax
        mov     rax, [rsp+0x148]
        mov     rbx, [rcx+0x70]
        cmovz   rax, rbx
        mov     [rsp+0x148], rax
        mov     rax, [rsp+0x150]
        mov     rbx, [rcx+0x78]
        cmovz   rax, rbx
        mov     [rsp+0x150], rax
        mov     rax, [rsp+0x158]
        mov     rbx, [rcx+0x80]
        cmovz   rax, rbx
        mov     [rsp+0x158], rax
        mov     rax, [rsp+0x160]
        mov     rbx, [rcx+0x88]
        cmovz   rax, rbx
        mov     [rsp+0x160], rax
        mov     rax, [rsp]
        mov     [rdi], rax
        mov     rax, [rsp+0x8]
        mov     [rdi+0x8], rax
        mov     rax, [rsp+0x10]
        mov     [rdi+0x10], rax
        mov     rax, [rsp+0x18]
        mov     [rdi+0x18], rax
        mov     rax, [rsp+0x20]
        mov     [rdi+0x20], rax
        mov     rax, [rsp+0x28]
        mov     [rdi+0x28], rax
        mov     rax, [rsp+0x30]
        mov     [rdi+0x30], rax
        mov     rax, [rsp+0x38]
        mov     [rdi+0x38], rax
        mov     rax, [rsp+0x40]
        mov     [rdi+0x40], rax
        mov     rax, [rsp+0x120]
        mov     [rdi+0x48], rax
        mov     rax, [rsp+0x128]
        mov     [rdi+0x50], rax
        mov     rax, [rsp+0x130]
        mov     [rdi+0x58], rax
        mov     rax, [rsp+0x138]
        mov     [rdi+0x60], rax
        mov     rax, [rsp+0x140]
        mov     [rdi+0x68], rax
        mov     rax, [rsp+0x148]
        mov     [rdi+0x70], rax
        mov     rax, [rsp+0x150]
        mov     [rdi+0x78], rax
        mov     rax, [rsp+0x158]
        mov     [rdi+0x80], rax
        mov     rax, [rsp+0x160]
        mov     [rdi+0x88], rax
        mov     rax, [rsp+0x168]
        mov     ebx, 1
        cmovz   rax, rbx
        mov     [rdi+0x90], rax
        mov     rax, [rsp+0x170]
        mov     ebx, 0
        cmovz   rax, rbx
        mov     [rdi+0x98], rax
        mov     rax, [rsp+0x178]
        cmovz   rax, rbx
        mov     [rdi+0xa0], rax
        mov     rax, [rsp+0x180]
        cmovz   rax, rbx
        mov     [rdi+0xa8], rax
        mov     rax, [rsp+0x188]
        cmovz   rax, rbx
        mov     [rdi+0xb0], rax
        mov     rax, [rsp+0x190]
        cmovz   rax, rbx
        mov     [rdi+0xb8], rax
        mov     rax, [rsp+0x198]
        cmovz   rax, rbx
        mov     [rdi+0xc0], rax
        mov     rax, [rsp+0x1a0]
        cmovz   rax, rbx
        mov     [rdi+0xc8], rax
        mov     rax, [rsp+0x1a8]
        cmovz   rax, rbx
        mov     [rdi+0xd0], rax
        CFI_INC_RSP(496)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_p521_jmixadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_inv_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_inv_p521:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(360)
        mov     [rsp+0x160], rdi
        xor     eax, eax
        not     rax
        mov     [rsp], rax
        mov     [rsp+0x8], rax
        mov     [rsp+0x10], rax
        mov     [rsp+0x18], rax
        mov     [rsp+0x20], rax
        mov     [rsp+0x28], rax
        mov     [rsp+0x30], rax
        mov     [rsp+0x38], rax
        mov     eax, 0x1ff
        mov     [rsp+0x40], rax
        mov     r8, [rsi+0x40]
        mov     ebx, 0x1ff
        and     rbx, r8
        shr     r8, 0x9
        stc
        adc     r8, [rsi]
        mov     r9, [rsi+0x8]
        adc     r9, 0x0
        mov     r10, [rsi+0x10]
        adc     r10, 0x0
        mov     r11, [rsi+0x18]
        adc     r11, 0x0
        mov     r12, [rsi+0x20]
        adc     r12, 0x0
        mov     r13, [rsi+0x28]
        adc     r13, 0x0
        mov     r14, [rsi+0x30]
        adc     r14, 0x0
        mov     r15, [rsi+0x38]
        adc     r15, 0x0
        adc     rbx, 0x0
        cmp     rbx, 0x200
        sbb     r8, 0x0
        mov     [rsp+0x48], r8
        sbb     r9, 0x0
        mov     [rsp+0x50], r9
        sbb     r10, 0x0
        mov     [rsp+0x58], r10
        sbb     r11, 0x0
        mov     [rsp+0x60], r11
        sbb     r12, 0x0
        mov     [rsp+0x68], r12
        sbb     r13, 0x0
        mov     [rsp+0x70], r13
        sbb     r14, 0x0
        mov     [rsp+0x78], r14
        sbb     r15, 0x0
        mov     [rsp+0x80], r15
        sbb     rbx, 0x0
        and     rbx, 0x1ff
        mov     [rsp+0x88], rbx
        xor     eax, eax
        mov     [rsp+0x90], rax
        mov     [rsp+0x98], rax
        mov     [rsp+0xa0], rax
        mov     [rsp+0xa8], rax
        mov     [rsp+0xb0], rax
        mov     [rsp+0xb8], rax
        mov     [rsp+0xc0], rax
        mov     [rsp+0xc8], rax
        mov     [rsp+0xd0], rax
        mov     ebx, 0x10
        mov     [rsp+0xd8], rax
        mov     [rsp+0xe0], rax
        mov     [rsp+0xe8], rax
        mov     [rsp+0xf0], rax
        mov     [rsp+0xf8], rax
        mov     [rsp+0x100], rbx
        mov     [rsp+0x108], rax
        mov     [rsp+0x110], rax
        mov     [rsp+0x118], rax
        mov     QWORD PTR [rsp+0x130], 0x15
        mov     QWORD PTR [rsp+0x138], 0x1
        jmp     Lp521_jscalarmuldouble_VARIABLE_TIME_fb_inv_midloop
Lp521_jscalarmuldouble_VARIABLE_TIME_fb_inv_loop:
        mov     r9, r8
        sar     r9, 0x3f
        xor     r8, r9
        sub     r8, r9
        mov     r11, r10
        sar     r11, 0x3f
        xor     r10, r11
        sub     r10, r11
        mov     r13, r12
        sar     r13, 0x3f
        xor     r12, r13
        sub     r12, r13
        mov     r15, r14
        sar     r15, 0x3f
        xor     r14, r15
        sub     r14, r15
        mov     rax, r8
        and     rax, r9
        mov     rdi, r10
        and     rdi, r11
        add     rdi, rax
        mov     [rsp+0x120], rdi
        mov     rax, r12
        and     rax, r13
        mov     rsi, r14
        and     rsi, r15
        add     rsi, rax
        mov     [rsp+0x128], rsi
        xor     ebx, ebx
        mov     rax, [rsp]
        xor     rax, r9
        mul     r8
        add     rdi, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x48]
        xor     rax, r11
        mul     r10
        add     rdi, rax
        adc     rbx, rdx
        xor     ebp, ebp
        mov     rax, [rsp]
        xor     rax, r13
        mul     r12
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0x48]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        xor     ecx, ecx
        mov     rax, [rsp+0x8]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x50]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        shrd    rdi, rbx, 0x3b
        mov     [rsp], rdi
        xor     edi, edi
        mov     rax, [rsp+0x8]
        xor     rax, r13
        mul     r12
        add     rbp, rax
        adc     rdi, rdx
        mov     rax, [rsp+0x50]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rdi, rdx
        shrd    rsi, rbp, 0x3b
        mov     [rsp+0x48], rsi
        xor     esi, esi
        mov     rax, [rsp+0x10]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rsi, rdx
        mov     rax, [rsp+0x58]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rsi, rdx
        shrd    rbx, rcx, 0x3b
        mov     [rsp+0x8], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x10]
        xor     rax, r13
        mul     r12
        add     rdi, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x58]
        xor     rax, r15
        mul     r14
        add     rdi, rax
        adc     rbx, rdx
        shrd    rbp, rdi, 0x3b
        mov     [rsp+0x50], rbp
        xor     ebp, ebp
        mov     rax, [rsp+0x18]
        xor     rax, r9
        mul     r8
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0x60]
        xor     rax, r11
        mul     r10
        add     rsi, rax
        adc     rbp, rdx
        shrd    rcx, rsi, 0x3b
        mov     [rsp+0x10], rcx
        xor     ecx, ecx
        mov     rax, [rsp+0x18]
        xor     rax, r13
        mul     r12
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x60]
        xor     rax, r15
        mul     r14
        add     rbx, rax
        adc     rcx, rdx
        shrd    rdi, rbx, 0x3b
        mov     [rsp+0x58], rdi
        xor     edi, edi
        mov     rax, [rsp+0x20]
        xor     rax, r9
        mul     r8
        add     rbp, rax
        adc     rdi, rdx
        mov     rax, [rsp+0x68]
        xor     rax, r11
        mul     r10
        add     rbp, rax
        adc     rdi, rdx
        shrd    rsi, rbp, 0x3b
        mov     [rsp+0x18], rsi
        xor     esi, esi
        mov     rax, [rsp+0x20]
        xor     rax, r13
        mul     r12
        add     rcx, rax
        adc     rsi, rdx
        mov     rax, [rsp+0x68]
        xor     rax, r15
        mul     r14
        add     rcx, rax
        adc     rsi, rdx
        shrd    rbx, rcx, 0x3b
        mov     [rsp+0x60], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x28]
        xor     rax, r9
        mul     r8
        add     rdi, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x70]
        xor     rax, r11
        mul     r10
        add     rdi, rax
        adc     rbx, rdx
        shrd    rbp, rdi, 0x3b
        mov     [rsp+0x20], rbp
        xor     ebp, ebp
        mov     rax, [rsp+0x28]
        xor     rax, r13
        mul     r12
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0x70]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        shrd    rcx, rsi, 0x3b
        mov     [rsp+0x68], rcx
        xor     ecx, ecx
        mov     rax, [rsp+0x30]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x78]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        shrd    rdi, rbx, 0x3b
        mov     [rsp+0x28], rdi
        xor     edi, edi
        mov     rax, [rsp+0x30]
        xor     rax, r13
        mul     r12
        add     rbp, rax
        adc     rdi, rdx
        mov     rax, [rsp+0x78]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rdi, rdx
        shrd    rsi, rbp, 0x3b
        mov     [rsp+0x70], rsi
        xor     esi, esi
        mov     rax, [rsp+0x38]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rsi, rdx
        mov     rax, [rsp+0x80]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rsi, rdx
        shrd    rbx, rcx, 0x3b
        mov     [rsp+0x30], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x38]
        xor     rax, r13
        mul     r12
        add     rdi, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x80]
        xor     rax, r15
        mul     r14
        add     rdi, rax
        adc     rbx, rdx
        shrd    rbp, rdi, 0x3b
        mov     [rsp+0x78], rbp
        mov     rax, [rsp+0x40]
        xor     rax, r9
        mov     rbp, rax
        sar     rbp, 0x3f
        and     rbp, r8
        neg     rbp
        mul     r8
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0x88]
        xor     rax, r11
        mov     rdx, rax
        sar     rdx, 0x3f
        and     rdx, r10
        sub     rbp, rdx
        mul     r10
        add     rsi, rax
        adc     rbp, rdx
        shrd    rcx, rsi, 0x3b
        mov     [rsp+0x38], rcx
        shrd    rsi, rbp, 0x3b
        mov     rax, [rsp+0x40]
        mov     [rsp+0x40], rsi
        xor     rax, r13
        mov     rsi, rax
        sar     rsi, 0x3f
        and     rsi, r12
        neg     rsi
        mul     r12
        add     rbx, rax
        adc     rsi, rdx
        mov     rax, [rsp+0x88]
        xor     rax, r15
        mov     rdx, rax
        sar     rdx, 0x3f
        and     rdx, r14
        sub     rsi, rdx
        mul     r14
        add     rbx, rax
        adc     rsi, rdx
        shrd    rdi, rbx, 0x3b
        mov     [rsp+0x80], rdi
        shrd    rbx, rsi, 0x3b
        mov     [rsp+0x88], rbx
        mov     rbx, [rsp+0x120]
        mov     rbp, [rsp+0x128]
        xor     ecx, ecx
        mov     rax, [rsp+0x90]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xd8]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        xor     esi, esi
        mov     rax, [rsp+0x90]
        xor     rax, r13
        mul     r12
        mov     [rsp+0x90], rbx
        add     rbp, rax
        adc     rsi, rdx
        mov     rax, [rsp+0xd8]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rsi, rdx
        mov     [rsp+0xd8], rbp
        xor     ebx, ebx
        mov     rax, [rsp+0x98]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0xe0]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rbx, rdx
        xor     ebp, ebp
        mov     rax, [rsp+0x98]
        xor     rax, r13
        mul     r12
        mov     [rsp+0x98], rcx
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0xe0]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        mov     [rsp+0xe0], rsi
        xor     ecx, ecx
        mov     rax, [rsp+0xa0]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xe8]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        xor     esi, esi
        mov     rax, [rsp+0xa0]
        xor     rax, r13
        mul     r12
        mov     [rsp+0xa0], rbx
        add     rbp, rax
        adc     rsi, rdx
        mov     rax, [rsp+0xe8]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rsi, rdx
        mov     [rsp+0xe8], rbp
        xor     ebx, ebx
        mov     rax, [rsp+0xa8]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0xf0]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rbx, rdx
        xor     ebp, ebp
        mov     rax, [rsp+0xa8]
        xor     rax, r13
        mul     r12
        mov     [rsp+0xa8], rcx
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0xf0]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        mov     [rsp+0xf0], rsi
        xor     ecx, ecx
        mov     rax, [rsp+0xb0]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xf8]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        xor     esi, esi
        mov     rax, [rsp+0xb0]
        xor     rax, r13
        mul     r12
        mov     [rsp+0xb0], rbx
        add     rbp, rax
        adc     rsi, rdx
        mov     rax, [rsp+0xf8]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rsi, rdx
        mov     [rsp+0xf8], rbp
        xor     ebx, ebx
        mov     rax, [rsp+0xb8]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x100]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rbx, rdx
        xor     ebp, ebp
        mov     rax, [rsp+0xb8]
        xor     rax, r13
        mul     r12
        mov     [rsp+0xb8], rcx
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0x100]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        mov     [rsp+0x100], rsi
        xor     ecx, ecx
        mov     rax, [rsp+0xc0]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x108]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        xor     esi, esi
        mov     rax, [rsp+0xc0]
        xor     rax, r13
        mul     r12
        mov     [rsp+0xc0], rbx
        add     rbp, rax
        adc     rsi, rdx
        mov     rax, [rsp+0x108]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rsi, rdx
        mov     [rsp+0x108], rbp
        xor     ebx, ebx
        mov     rax, [rsp+0xc8]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x110]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rbx, rdx
        xor     ebp, ebp
        mov     rax, [rsp+0xc8]
        xor     rax, r13
        mul     r12
        mov     [rsp+0xc8], rcx
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0x110]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        mov     [rsp+0x110], rsi
        mov     rax, [rsp+0xd0]
        xor     rax, r9
        mov     rcx, r9
        and     rcx, r8
        neg     rcx
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x118]
        xor     rax, r11
        mov     rdx, r11
        and     rdx, r10
        sub     rcx, rdx
        mul     r10
        add     rbx, rax
        adc     rdx, rcx
        mov     rax, rdx
        shld    rdx, rbx, 0x37
        sar     rax, 0x3f
        add     rdx, rax
        mov     rax, rdx
        shl     rdx, 0x9
        sub     rbx, rdx
        mov     rdx, rax
        sar     rax, 0x3f
        mov     rcx, [rsp+0x90]
        add     rcx, rdx
        mov     [rsp+0x90], rcx
        mov     rcx, [rsp+0x98]
        adc     rcx, rax
        mov     [rsp+0x98], rcx
        mov     rcx, [rsp+0xa0]
        adc     rcx, rax
        mov     [rsp+0xa0], rcx
        mov     rcx, [rsp+0xa8]
        adc     rcx, rax
        mov     [rsp+0xa8], rcx
        mov     rcx, [rsp+0xb0]
        adc     rcx, rax
        mov     [rsp+0xb0], rcx
        mov     rcx, [rsp+0xb8]
        adc     rcx, rax
        mov     [rsp+0xb8], rcx
        mov     rcx, [rsp+0xc0]
        adc     rcx, rax
        mov     [rsp+0xc0], rcx
        mov     rcx, [rsp+0xc8]
        adc     rcx, rax
        mov     [rsp+0xc8], rcx
        adc     rbx, rax
        mov     rax, [rsp+0xd0]
        mov     [rsp+0xd0], rbx
        xor     rax, r13
        mov     rbx, r13
        and     rbx, r12
        neg     rbx
        mul     r12
        add     rbp, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x118]
        xor     rax, r15
        mov     rdx, r15
        and     rdx, r14
        sub     rbx, rdx
        mul     r14
        add     rbp, rax
        adc     rdx, rbx
        mov     rax, rdx
        shld    rdx, rbp, 0x37
        sar     rax, 0x3f
        add     rdx, rax
        mov     rax, rdx
        shl     rdx, 0x9
        sub     rbp, rdx
        mov     rdx, rax
        sar     rax, 0x3f
        mov     rcx, [rsp+0xd8]
        add     rcx, rdx
        mov     [rsp+0xd8], rcx
        mov     rcx, [rsp+0xe0]
        adc     rcx, rax
        mov     [rsp+0xe0], rcx
        mov     rcx, [rsp+0xe8]
        adc     rcx, rax
        mov     [rsp+0xe8], rcx
        mov     rcx, [rsp+0xf0]
        adc     rcx, rax
        mov     [rsp+0xf0], rcx
        mov     rcx, [rsp+0xf8]
        adc     rcx, rax
        mov     [rsp+0xf8], rcx
        mov     rcx, [rsp+0x100]
        adc     rcx, rax
        mov     [rsp+0x100], rcx
        mov     rcx, [rsp+0x108]
        adc     rcx, rax
        mov     [rsp+0x108], rcx
        mov     rcx, [rsp+0x110]
        adc     rcx, rax
        mov     [rsp+0x110], rcx
        adc     rbp, rax
        mov     [rsp+0x118], rbp
Lp521_jscalarmuldouble_VARIABLE_TIME_fb_inv_midloop:
        mov     rsi, [rsp+0x138]
        mov     r12, [rsp]
        mov     r13, [rsp+0x48]
        sar     rsi, 1
        mov     r8, r12
        and     r8, 0x1ffff
        shl     r8, 6
        movabs  rax, 0x40000000000
        add     r8, rax
        mov     r9, r13
        and     r9, 0x1ffff
        shl     r9, 7
        movabs  rax, 0x4000000000000000
        add     r9, rax
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        movabs  rbx, 0x80000000000
        add     rbx, r8
        sar     rbx, 44
        movabs  r9, 0x100000000000
        add     r9, r10
        sar     r9, 45
        mov     eax, 0x1000000
        add     rax, r8
        shl     rax, 20
        sar     rax, 45
        mov     ebp, 0x2000000
        add     rbp, r10
        shl     rbp, 19
        sar     rbp, 45
        mov     rcx, r12
        imul    rcx, rax
        mov     rdx, r13
        imul    rdx, rbx
        add     rcx, rdx
        imul    r12, rbp
        imul    r13, r9
        add     r13, r12
        sar     r13, 17
        mov     r12, rcx
        sar     r12, 17
        neg     rax
        neg     rbx
        neg     rbp
        neg     r9
        mov     [rsp+0x140], rax
        mov     [rsp+0x148], rbx
        mov     [rsp+0x150], rbp
        mov     [rsp+0x158], r9
        mov     r8, r12
        and     r8, 0x1ffff
        shl     r8, 6
        movabs  rax, 0x40000000000
        add     r8, rax
        mov     r10, r13
        and     r10, 0x1ffff
        shl     r10, 7
        movabs  rax, 0x4000000000000000
        add     r10, rax
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        movabs  rbx, 0x80000000000
        add     rbx, r8
        sar     rbx, 44
        movabs  r10, 0x100000000000
        add     r10, r9
        sar     r10, 45
        mov     eax, 0x1000000
        add     rax, r8
        shl     rax, 20
        sar     rax, 45
        mov     ebp, 0x2000000
        add     rbp, r9
        shl     rbp, 19
        sar     rbp, 45
        mov     rcx, r12
        imul    rcx, rax
        mov     rdx, r13
        imul    rdx, rbx
        add     rcx, rdx
        imul    r12, rbp
        imul    r13, r10
        add     r13, r12
        sar     r13, 17
        mov     r12, rcx
        sar     r12, 17
        mov     rcx, [rsp+0x140]
        imul    rcx, rax
        mov     rdx, [rsp+0x150]
        imul    rdx, rbx
        add     rcx, rdx
        imul    rax, [rsp+0x148]
        imul    rbx, [rsp+0x158]
        add     rax, rbx
        mov     rbx, [rsp+0x140]
        imul    rbx, rbp
        mov     rdx, [rsp+0x150]
        imul    rdx, r10
        add     rbx, rdx
        imul    rbp, [rsp+0x148]
        imul    r10, [rsp+0x158]
        add     rbp, r10
        mov     [rsp+0x140], rcx
        mov     [rsp+0x148], rax
        mov     [rsp+0x150], rbx
        mov     [rsp+0x158], rbp
        mov     r8, r12
        and     r8, 0x1ffff
        shl     r8, 6
        movabs  rax, 0x40000000000
        add     r8, rax
        mov     r9, r13
        and     r9, 0x1ffff
        shl     r9, 7
        movabs  rax, 0x4000000000000000
        add     r9, rax
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        movabs  rbx, 0x80000000000
        add     rbx, r8
        sar     rbx, 44
        movabs  r9, 0x100000000000
        add     r9, r10
        sar     r9, 45
        mov     eax, 0x1000000
        add     rax, r8
        shl     rax, 20
        sar     rax, 45
        mov     ebp, 0x2000000
        add     rbp, r10
        shl     rbp, 19
        sar     rbp, 45
        mov     rcx, r12
        imul    rcx, rax
        mov     rdx, r13
        imul    rdx, rbx
        add     rcx, rdx
        imul    r12, rbp
        imul    r13, r9
        add     r13, r12
        sar     r13, 17
        mov     r12, rcx
        sar     r12, 17
        mov     rcx, [rsp+0x140]
        imul    rcx, rax
        mov     rdx, [rsp+0x150]
        imul    rdx, rbx
        add     rcx, rdx
        imul    rax, [rsp+0x148]
        imul    rbx, [rsp+0x158]
        add     rax, rbx
        mov     rbx, [rsp+0x140]
        imul    rbx, rbp
        mov     rdx, [rsp+0x150]
        imul    rdx, r9
        add     rbx, rdx
        imul    rbp, [rsp+0x148]
        imul    r9, [rsp+0x158]
        add     rbp, r9
        mov     [rsp+0x140], rcx
        mov     [rsp+0x148], rax
        mov     [rsp+0x150], rbx
        mov     [rsp+0x158], rbp
        mov     r8, r12
        and     r8, 0xff
        shl     r8, 6
        mov     eax, 0x1000000
        add     r8, rax
        mov     r10, r13
        and     r10, 0xff
        shl     r10, 7
        movabs  rax, 0x800000000
        add     r10, rax
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     ebx, 0x2000000
        add     rbx, r8
        sar     rbx, 26
        mov     r9d, 0x4000000
        add     r9, r10
        sar     r9, 27
        mov     eax, 0x8000
        add     rax, r8
        shl     rax, 38
        sar     rax, 54
        mov     ebp, 0x10000
        add     rbp, r10
        shl     rbp, 37
        sar     rbp, 54
        mov     rcx, [rsp+0x140]
        imul    rcx, rax
        mov     rdx, [rsp+0x150]
        imul    rdx, rbx
        add     rcx, rdx
        imul    rax, [rsp+0x148]
        imul    rbx, [rsp+0x158]
        add     rax, rbx
        mov     rbx, [rsp+0x140]
        imul    rbx, rbp
        mov     rdx, [rsp+0x150]
        imul    rdx, r9
        add     rbx, rdx
        imul    rbp, [rsp+0x148]
        imul    r9, [rsp+0x158]
        add     rbp, r9
        lea     rsi, [r11+r11+1]
        mov     r8, rcx
        mov     r10, rax
        mov     r12, rbx
        mov     r14, rbp
        mov     [rsp+0x138], rsi
        dec     QWORD PTR [rsp+0x130]
        jne     Lp521_jscalarmuldouble_VARIABLE_TIME_fb_inv_loop
        mov     rax, [rsp]
        mov     rcx, [rsp+0x48]
        imul    rax, r8
        imul    rcx, r10
        add     rax, rcx
        sar     rax, 0x3f
        mov     r9, r8
        sar     r9, 0x3f
        xor     r8, r9
        sub     r8, r9
        xor     r9, rax
        mov     r11, r10
        sar     r11, 0x3f
        xor     r10, r11
        sub     r10, r11
        xor     r11, rax
        mov     r13, r12
        sar     r13, 0x3f
        xor     r12, r13
        sub     r12, r13
        xor     r13, rax
        mov     r15, r14
        sar     r15, 0x3f
        xor     r14, r15
        sub     r14, r15
        xor     r15, rax
        mov     rax, r8
        and     rax, r9
        mov     rbx, r10
        and     rbx, r11
        add     rbx, rax
        xor     ecx, ecx
        mov     rax, [rsp+0x90]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xd8]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        mov     [rsp+0x90], rbx
        adc     rcx, rdx
        xor     ebx, ebx
        mov     rax, [rsp+0x98]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0xe0]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        mov     [rsp+0x98], rcx
        adc     rbx, rdx
        xor     ecx, ecx
        mov     rax, [rsp+0xa0]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xe8]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        mov     [rsp+0xa0], rbx
        adc     rcx, rdx
        xor     ebx, ebx
        mov     rax, [rsp+0xa8]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0xf0]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        mov     [rsp+0xa8], rcx
        adc     rbx, rdx
        xor     ecx, ecx
        mov     rax, [rsp+0xb0]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xf8]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        mov     [rsp+0xb0], rbx
        adc     rcx, rdx
        xor     ebx, ebx
        mov     rax, [rsp+0xb8]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x100]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        mov     [rsp+0xb8], rcx
        adc     rbx, rdx
        xor     ecx, ecx
        mov     rax, [rsp+0xc0]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x108]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        mov     [rsp+0xc0], rbx
        adc     rcx, rdx
        xor     ebx, ebx
        mov     rax, [rsp+0xc8]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x110]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        mov     [rsp+0xc8], rcx
        adc     rbx, rdx
        mov     rax, [rsp+0xd0]
        xor     rax, r9
        mov     rcx, r9
        and     rcx, r8
        neg     rcx
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x118]
        xor     rax, r11
        mov     rdx, r11
        and     rdx, r10
        sub     rcx, rdx
        mul     r10
        add     rbx, rax
        adc     rdx, rcx
        mov     rax, rdx
        shld    rdx, rbx, 0x37
        sar     rax, 0x3f
        add     rdx, rax
        mov     rax, rdx
        shl     rdx, 0x9
        sub     rbx, rdx
        mov     rdx, rax
        sar     rax, 0x3f
        mov     rcx, [rsp+0x90]
        add     rcx, rdx
        mov     [rsp+0x90], rcx
        mov     rcx, [rsp+0x98]
        adc     rcx, rax
        mov     [rsp+0x98], rcx
        mov     rcx, [rsp+0xa0]
        adc     rcx, rax
        mov     [rsp+0xa0], rcx
        mov     rcx, [rsp+0xa8]
        adc     rcx, rax
        mov     [rsp+0xa8], rcx
        mov     rcx, [rsp+0xb0]
        adc     rcx, rax
        mov     [rsp+0xb0], rcx
        mov     rcx, [rsp+0xb8]
        adc     rcx, rax
        mov     [rsp+0xb8], rcx
        mov     rcx, [rsp+0xc0]
        adc     rcx, rax
        mov     [rsp+0xc0], rcx
        mov     rcx, [rsp+0xc8]
        adc     rcx, rax
        mov     [rsp+0xc8], rcx
        adc     rbx, rax
        mov     [rsp+0xd0], rbx
        xor     eax, eax
        not     rax
        mov     r8, [rsp+0x90]
        sub     r8, rax
        mov     r9, [rsp+0x98]
        sbb     r9, rax
        mov     r10, [rsp+0xa0]
        sbb     r10, rax
        mov     r11, [rsp+0xa8]
        sbb     r11, rax
        mov     r12, [rsp+0xb0]
        sbb     r12, rax
        mov     r13, [rsp+0xb8]
        sbb     r13, rax
        mov     r14, [rsp+0xc0]
        sbb     r14, rax
        mov     r15, [rsp+0xc8]
        sbb     r15, rax
        mov     eax, 0x1ff
        mov     rbp, [rsp+0xd0]
        sbb     rbp, rax
        cmovb   r8, [rsp+0x90]
        cmovb   r9, [rsp+0x98]
        cmovb   r10, [rsp+0xa0]
        cmovb   r11, [rsp+0xa8]
        cmovb   r12, [rsp+0xb0]
        cmovb   r13, [rsp+0xb8]
        cmovb   r14, [rsp+0xc0]
        cmovb   r15, [rsp+0xc8]
        cmovb   rbp, [rsp+0xd0]
        mov     rdi, [rsp+0x160]
        mov     [rdi], r8
        mov     [rdi+0x8], r9
        mov     [rdi+0x10], r10
        mov     [rdi+0x18], r11
        mov     [rdi+0x20], r12
        mov     [rdi+0x28], r13
        mov     [rdi+0x30], r14
        mov     [rdi+0x38], r15
        mov     [rdi+0x40], rbp
        CFI_INC_RSP(360)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_inv_p521)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mod_n521_9)

Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mod_n521_9:
        CFI_START
        mov     rdx, [rsi+0x40]
        mov     rax, 0xfffffffffffffe00
        or      rax, rdx
        mov     [rdi+0x40], rax
        shr     rdx, 0x9
        add     rdx, 0x1
        movabs  r9, 0x449048e16ec79bf7
        mulx    rcx, rax, r9
        adcx    rax, [rsi]
        mov     [rdi], rax
        movabs  r10, 0xc44a36477663b851
        mulx    r8, rax, r10
        adcx    rax, [rsi+0x8]
        adox    rax, rcx
        mov     [rdi+0x8], rax
        movabs  r11, 0x8033feb708f65a2f
        mulx    rcx, rax, r11
        adcx    rax, [rsi+0x10]
        adox    rax, r8
        mov     [rdi+0x10], rax
        movabs  rax, 0xae79787c40d06994
        mulx    r8, rax, rax
        adcx    rax, [rsi+0x18]
        adox    rax, rcx
        mov     [rdi+0x18], rax
        mov     eax, 0x5
        mulx    rcx, rax, rax
        adcx    rax, [rsi+0x20]
        adox    rax, r8
        mov     [rdi+0x20], rax
        mov     rax, rcx
        adox    rcx, rcx
        adc     rcx, [rsi+0x28]
        mov     [rdi+0x28], rcx
        mov     rcx, [rsi+0x30]
        adc     rcx, rax
        mov     [rdi+0x30], rcx
        mov     rcx, [rsi+0x38]
        adc     rcx, rax
        mov     [rdi+0x38], rcx
        mov     rcx, [rdi+0x40]
        adc     rcx, rax
        cmc
        sbb     rdx, rdx
        and     r9, rdx
        and     r10, rdx
        and     r11, rdx
        movabs  r8, 0xae79787c40d06994
        and     r8, rdx
        and     edx, 0x5
        sub     [rdi], r9
        sbb     [rdi+0x8], r10
        sbb     [rdi+0x10], r11
        sbb     [rdi+0x18], r8
        sbb     [rdi+0x20], rdx
        sbb     [rdi+0x28], rax
        sbb     [rdi+0x30], rax
        sbb     [rdi+0x38], rax
        sbb     ecx, eax
        and     ecx, 0x1ff
        mov     [rdi+0x40], rcx
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mod_n521_9)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521:
        CFI_START
        CFI_PUSH(rbp)
        CFI_PUSH(rbx)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(64)
        mov     rcx, rdx
        xor     ebp, ebp
        mov     rdx, [rcx]
        mulx    r9, r8, [rsi]
        mov     [rsp], r8
        mulx    r10, rbx, [rsi+0x8]
        adc     r9, rbx
        mulx    r11, rbx, [rsi+0x10]
        adc     r10, rbx
        mulx    r12, rbx, [rsi+0x18]
        adc     r11, rbx
        mulx    r13, rbx, [rsi+0x20]
        adc     r12, rbx
        mulx    r14, rbx, [rsi+0x28]
        adc     r13, rbx
        mulx    r15, rbx, [rsi+0x30]
        adc     r14, rbx
        mulx    r8, rbx, [rsi+0x38]
        adc     r15, rbx
        adc     r8, rbp
        mov     rdx, [rcx+0x8]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r9, rax
        adox    r10, rbx
        mov     [rsp+0x8], r9
        mulx    rbx, rax, [rsi+0x8]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0x30]
        adcx    r15, rax
        adox    r8, rbx
        mulx    r9, rax, [rsi+0x38]
        adcx    r8, rax
        adox    r9, rbp
        adc     r9, rbp
        mov     rdx, [rcx+0x10]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mov     [rsp+0x10], r10
        mulx    rbx, rax, [rsi+0x8]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+0x30]
        adcx    r8, rax
        adox    r9, rbx
        mulx    r10, rax, [rsi+0x38]
        adcx    r9, rax
        adox    r10, rbp
        adc     r10, rbp
        mov     rdx, [rcx+0x18]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r11, rax
        adox    r12, rbx
        mov     [rsp+0x18], r11
        mulx    rbx, rax, [rsi+0x8]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0x30]
        adcx    r9, rax
        adox    r10, rbx
        mulx    r11, rax, [rsi+0x38]
        adcx    r10, rax
        adox    r11, rbp
        adc     r11, rbp
        mov     rdx, [rcx+0x20]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r12, rax
        adox    r13, rbx
        mov     [rsp+0x20], r12
        mulx    rbx, rax, [rsi+0x8]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+0x30]
        adcx    r10, rax
        adox    r11, rbx
        mulx    r12, rax, [rsi+0x38]
        adcx    r11, rax
        adox    r12, rbp
        adc     r12, rbp
        mov     rdx, [rcx+0x28]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r13, rax
        adox    r14, rbx
        mov     [rsp+0x28], r13
        mulx    rbx, rax, [rsi+0x8]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+0x30]
        adcx    r11, rax
        adox    r12, rbx
        mulx    r13, rax, [rsi+0x38]
        adcx    r12, rax
        adox    r13, rbp
        adc     r13, rbp
        mov     rdx, [rcx+0x30]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r14, rax
        adox    r15, rbx
        mov     [rsp+0x30], r14
        mulx    rbx, rax, [rsi+0x8]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+0x30]
        adcx    r12, rax
        adox    r13, rbx
        mulx    r14, rax, [rsi+0x38]
        adcx    r13, rax
        adox    r14, rbp
        adc     r14, rbp
        mov     rdx, [rcx+0x38]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r15, rax
        adox    r8, rbx
        mov     [rsp+0x38], r15
        mulx    rbx, rax, [rsi+0x8]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+0x30]
        adcx    r13, rax
        adox    r14, rbx
        mulx    r15, rax, [rsi+0x38]
        adcx    r14, rax
        adox    r15, rbp
        adc     r15, rbp
        mov     rdx, [rsi+0x40]
        xor     ebp, ebp
        mulx    rbx, rax, [rcx]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rcx+0x8]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rcx+0x10]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rcx+0x18]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rcx+0x20]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rcx+0x28]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rcx+0x30]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rcx+0x38]
        adcx    r15, rax
        adox    rbx, rbp
        adc     rbp, rbx
        mov     rdx, [rcx+0x40]
        xor     eax, eax
        mulx    rbx, rax, [rsi]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0x8]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+0x30]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0x38]
        adcx    r15, rax
        adox    rbp, rbx
        mulx    rbx, rax, [rsi+0x40]
        adc     rbp, rax
        mov     rax, r8
        and     rax, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rbp, 0x9
        shr     rbp, 0x9
        add     rbp, rax
        stc
        adc     r8, [rsp]
        adc     r9, [rsp+0x8]
        adc     r10, [rsp+0x10]
        adc     r11, [rsp+0x18]
        adc     r12, [rsp+0x20]
        adc     r13, [rsp+0x28]
        adc     r14, [rsp+0x30]
        adc     r15, [rsp+0x38]
        adc     rbp, 0xfffffffffffffe00
        cmc
        sbb     r8, 0x0
        mov     [rdi], r8
        sbb     r9, 0x0
        mov     [rdi+0x8], r9
        sbb     r10, 0x0
        mov     [rdi+0x10], r10
        sbb     r11, 0x0
        mov     [rdi+0x18], r11
        sbb     r12, 0x0
        mov     [rdi+0x20], r12
        sbb     r13, 0x0
        mov     [rdi+0x28], r13
        sbb     r14, 0x0
        mov     [rdi+0x30], r14
        sbb     r15, 0x0
        mov     [rdi+0x38], r15
        sbb     rbp, 0x0
        and     rbp, 0x1ff
        mov     [rdi+0x40], rbp
        CFI_INC_RSP(64)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbx)
        CFI_POP(rbp)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p521)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p521:
        CFI_START
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(64)
        xor     ebp, ebp
        mov     rdx, [rsi]
        mulx    rax, r9, [rsi+0x8]
        mov     [rsp+0x8], r9
        mulx    rcx, r10, [rsi+0x10]
        adcx    r10, rax
        mov     [rsp+0x10], r10
        mulx    rax, r11, [rsi+0x18]
        adcx    r11, rcx
        mulx    rcx, r12, [rsi+0x20]
        adcx    r12, rax
        mulx    rax, r13, [rsi+0x28]
        adcx    r13, rcx
        mulx    rcx, r14, [rsi+0x30]
        adcx    r14, rax
        mulx    r8, r15, [rsi+0x38]
        adcx    r15, rcx
        adcx    r8, rbp
        xor     ebp, ebp
        mov     rdx, [rsi+0x8]
        mulx    rcx, rax, [rsi+0x10]
        adcx    r11, rax
        adox    r12, rcx
        mov     [rsp+0x18], r11
        mulx    rcx, rax, [rsi+0x18]
        adcx    r12, rax
        adox    r13, rcx
        mov     [rsp+0x20], r12
        mulx    rcx, rax, [rsi+0x20]
        adcx    r13, rax
        adox    r14, rcx
        mulx    rcx, rax, [rsi+0x28]
        adcx    r14, rax
        adox    r15, rcx
        mulx    rcx, rax, [rsi+0x30]
        adcx    r15, rax
        adox    r8, rcx
        mulx    r9, rax, [rsi+0x38]
        adcx    r8, rax
        adox    r9, rbp
        mov     rdx, [rsi+0x20]
        mulx    r10, rax, [rsi+0x28]
        adcx    r9, rax
        adox    r10, rbp
        adcx    r10, rbp
        xor     ebp, ebp
        mov     rdx, [rsi+0x10]
        mulx    rcx, rax, [rsi+0x18]
        adcx    r13, rax
        adox    r14, rcx
        mov     [rsp+0x28], r13
        mulx    rcx, rax, [rsi+0x20]
        adcx    r14, rax
        adox    r15, rcx
        mov     [rsp+0x30], r14
        mulx    rcx, rax, [rsi+0x28]
        adcx    r15, rax
        adox    r8, rcx
        mulx    rcx, rax, [rsi+0x30]
        adcx    r8, rax
        adox    r9, rcx
        mulx    rcx, rax, [rsi+0x38]
        adcx    r9, rax
        adox    r10, rcx
        mov     rdx, [rsi+0x30]
        mulx    r11, rax, [rsi+0x20]
        adcx    r10, rax
        adox    r11, rbp
        mulx    r12, rax, [rsi+0x28]
        adcx    r11, rax
        adox    r12, rbp
        adcx    r12, rbp
        xor     ebp, ebp
        mov     rdx, [rsi+0x18]
        mulx    rcx, rax, [rsi+0x20]
        adcx    r15, rax
        adox    r8, rcx
        mov     [rsp+0x38], r15
        mulx    rcx, rax, [rsi+0x28]
        adcx    r8, rax
        adox    r9, rcx
        mulx    rcx, rax, [rsi+0x30]
        adcx    r9, rax
        adox    r10, rcx
        mulx    rcx, rax, [rsi+0x38]
        adcx    r10, rax
        adox    r11, rcx
        mov     rdx, [rsi+0x38]
        mulx    rcx, rax, [rsi+0x20]
        adcx    r11, rax
        adox    r12, rcx
        mulx    r13, rax, [rsi+0x28]
        adcx    r12, rax
        adox    r13, rbp
        mulx    r14, rax, [rsi+0x30]
        adcx    r13, rax
        adox    r14, rbp
        adcx    r14, rbp
        xor     ebp, ebp
        mov     rdx, [rsi]
        mulx    rcx, rax, rdx
        mov     [rsp], rax
        mov     rax, [rsp+0x8]
        adcx    rax, rax
        adox    rax, rcx
        mov     [rsp+0x8], rax
        mov     rax, [rsp+0x10]
        mov     rdx, [rsi+0x8]
        mulx    rcx, rdx, rdx
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x10], rax
        mov     rax, [rsp+0x18]
        adcx    rax, rax
        adox    rax, rcx
        mov     [rsp+0x18], rax
        mov     rax, [rsp+0x20]
        mov     rdx, [rsi+0x10]
        mulx    rcx, rdx, rdx
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x20], rax
        mov     rax, [rsp+0x28]
        adcx    rax, rax
        adox    rax, rcx
        mov     [rsp+0x28], rax
        mov     rax, [rsp+0x30]
        mov     rdx, [rsi+0x18]
        mulx    rcx, rdx, rdx
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x30], rax
        mov     rax, [rsp+0x38]
        adcx    rax, rax
        adox    rax, rcx
        mov     [rsp+0x38], rax
        mov     rdx, [rsi+0x20]
        mulx    rcx, rdx, rdx
        adcx    r8, r8
        adox    r8, rdx
        adcx    r9, r9
        adox    r9, rcx
        mov     rdx, [rsi+0x28]
        mulx    rcx, rdx, rdx
        adcx    r10, r10
        adox    r10, rdx
        adcx    r11, r11
        adox    r11, rcx
        mov     rdx, [rsi+0x30]
        mulx    rcx, rdx, rdx
        adcx    r12, r12
        adox    r12, rdx
        adcx    r13, r13
        adox    r13, rcx
        mov     rdx, [rsi+0x38]
        mulx    r15, rdx, rdx
        adcx    r14, r14
        adox    r14, rdx
        adcx    r15, rbp
        adox    r15, rbp
        mov     rdx, [rsi+0x40]
        mov     rbp, rdx
        imul    rbp, rbp
        add     rdx, rdx
        mulx    rcx, rax, [rsi]
        adcx    r8, rax
        adox    r9, rcx
        mulx    rcx, rax, [rsi+0x8]
        adcx    r9, rax
        adox    r10, rcx
        mulx    rcx, rax, [rsi+0x10]
        adcx    r10, rax
        adox    r11, rcx
        mulx    rcx, rax, [rsi+0x18]
        adcx    r11, rax
        adox    r12, rcx
        mulx    rcx, rax, [rsi+0x20]
        adcx    r12, rax
        adox    r13, rcx
        mulx    rcx, rax, [rsi+0x28]
        adcx    r13, rax
        adox    r14, rcx
        mulx    rcx, rax, [rsi+0x30]
        adcx    r14, rax
        adox    r15, rcx
        mulx    rcx, rax, [rsi+0x38]
        adcx    r15, rax
        adox    rbp, rcx
        adc     rbp, 0x0
        mov     rax, r8
        and     rax, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rbp, 0x9
        shr     rbp, 0x9
        add     rbp, rax
        stc
        adc     r8, [rsp]
        adc     r9, [rsp+0x8]
        adc     r10, [rsp+0x10]
        adc     r11, [rsp+0x18]
        adc     r12, [rsp+0x20]
        adc     r13, [rsp+0x28]
        adc     r14, [rsp+0x30]
        adc     r15, [rsp+0x38]
        adc     rbp, 0xfffffffffffffe00
        cmc
        sbb     r8, 0x0
        mov     [rdi], r8
        sbb     r9, 0x0
        mov     [rdi+0x8], r9
        sbb     r10, 0x0
        mov     [rdi+0x10], r10
        sbb     r11, 0x0
        mov     [rdi+0x18], r11
        sbb     r12, 0x0
        mov     [rdi+0x20], r12
        sbb     r13, 0x0
        mov     [rdi+0x28], r13
        sbb     r14, 0x0
        mov     [rdi+0x30], r14
        sbb     r15, 0x0
        mov     [rdi+0x38], r15
        sbb     rbp, 0x0
        and     rbp, 0x1ff
        mov     [rdi+0x40], rbp
        CFI_INC_RSP(64)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p521)

#undef ACC
#undef ACC_C
#undef AFFSIZE
#undef ATAB
#undef DIGG
#undef DIGQ
#undef INVP
#undef INVZ
#undef INVZ2
#undef INVZ3
#undef JACSIZE
#undef JTAB
#undef NSPACE
#undef NUMSIZE
#undef PRODZ
#undef SCALARG
#undef SCALARQ
#undef TABENT
#undef TABENT_C
#undef TMP
#undef TMP_C
#undef ZZ2
#undef ZZ2_C
#undef ZZ3
#undef ZZ3_C
#undef digg
#undef digq
#undef gtab
#undef j
#undef res

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The precomputed table (read-only), 41472 bytes: first the table of the
// previous version, which the fallback uses: the 32 affine points
// (2 * i + 1) * G for i = 0, ..., 31, each as x then y (9 little-endian
// words each); then the 256 affine points (2 * i + 1) * G for
// i = 0, ..., 255, each as x then y in radix 2^58 (9 limbs each, limb j
// holding bits 58 j .. 58 j + 57).
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_table), %object
.size S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_table), 41472
#elif defined(__APPLE__)
.const_data
#endif

        .balign 64
S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_table):

// 1 * G

        .quad   0xf97e7e31c2e5bd66, 0x3348b3c1856a429b
        .quad   0xfe1dc127a2ffa8de, 0xa14b5e77efe75928
        .quad   0xf828af606b4d3dba, 0x9c648139053fb521
        .quad   0x9e3ecb662395b442, 0x858e06b70404e9cd
        .quad   0x00000000000000c6, 0x88be94769fd16650
        .quad   0x353c7086a272c240, 0xc550b9013fad0761
        .quad   0x97ee72995ef42640, 0x17afbd17273e662c
        .quad   0x98f54449579b4468, 0x5c8a5fb42c7d1bd9
        .quad   0x39296a789a3bc004, 0x0000000000000118

// 3 * G

        .quad   0xa5919d2ede37ad7d, 0xaeb490862c32ea05
        .quad   0x1da6bd16b59fe21b, 0xad3f164a3a483205
        .quad   0xe5ad7a112d7a8dd1, 0xb52a6e5b123d9ab9
        .quad   0xd91d6a64b5959479, 0x3d352443de29195d
        .quad   0x00000000000001a7, 0x5f588ca1ee86c0e5
        .quad   0xf105c9bc93a59042, 0x2d5aced1dec3c70c
        .quad   0x2e2dd4cf8dc575b0, 0xd2f8ab1fa355ceec
        .quad   0xf1557fa82a9d0317, 0x979f86c6cab814f2
        .quad   0x9b03b97dfa62ddd9, 0x000000000000013e

// 5 * G

        .quad   0xd5ab5096ec8f3078, 0x29d7e1e6d8931738
        .quad   0x7112feaf137e79a3, 0x383c0c6d5e301423
        .quad   0xcf03dab8f177ace4, 0x7a596efdb53f0d24
        .quad   0x3dbc3391c04eb0bf, 0x2bf3c52927a432c7
        .quad   0x0000000000000065, 0x173cc3e8deb090cb
        .quad   0xd1f007257354f7f8, 0x311540211cf5ff79
        .quad   0xbb6897c9072cf374, 0xedd817c9a0347087
        .quad   0x1cd8fe8e872e0051, 0x8a2b73114a811291
        .quad   0xe6ef1bdd6601d6ec, 0x000000000000015b

// 7 * G

        .quad   0x01cead882816ecd4, 0x6f953f50fdc2619a
        .quad   0xc9a6df30dce3bbc4, 0x8c308d0abfc698d8
        .quad   0xf018d2c2f7114c5d, 0x5f22e0e8f5483228
        .quad   0xeeb65fda0b073a0c, 0xd5d1d99d5b7f6346
        .quad   0x0000000000000056, 0x5c6b8bc90525251b
        .quad   0x9e76712a5ddefc7b, 0x9523a34591ce1a5f
        .quad   0x6bd0f293cdec9e2b, 0x71dbd98a26cbde55
        .quad   0xb5c582d02824f0dd, 0xd1d8317a39d68478
        .quad   0x2d1b7d9baaa2a110, 0x000000000000003d

// 9 * G

        .quad   0x1f45627967cbe207, 0x4f50babd85cd2866
        .quad   0xf3c556df725a318f, 0x7429e1396134da35
        .quad   0x2c4ab145b8c6b665, 0xed34541b98874699
        .quad   0xa2f5bf157156d488, 0x5389e359e1e21826
        .quad   0x0000000000000158, 0x3aa0ea86b9ad2a4e
        .quad   0x736c2ae928880f34, 0x0ff56ecf4abfd87d
        .quad   0x0d69e5756057ac84, 0xc825ba263ddb446e
        .quad   0x3088a654ee1cebb6, 0x0b55557a27ae938e
        .quad   0x2e618c9a8aedf39f, 0x000000000000002a

// 11 * G

        .quad   0xecc0e02dda0cdb9a, 0x015c024fa4c9a902
        .quad   0xd19b1aebe3191085, 0xf3dbc5332663da1b
        .quad   0x43ef2c54f2991652, 0xed5dc7ed7c178495
        .quad   0x6f1a39573b4315cf, 0x75841259fdedff54
        .quad   0x000000000000008a, 0x58874f92ce48c808
        .quad   0xdcac80e3f4819b5d, 0x3892331914a95336
        .quad   0x1bc8a90e8b42a4ab, 0xed2e95d4e0b9b82b
        .quad   0x3add566210bd0493, 0x9d0ca877054fb229
        .quad   0xfb303fcbba212984, 0x0000000000000096

// 13 * G

        .quad   0x1887848d32fbcda7, 0x4bec3b00ab38eff8
        .quad   0x3550a5e79ab88ee9, 0x32c45908e03c996a
        .quad   0x4eedd2beaf5b8661, 0x93f736cde1b4c238
        .quad   0xd7865d2b4924861a, 0x3e98f984c396ad9c
        .quad   0x000000000000007e, 0x291a01fb022a71c9
        .quad   0x6199eaaf9117e9f7, 0x26dfdd351cbfbbc3
        .quad   0xc1bd5d5838bc763f, 0x9c7a67ae5c1e212a
        .quad   0xced50a386d5421c6, 0x1a1926daa3ed5a08
        .quad   0xee58eb6d781feda9, 0x0000000000000108

// 15 * G

        .quad   0xe9afe337bcb8db55, 0x9b8d96981e3f92bd
        .quad   0x7875bd1c8fc0331d, 0xb91cce27dbd00ffe
        .quad   0xd697b532df128e11, 0xb8fbcc30b40a0852
        .quad   0x41558fc546d4300f, 0x6ad89abcb92465f0
        .quad   0x000000000000006b, 0x56343480a1475465
        .quad   0x46fd90cc446abdd9, 0x2148e2232c96c992
        .quad   0x7e9062c899470a80, 0x4b62106997485ed5
        .quad   0xdf0496a9bad20cba, 0x7ce64d2333edbf63
        .quad   0x68da271571391d6a, 0x00000000000001b4

// 17 * G

        .quad   0x76f817a853110ae0, 0xf8c3042af0d1a410
        .quad   0xdf4e799b5681380f, 0x760a69e674fe0287
        .quad   0xd66524f269250858, 0x99ee9e269fa2b3b4
        .quad   0xa0b874645923906a, 0x0ddb707f130eda13
        .quad   0x00000000000001b0, 0x35b9cb7c70e64647
        .quad   0xe6905594c2b755f5, 0xd2f6757f16adf420
        .quad   0xf9da564ef6dd0bf0, 0x8d68ac2b22a1323d
        .quad   0xb799534cf69910a9, 0xc111d4e4aeddd106
        .quad   0x683f1d7db16576db, 0x0000000000000085

// 19 * G

        .quad   0x78ff0b2418d6a19b, 0xfecf431e725bbde4
        .quad   0x9232557d7a45970d, 0xfa3b309636266967
        .quad   0xfff0acdb3790e7f1, 0x45b77e0755df547e
        .quad   0xc0f948c2d5a1a072, 0x8dcce486419c3487
        .quad   0x0000000000000099, 0xa9091a695bfd0575
        .quad   0xf5a4d89ea9fbfe44, 0xb0ec39991631c377
        .quad   0x73ad963ff2eb8cf9, 0xcc50eee365457727
        .quad   0x67d28aee2b7bcf4a, 0xc3942497535b245d
        .quad   0xd5da0626a021ed5c, 0x0000000000000137

// 21 * G

        .quad   0x42ef399693c8c9ed, 0x37ac920393a46d2d
        .quad   0xd9497eaed827d75b, 0x46257eae4d62a309
        .quad   0x19523e759c467fa9, 0x268bb98c2ed15e98
        .quad   0x3cc8550859ed3b10, 0xcbb2c11a742bd2fb
        .quad   0x00000000000001a1, 0xe60bc43c9cba4df5
        .quad   0x7c9b0f17649ccb61, 0xbeb43a372c63eec5
        .quad   0xdf741a53da483295, 0x180a296f6bafa7f7
        .quad   0xe83c0059c5193e6c, 0x2c12da7c5e40ce62
        .quad   0x209d7d4f8eeb3d48, 0x000000000000011a

// 23 * G

        .quad   0xa1c6a5ece2af535c, 0x07e1f1ac26ae5806
        .quad   0xe9e3f8e9a5ec53e2, 0x1f6f83fc9af5b0af
        .quad   0x490d234d0cdd4510, 0xee7a39ba785fb282
        .quad   0xdb1cacec5f547b8e, 0x0b275d7290159376
        .quad   0x00000000000001ae, 0xd815c3536fa0d000
        .quad   0x213b4450a8d23856, 0x3c27b27bb07dd0c2
        .quad   0x10843361ee97fcf4, 0xb431647844c2dc0e
        .quad   0x7d759ff890d05832, 0x68a2858fc068471c
        .quad   0xc97a825e53853806, 0x00000000000000f2

// 25 * G

        .quad   0x3f8c2460bf70ace0, 0xe41e0eb1c25d3fb1
        .quad   0x56e87e2aa648ff27, 0xa91856917c36ee4d
        .quad   0x1c772c8c5499994a, 0x0073102651b107b1
        .quad   0xa35874a6f5dff9d2, 0xe84c6d5c5a9a1834
        .quad   0x0000000000000154, 0x4325bce404c78230
        .quad   0xeede2a54672e6b6d, 0xd1e2370a6a5972f5
        .quad   0xdee3543572fbc1a0, 0xf66c2888151666a6
        .quad   0x15a923eb0022a0c7, 0xe22a28f80bb60d3f
        .quad   0x0fdce9171910473a, 0x00000000000000cd

// 27 * G

        .quad   0x357643017002d68b, 0xb215604492ec4568
        .quad   0x51353aeda0d3163c, 0x80b2123da719d483
        .quad   0x33f35187e135854d, 0x8739535d0e4f862c
        .quad   0x62a4d4eb889e646f, 0x373edf8218f9b6a7
        .quad   0x0000000000000160, 0xf3e6aeca5d90b740
        .quad   0x463ffe709d45acb3, 0x13b874f4a8bb572e
        .quad   0x1efa491ed92ebc54, 0x4a56f78e1a1b2201
        .quad   0x9fd193c5cf52c3bb, 0xe5828401ac06a3fa
        .quad   0x597050014dcfe1c5, 0x00000000000000f1

// 29 * G

        .quad   0x2c3927618eda25dc, 0xf33d8595d51f6d96
        .quad   0x4003ab8e847ffb9e, 0x5ca9bc06876d7291
        .quad   0x28bef38f7664a130, 0xf9f45131e86265ec
        .quad   0xb3c1fbfcb65a085f, 0xc644d6c94b68287d
        .quad   0x0000000000000174, 0x187bbbc4821a0c30
        .quad   0x0679927c26ebbfbd, 0x50c2732d706d303f
        .quad   0xbe0e21952ce0d90b, 0xb5cf5eb795ad34b7
        .quad   0x0233ef8fcb6441fc, 0x05acc95b41b7b782
        .quad   0xf3a7c2f87f419e68, 0x000000000000011a

// 31 * G

        .quad   0x2257d0e0c16a8803, 0x0dcfb5e488e24812
        .quad   0xfc14c1ac09cd6b22, 0xd65543a904c9d429
        .quad   0x7260a83ca5e7726c, 0xb574589657c2a661
        .quad   0x006a58cdb7307b7d, 0xe9920cf30f0c6615
        .quad   0x00000000000000d8, 0xca4677c739792d19
        .quad   0xaa1bd97c7b54318a, 0x139a868cae4cc263
        .quad   0xf76b8c3244d14790, 0x0aefb72cbed1aa30
        .quad   0x8b5406328f10c806, 0xdf09c13a214a30ec
        .quad   0xb023b5454a663987, 0x0000000000000127

// 33 * G

        .quad   0x5ea2e1fc649f308d, 0xa5ec59186b2ed12d
        .quad   0xe9a519a57aa53ac2, 0xabdbea7e2b77ef1a
        .quad   0xf381421a74236df0, 0x52086d482be92613
        .quad   0x8c76eb4e3c76f58e, 0x4195f0978fb969e6
        .quad   0x0000000000000028, 0x6be95a3dd3e11c4d
        .quad   0x88effd5c228b58f3, 0x00bd7216c16deb3a
        .quad   0xe7656ecbf3d138bf, 0x9e016769614ac5f2
        .quad   0x24d513abe063c663, 0x7b7a3bc869056d3a
        .quad   0x43eb08c656dc636b, 0x000000000000007e

// 35 * G

        .quad   0xdc1039c9ccd7d718, 0xa92ff614b5dcc8d8
        .quad   0xee4a618608f6b2ce, 0xb4806c84fda74023
        .quad   0xc4a780b56f97392b, 0xa267a642b593e0bf
        .quad   0x398b62069e0ba392, 0xc300757549630a78
        .quad   0x00000000000000dd, 0x3eb1d3ef241e07f4
        .quad   0xdeba4db422640a4d, 0x5c212522ee69e797
        .quad   0x9ab1178bd2c70142, 0x462796591a31db50
        .quad   0xa510936cb5d85bcf, 0x1b83431f0c30dbbf
        .quad   0xbd2d07f6ac7fc5cc, 0x00000000000000c1

// 37 * G

        .quad   0xf1ac4d59b557a36f, 0x8c64e76ae4780273
        .quad   0x0e58e26ee0980df2, 0xbd445763a2885604
        .quad   0x29ed0ae6af9d5749, 0xc35c5d56c1d59e42
        .quad   0x39e798352ded5867, 0x4f64a6c21832b671
        .quad   0x0000000000000094, 0x312bf98394fb2a03
        .quad   0x31a4be4056988296, 0xb85c564995a057c3
        .quad   0xdcbdbc2471c83f81, 0x26317da6b7991305
        .quad   0xfe4e6ff21865f859, 0x0c4b9624f26cb192
        .quad   0xb7ee1b02028ab741, 0x0000000000000150

// 39 * G

        .quad   0x0b704119ee33b77c, 0x5b4fa1d48083af67
        .quad   0xac0bf434e5fa3179, 0x256b0cc58626a1e2
        .quad   0x38d9fd62359c6ea7, 0x9e9661a49b5b9072
        .quad   0x5264126356a49902, 0xa0b8f411fbad6075
        .quad   0x0000000000000124, 0xd8dcdc61228b61a6
        .quad   0xf212e74b698e40ab, 0xa3caf2415944e762
        .quad   0x18dc59feb96825aa, 0xdc0b1240c690db48
        .quad   0x68937baa8796154c, 0x602a9a406bbd399c
        .quad   0x29616edc7335dce3, 0x0000000000000010

// 41 * G

        .quad   0x8e00ce952624381e, 0xddfda1a522cc2af6
        .quad   0x4c08c3ddc8297bfa, 0x16b931eaf495ccce
        .quad   0x85b85f23864a60c8, 0x52a523e4b28998a6
        .quad   0x63ebfd9d28830825, 0xa140ed79e85e24a7
        .quad   0x0000000000000175, 0xebeb760ec1028ecf
        .quad   0xf75dd758e7f3a3ec, 0x052a6e551fa28ebd
        .quad   0xb39e0e11ecf327da, 0x23de821b22c82111
        .quad   0xab59e580e9ee5632, 0x36f21343ca399be7
        .quad   0x9696d71855e2d4ed, 0x00000000000001b0

// 43 * G

        .quad   0x713e3083224f497e, 0x51f0b62fdee07d20
        .quad   0xa3a74e7a9b3d85ca, 0xfc66ad7aed7d37dd
        .quad   0x8ef0f94438fea396, 0x70678aa2ec1419af
        .quad   0xd55022d90544d8a0, 0x0148a165ec58e4fe
        .quad   0x000000000000018c, 0x895829067683adbf
        .quad   0x94edb92f76b688d2, 0x932d602b547ce17a
        .quad   0x67fd6098879b1cf1, 0x7a3037819f1a0bec
        .quad   0x2677e91db1d144cd, 0xebf7a83c7aa3bf24
        .quad   0xbbaa1f099e78869a, 0x000000000000010a

// 45 * G

        .quad   0xa32dec600fc95c1a, 0xc2954607b66b70c4
        .quad   0xdc8ea1ace5703f0f, 0x79189b7df8a1f2d9
        .quad   0x7b2df5e3f1972867, 0x7a58f7f28c147cc0
        .quad   0x79596b8fff2bc020, 0x69d186aca09e53b8
        .quad   0x0000000000000049, 0x9498a7cd000903a9
        .quad   0x3463f5d90b37564f, 0xe6ed9e879be328e1
        .quad   0xb8d5b2802eadae85, 0x35584a1bbcdb40a9
        .quad   0x15862a4232708841, 0x4d6ac21f3149fc7b
        .quad   0x1ec9b50cd8d3847d, 0x00000000000001e8

// 47 * G

        .quad   0x2fda63c9abd59d11, 0x0a56a130d1ecbb67
        .quad   0x9cee75a3a9c4dd66, 0x381864a0b9e922ac
        .quad   0x97233106c71dd0b2, 0xe4e4fe2714033ff8
        .quad   0x9cf5083ecc35882c, 0xe31f8907048afd5f
        .quad   0x00000000000000af, 0xd3065d2f1d90e1d6
        .quad   0x11ca41599f10673b, 0xebb760f478d825e7
        .quad   0x9276080b904982a6, 0xecea7f3276f06497
        .quad   0x605f079349209f88, 0xb4290cbbb54ff69a
        .quad   0xf95dc8657275fe9d, 0x0000000000000012

// 49 * G

        .quad   0x0c8cb45049efc0ad, 0x7258dab1ac4c04ca
        .quad   0x91d8c84e2e345fa8, 0x6bc2a2df52f62842
        .quad   0xf581b8b111dea9eb, 0x9d45c347ae499839
        .quad   0xcba40a63bbaba0d3, 0xcb98fa3c0b8c1d57
        .quad   0x00000000000000a5, 0x0b9bf46a2c8884b4
        .quad   0x4b963fbfb0b88b1d, 0x0c10f2ceebb72bb4
        .quad   0x5dd9775543d575c2, 0xb072c39d9da8bf83
        .quad   0x749ee467877e5b7e, 0x1409b01bf72e151b
        .quad   0xdc95654090d77b97, 0x0000000000000015

// 51 * G

        .quad   0xa8d916fffbcc9504, 0xfba689ef1d7be2dd
        .quad   0x1321ae1b1054cbc0, 0xc2edfe6af07390df
        .quad   0x3ba316cbf9beea26, 0xfdf9f5bde34fe9ba
        .quad   0x025d93b68145f3cc, 0x395ba51e278415a2
        .quad   0x0000000000000168, 0x8eb9c45edd5c087b
        .quad   0x0600aabed3a89e18, 0x849c36096e3aeba5
        .quad   0x97bc2b68badb600c, 0x24e5b174adeb9b3c
        .quad   0x52dd878f21c480ce, 0x39d9531942d3f579
        .quad   0xcc10f3ca041a2456, 0x0000000000000071

// 53 * G

        .quad   0x6285684cccb69906, 0x08153da9c9880816
        .quad   0xd3af581fba4fe12b, 0x4e210e637209a78e
        .quad   0x27e82f6f948100c4, 0xf8688be916895fb7
        .quad   0x7b3d0ffd310306df, 0xf6e249195ee693f7
        .quad   0x0000000000000143, 0xfd6ddaddd40c7861
        .quad   0x040a3dfbc4abee6a, 0x0f6a7a9de3b4cf8c
        .quad   0x4fdf64f503cf3bb3, 0x35437e8053d10cb1
        .quad   0x7dc73fdde42c2169, 0xc5611a0257510987
        .quad   0x3e8fcc9618eb2a74, 0x0000000000000105

// 55 * G

        .quad   0x84ad7ccebd470f5e, 0x7fe9ab4bda96ac4e
        .quad   0xbe17486b1e0b549a, 0x8cca93917cad27e6
        .quad   0x6472d4028e8da1a1, 0x7cb03e9fd9d0a79d
        .quad   0xb551e4155c6daca9, 0x52fc4b6d310ce7c4
        .quad   0x000000000000004b, 0x7a196cd230a36ef2
        .quad   0xfa03a23006a096ea, 0xd69609e345b53586
        .quad   0x10aa85895c5a084c, 0x00fb114a7dbae155
        .quad   0x619f44311a16a0b6, 0x385ea7907a1a7b2e
        .quad   0x85e54fe81461ae21, 0x0000000000000035

// 57 * G

        .quad   0x3475330a4e9a13e2, 0x8372c8fff95c8450
        .quad   0xf66fd5bc64b8a520, 0x4af300bbde9118b2
        .quad   0xef3c6d77a521b9f8, 0x5a8defe72e6dbf85
        .quad   0x4463da75efb25ffa, 0x53c3e7fcf3c902e0
        .quad   0x00000000000000dc, 0x33ad7f7fd9c4248f
        .quad   0xa9493190c62a5532, 0x4a3f82056a929f73
        .quad   0x3482530d0d3bd86a, 0xb62e7eb390dff3ea
        .quad   0xb13d0dd2caf9d989, 0x68073ee6c4d4f8f7
        .quad   0xe88fccd4fdbd992b, 0x0000000000000074

// 59 * G

        .quad   0x63be8a26eb16686b, 0xcba8524ec3472088
        .quad   0x1a90342d64373a8a, 0x055693c9b1344c69
        .quad   0xaae5c2934c222920, 0xc7223c5d98901999
        .quad   0x063c60342df29ead, 0xaeb454ad31876773
        .quad   0x0000000000000035, 0xcf4aa03c5381fa2e
        .quad   0xfd82c38cfaffe51a, 0xc9fd5fddd64ffec3
        .quad   0xb8cf8c44bc83d0b8, 0xe22f2ef3cb6efd45
        .quad   0x15a48db3660903f4, 0xdb0b0ca0aff1ba7f
        .quad   0x7ecbec147e7e43b4, 0x0000000000000018

// 61 * G

        .quad   0xcb53d8cfcfc376a1, 0x952bad1671543c41
        .quad   0xa5e7fce59a7b32d7, 0x7193c11a77dc0b39
        .quad   0x4cd724b1be8b1717, 0x8b6cd17d5b660d1a
        .quad   0x92ca7c732a1c7d8f, 0x544c4a011407425c
        .quad   0x0000000000000115, 0xb8eff8cd4a17604b
        .quad   0x56f22ee9c3fe5e24, 0xa834ff603afa032b
        .quad   0x03f78d54b7f553a8, 0xec097a3aed58c6a0
        .quad   0x79af485fef422cbf, 0x07996d2a399c872c
        .quad   0x3df9c6c0ac6485b3, 0x0000000000000115

// 63 * G

        .quad   0x0f5beb6fce8888e5, 0x75af7d025770ac8d
        .quad   0xc63996847586265e, 0x3ae99661308e125e
        .quad   0xe7f54fe4d51b0845, 0x1ca21b5affa0ddc1
        .quad   0xe82f799acb0a6e8e, 0x32753b64640c457f
        .quad   0x00000000000001c1, 0xe9d15ad2a03dba15
        .quad   0xaf657b5bf664a2ac, 0x13f78f82f0071283
        .quad   0x05d3dbdcec1896bc, 0x595e8c353aa22380
        .quad   0x1a9e093286414006, 0x6d81ac89b205d796
        .quad   0x47e184197a053817, 0x0000000000000153

// The radix 2^58 entries

// 1 * G

        .quad   0x017e7e31c2e5bd66, 0x022cf0615a90a6fe, 0x00127a2ffa8de334
        .quad   0x01dfbf9d64a3f877, 0x006b4d3dbaa14b5e, 0x014fed487e0a2bd8
        .quad   0x015b4429c6481390, 0x03a73678fb2d988e, 0x00c6858e06b70404
        .quad   0x00be94769fd16650, 0x031c21a89cb09022, 0x039013fad0761353
        .quad   0x02657bd099031542, 0x03273e662c97ee72, 0x01e6d11a05ebef45
        .quad   0x03d1bd998f544495, 0x03001172297ed0b1, 0x011839296a789a3b

// 3 * G

        .quad   0x01919d2ede37ad7d, 0x0124218b0cba8169, 0x03d16b59fe21baeb
        .quad   0x0128e920c814769a, 0x012d7a8dd1ad3f16, 0x008f66ae796b5e84
        .quad   0x0159479b52a6e5b1, 0x0065776475a992d6, 0x01a73d352443de29
        .quad   0x03588ca1ee86c0e5, 0x01726f24e9641097, 0x00ed1dec3c70cf10
        .quad   0x033e3715d6c0b56b, 0x03a355ceec2e2dd4, 0x02a740c5f4be2ac7
        .quad   0x03814f2f1557fa82, 0x0377665e7e1b1b2a, 0x013e9b03b97dfa62

// 5 * G

        .quad   0x01ab5096ec8f3078, 0x01f879b624c5ce35, 0x03eaf137e79a329d
        .quad   0x01b578c0508dc44b, 0x00f177ace4383c0c, 0x014fc34933c0f6ae
        .quad   0x00eb0bf7a596efdb, 0x00cb1cf6f0ce4701, 0x00652bf3c52927a4
        .quad   0x033cc3e8deb090cb, 0x0001c95cd53dfe05, 0x000211cf5ff79d1f
        .quad   0x03241cb3cdd0c455, 0x01a0347087bb6897, 0x01cb80147b7605f2
        .quad   0x00112911cd8fe8e8, 0x035bb228adcc452a, 0x015be6ef1bdd6601

// 7 * G

        .quad   0x01cead882816ecd4, 0x014fd43f70986680, 0x01f30dce3bbc46f9
        .quad   0x002aff1a6363269b, 0x02f7114c5d8c308d, 0x01520c8a3c0634b0
        .quad   0x0073a0c5f22e0e8f, 0x018d1bbad97f682c, 0x0056d5d1d99d5b7f
        .quad   0x006b8bc90525251b, 0x019c4a9777bf1ed7, 0x0234591ce1a5f9e7
        .quad   0x024f37b278ae548e, 0x0226cbde556bd0f2, 0x02093c375c76f662
        .quad   0x0168478b5c582d02, 0x0284434760c5e8e7, 0x003d2d1b7d9baaa2

// 9 * G

        .quad   0x0345627967cbe207, 0x002eaf61734a1987, 0x016df725a318f4f5
        .quad   0x00e584d368d7cf15, 0x01b8c6b6657429e1, 0x0221d1a64b12ac51
        .quad   0x016d488ed34541b9, 0x00609a8bd6fc55c5, 0x01585389e359e1e2
        .quad   0x02a0ea86b9ad2a4e, 0x030aba4a2203cd0e, 0x02ecf4abfd87d736
        .quad   0x01d5815eb2103fd5, 0x023ddb446e0d69e5, 0x03873aedb2096e89
        .quad   0x02e938e3088a654e, 0x03ce7c2d5555e89e, 0x002a2e618c9a8aed

// 11 * G

        .quad   0x00c0e02dda0cdb9a, 0x030093e9326a40bb, 0x01aebe3191085015
        .quad   0x00cc998f686f466c, 0x00f2991652f3dbc5, 0x0305e12550fbcb15
        .quad   0x00315cfed5dc7ed7, 0x03fd51bc68e55ced, 0x008a75841259fded
        .quad   0x00874f92ce48c808, 0x032038fd2066d756, 0x0331914a95336dca
        .quad   0x003a2d0a92ace248, 0x00e0b9b82b1bc8a9, 0x002f4124fb4ba575
        .quad   0x00fb2293add56621, 0x00a6127432a1dc15, 0x0096fb303fcbba21

// 13 * G

        .quad   0x0087848d32fbcda7, 0x030ec02ace3bfe06, 0x025e79ab88ee94be
        .quad   0x002380f265a8d542, 0x02af5b866132c459, 0x006d308e13bb74af
        .quad   0x024861a93f736cde, 0x02b6735e1974ad24, 0x007e3e98f984c396
        .quad   0x011a01fb022a71c9, 0x027aabe445fa7dca, 0x01d351cbfbbc3619
        .quad   0x0160e2f1d8fc9b7f, 0x025c1e212ac1bd5d, 0x03550871a71e99eb
        .quad   0x02d5a08ced50a386, 0x03b6a468649b6a8f, 0x0108ee58eb6d781f

// 15 * G

        .quad   0x01afe337bcb8db55, 0x0365a6078fe4af7a, 0x03d1c8fc0331d9b8
        .quad   0x009f6f403ff9e1d6, 0x02df128e11b91cce, 0x01028214b5a5ed4c
        .quad   0x014300fb8fbcc30b, 0x0197c105563f151b, 0x006b6ad89abcb924
        .quad   0x02343480a1475465, 0x036433111aaf7655, 0x022232c96c99246f
        .quad   0x0322651c2a008523, 0x0197485ed57e9062, 0x02b4832e92d8841a
        .quad   0x02dbf63df0496a9b, 0x0075a9f399348ccf, 0x01b468da27157139

// 17 * G

        .quad   0x02f817a853110ae0, 0x00c10abc3469041d, 0x0399b5681380ff8c
        .quad   0x0399d3f80a1f7d39, 0x0269250858760a69, 0x03e8aced3599493c
        .quad   0x023906a99ee9e269, 0x03684e82e1d19164, 0x01b00ddb707f130e
        .quad   0x01b9cb7c70e64647, 0x00156530add57d4d, 0x0357f16adf420e69
        .quad   0x013bdb742fc34bd9, 0x0322a1323df9da56, 0x01a6442a635a2b0a
        .quad   0x01dd106b799534cf, 0x01db6f04475392bb, 0x0085683f1d7db165

// 19 * G

        .quad   0x00ff0b2418d6a19b, 0x03d0c79c96ef791e, 0x0157d7a45970dfec
        .quad   0x0258d899a59e48c9, 0x033790e7f1fa3b30, 0x0177d51fbffc2b36
        .quad   0x021a07245b77e075, 0x00d21f03e5230b56, 0x00998dcce486419c
        .quad   0x01091a695bfd0575, 0x013627aa7eff912a, 0x039991631c377f5a
        .quad   0x00ffcbae33e6c3b0, 0x036545772773ad96, 0x02def3d2b3143bb8
        .quad   0x01b245d67d28aee2, 0x03b5730e50925d4d, 0x0137d5da0626a021

// 21 * G

        .quad   0x02ef399693c8c9ed, 0x032480e4e91b4b50, 0x03eaed827d75b37a
        .quad   0x02b9358a8c276525, 0x019c467fa946257e, 0x03b457a606548f9d
        .quad   0x02d3b10268bb98c2, 0x034becf321542167, 0x01a1cbb2c11a742b
        .quad   0x020bc43c9cba4df5, 0x02c3c5d92732d879, 0x03a372c63eec57c9
        .quad   0x014f6920ca56fad0, 0x036bafa7f7df741a, 0x01464f9b06028a5b
        .quad   0x000ce62e83c0059c, 0x00f520b04b69f179, 0x011a209d7d4f8eeb

// 23 * G

        .quad   0x01c6a5ece2af535c, 0x007c6b09ab9601a8, 0x038e9a5ec53e207e
        .quad   0x03f26bd6c2bfa78f, 0x010cdd45101f6f83, 0x0217eca0924348d3
        .quad   0x0147b8eee7a39ba7, 0x024ddb6c72b3b17d, 0x01ae0b275d729015
        .quad   0x0015c3536fa0d000, 0x02d1142a348e15b6, 0x0327bb07dd0c2213
        .quad   0x0187ba5ff3d0f09e, 0x0044c2dc0e108433, 0x0034160cad0c591e
        .quad   0x028471c7d759ff89, 0x00e019a28a163f01, 0x00f2c97a825e5385

// 25 * G

        .quad   0x038c2460bf70ace0, 0x0383ac70974fec4f, 0x03e2aa648ff27e41
        .quad   0x0245f0dbb9355ba1, 0x005499994aa91856, 0x006c41ec471dcb23
        .quad   0x01ff9d2007310265, 0x0060d28d61d29bd7, 0x0154e84c6d5c5a9a
        .quad   0x0325bce404c78230, 0x038a9519cb9adb50, 0x0370a6a5972f5eed
        .quad   0x00d5cbef06834788, 0x00151666a6dee354, 0x0008a831fd9b0a22
        .quad   0x0360d3f15a923eb0, 0x011ceb88a8a3e02e, 0x00cd0fdce9171910

// 27 * G

        .quad   0x017643017002d68b, 0x01581124bb115a0d, 0x03aeda0d3163cb21
        .quad   0x00f69c67520d44d4, 0x03e135854d80b212, 0x0393e18b0cfcd461
        .quad   0x01e646f8739535d0, 0x02da9d8a9353ae22, 0x0160373edf8218f9
        .quad   0x03e6aeca5d90b740, 0x03ff9c27516b2cfc, 0x034f4a8bb572e463
        .quad   0x007b64baf1504ee1, 0x021a1b22011efa49, 0x03d4b0eed295bde3
        .quad   0x006a3fa9fd193c5c, 0x038717960a1006b0, 0x00f1597050014dcf

// 29 * G

        .quad   0x003927618eda25dc, 0x0361657547db658b, 0x02b8e847ffb9ef33
        .quad   0x001a1db5ca45000e, 0x037664a1305ca9bc, 0x0218997b0a2fbce3
        .quad   0x01a085ff9f45131e, 0x00a1f6cf07eff2d9, 0x0174c644d6c94b68
        .quad   0x007bbbc4821a0c30, 0x02649f09baefef46, 0x0332d706d303f067
        .quad   0x0254b383642d4309, 0x0395ad34b7be0e21, 0x02d9107f2d73d7ad
        .quad   0x037b7820233ef8fc, 0x0279a016b3256d06, 0x011af3a7c2f87f41

// 31 * G

        .quad   0x0257d0e0c16a8803, 0x03ed792238920488, 0x001ac09cd6b220dc
        .quad   0x02a4132750a7f053, 0x00a5e7726cd65543, 0x01f0a9985c982a0f
        .quad   0x0307b7db57458965, 0x01985401a96336dc, 0x00d8e9920cf30f0c
        .quad   0x024677c739792d19, 0x02f65f1ed50c62b2, 0x0068cae4cc263aa1
        .quad   0x00c913451e404e6a, 0x00bed1aa30f76b8c, 0x03c4320182bbedcb
        .quad   0x00a30ec8b5406328, 0x00e61f7c2704e885, 0x0127b023b5454a66

// 33 * G

        .quad   0x02a2e1fc649f308d, 0x0316461acbb44b57, 0x019a57aa53ac2a5e
        .quad   0x01f8addfbc6ba694, 0x0274236df0abdbea, 0x02fa4984fce05086
        .quad   0x036f58e52086d482, 0x01a79a31dbad38f1, 0x00284195f0978fb9
        .quad   0x03e95a3dd3e11c4d, 0x03ff5708a2d63cda, 0x03216c16deb3a88e
        .quad   0x032fcf44e2fc02f5, 0x01614ac5f2e7656e, 0x0018f198e78059da
        .quad   0x0056d3a24d513abe, 0x018dadede8ef21a4, 0x007e43eb08c656dc

// 35 * G

        .quad   0x001039c9ccd7d718, 0x03fd852d77323637, 0x0218608f6b2cea92
        .quad   0x0213f69d008fb929, 0x016f97392bb4806c, 0x0164f82ff129e02d
        .quad   0x00ba392a267a642b, 0x0029e0e62d881a78, 0x00ddc30075754963
        .quad   0x02b1d3ef241e07f4, 0x02936d089902934f, 0x02522ee69e797deb
        .quad   0x022f4b1c05097084, 0x011a31db509ab117, 0x017616f3d189e596
        .quad   0x030dbbfa510936cb, 0x0317306e0d0c7c30, 0x00c1bd2d07f6ac7f

// 37 * G

        .quad   0x01ac4d59b557a36f, 0x0139dab91e009cfc, 0x0226ee0980df28c6
        .quad   0x018e8a2158103963, 0x02af9d5749bd4457, 0x007567908a7b42b9
        .quad   0x02d5867c35c5d56c, 0x02d9c4e79e60d4b7, 0x00944f64a6c21832
        .quad   0x012bf98394fb2a03, 0x012f9015a620a58c, 0x0164995a057c331a
        .quad   0x0091c720fe06e171, 0x02b7991305dcbdbc, 0x02197e16498c5f69
        .quad   0x02cb192fe4e6ff21, 0x02dd04312e5893c9, 0x0150b7ee1b02028a

// 39 * G

        .quad   0x03704119ee33b77c, 0x03e8752020ebd9c2, 0x03434e5fa31795b4
        .quad   0x0316189a878ab02f, 0x02359c6ea7256b0c, 0x02d6e41c8e367f58
        .quad   0x02499029e9661a49, 0x0181d54990498d5a, 0x0124a0b8f411fbad
        .quad   0x00dcdc61228b61a6, 0x00b9d2da63902af6, 0x032415944e762f21
        .quad   0x03fae5a096aa8f2b, 0x00c690db4818dc59, 0x01e585533702c490
        .quad   0x03d399c68937baa8, 0x03738d80aa6901ae, 0x001029616edc7335

// 41 * G

        .quad   0x0200ce952624381e, 0x03686948b30abda3, 0x003ddc8297bfaddf
        .quad   0x03abd25733393023, 0x03864a60c816b931, 0x00a26629a16e17c8
        .quad   0x003082552a523e4b, 0x00929d8faff674a2, 0x0175a140ed79e85e
        .quad   0x03eb760ec1028ecf, 0x0375d639fce8fb3a, 0x02e551fa28ebdf75
        .quad   0x0047b3cc9f6814a9, 0x0322c82111b39e0e, 0x027b958c88f7a086
        .quad   0x0399be7ab59e580e, 0x0353b4dbc84d0f28, 0x01b09696d71855e2

// 43 * G

        .quad   0x013e3083224f497e, 0x002d8bf7b81f481c, 0x00e7a9b3d85ca51f
        .quad   0x01ebb5f4df768e9d, 0x0038fea396fc66ad, 0x0305066be3bc3e51
        .quad   0x004d8a070678aa2e, 0x0393fb55408b6415, 0x018c0148a165ec58
        .quad   0x015829067683adbf, 0x036e4bddada234a2, 0x0202b547ce17a94e
        .quad   0x02621e6c73c64cb5, 0x019f1a0bec67fd60, 0x007451335e8c0de0
        .quad   0x023bf242677e91db, 0x021a6bafdea0f1ea, 0x010abbaa1f099e78

// 45 * G

        .quad   0x032dec600fc95c1a, 0x015181ed9adc3128, 0x021ace5703f0fc29
        .quad   0x01f7e287cb67723a, 0x03f197286779189b, 0x03051f301ecb7d78
        .quad   0x02bc0207a58f7f28, 0x014ee1e565ae3ffc, 0x004969d186aca09e
        .quad   0x0098a7cd000903a9, 0x00fd7642cdd593e5, 0x01e879be328e1346
        .quad   0x0200bab6ba179bb6, 0x03bcdb40a9b8d5b2, 0x009c22104d561286
        .quad   0x009fc7b15862a423, 0x0211f535ab087cc5, 0x01e81ec9b50cd8d3

// 47 * G

        .quad   0x03da63c9abd59d11, 0x01a84c347b2ed9cb, 0x035a3a9c4dd660a5
        .quad   0x0282e7a48ab273b9, 0x02c71dd0b2381864, 0x0100cffe25c8cc41
        .quad   0x035882ce4e4fe271, 0x03f57e73d420fb30, 0x00afe31f8907048a
        .quad   0x03065d2f1d90e1d6, 0x02905667c419cef4, 0x020f478d825e711c
        .quad   0x002e41260a9baedd, 0x0276f06497927608, 0x024827e23b3a9fcc
        .quad   0x00ff69a605f07934, 0x03fa76d0a432eed5, 0x0012f95dc8657275

// 49 * G

        .quad   0x008cb45049efc0ad, 0x0236ac6b13013283, 0x0084e2e345fa8725
        .quad   0x037d4bd8a10a4763, 0x0111dea9eb6bc2a2, 0x0392660e7d606e2c
        .quad   0x02ba0d39d45c347a, 0x00755f2e90298eee, 0x00a5cb98fa3c0b8c
        .quad   0x039bf46a2c8884b4, 0x018fefec2e22c742, 0x032ceebb72bb44b9
        .quad   0x01550f55d7083043, 0x019da8bf835dd977, 0x01df96dfac1cb0e7
        .quad   0x02e151b749ee4678, 0x01ee5c5026c06fdc, 0x0015dc95654090d7

// 51 * G

        .quad   0x00d916fffbcc9504, 0x01a27bc75ef8b76a, 0x02e1b1054cbc0fba
        .quad   0x01abc1ce437c4c86, 0x03f9beea26c2edfe, 0x00d3fa6e8ee8c5b2
        .quad   0x005f3ccfdf9f5bde, 0x00568809764eda05, 0x0168395ba51e2784
        .quad   0x02b9c45edd5c087b, 0x002aafb4ea278623, 0x036096e3aeba5060
        .quad   0x01a2eb6d80321270, 0x00adeb9b3c97bc2b, 0x0071203389396c5d
        .quad   0x013f57952dd878f2, 0x009158e7654c650b, 0x0071cc10f3ca041a

// 53 * G

        .quad   0x0285684cccb69906, 0x014f6a7262020598, 0x0181fba4fe12b081
        .quad   0x018dc8269e3b4ebd, 0x03948100c44e210e, 0x01a257edc9fa0bdb
        .quad   0x00306dff8688be91, 0x024fddecf43ff4c4, 0x0143f6e249195ee6
        .quad   0x016ddaddd40c7861, 0x028f7ef12afb9abf, 0x03a9de3b4cf8c040
        .quad   0x03d40f3ceecc3da9, 0x0053d10cb14fdf64, 0x010b085a4d50dfa0
        .quad   0x01109877dc73fdde, 0x00a9d3158468095d, 0x01053e8fcc9618eb

// 55 * G

        .quad   0x00ad7ccebd470f5e, 0x026ad2f6a5ab13a1, 0x0086b1e0b549a7fe
        .quad   0x0245f2b49f9af85d, 0x028e8da1a18cca93, 0x027429e7591cb500
        .quad   0x02daca97cb03e9fd, 0x039f12d547905571, 0x004b52fc4b6d310c
        .quad   0x02196cd230a36ef2, 0x00e88c01a825ba9e, 0x009e345b53586fa0
        .quad   0x0225716821335a58, 0x027dbae15510aa85, 0x0285a82d803ec452
        .quad   0x01a7b2e619f44311, 0x02b884e17a9e41e8, 0x003585e54fe81461

// 57 * G

        .quad   0x0075330a4e9a13e2, 0x00b23ffe5721140d, 0x015bc64b8a520837
        .quad   0x02ef7a4462cbd9bf, 0x03a521b9f84af300, 0x039b6fe17bcf1b5d
        .quad   0x0325ffa5a8defe72, 0x000b81118f69d7be, 0x00dc53c3e7fcf3c9
        .quad   0x03ad7f7fd9c4248f, 0x024c64318a954c8c, 0x002056a929f73a94
        .quad   0x003434ef61a928fe, 0x0390dff3ea348253, 0x02be76626d8b9fac
        .quad   0x014f8f7b13d0dd2c, 0x0264ada01cfb9b13, 0x0074e88fccd4fdbd

// 59 * G

        .quad   0x03be8a26eb16686b, 0x021493b0d1c82218, 0x0342d64373a8acba
        .quad   0x0326c4d131a46a40, 0x034c222920055693, 0x022406666ab970a4
        .quad   0x0329eadc7223c5d9, 0x019dcc18f180d0b7, 0x0035aeb454ad3187
        .quad   0x034aa03c5381fa2e, 0x00b0e33ebff946b3, 0x01fddd64ffec3fd8
        .quad   0x0112f20f42e327f5, 0x03cb6efd45b8cf8c, 0x018240fd388bcbbc
        .quad   0x031ba7f15a48db36, 0x010ed36c2c3282bf, 0x00187ecbec147e7e

// 61 * G

        .quad   0x0353d8cfcfc376a1, 0x02eb459c550f1072, 0x03ce59a7b32d7952
        .quad   0x0069df702ce6979f, 0x01be8b17177193c1, 0x02d983469335c92c
        .quad   0x01c7d8f8b6cd17d5, 0x0109724b29f1cca8, 0x0115544c4a011407
        .quad   0x00eff8cd4a17604b, 0x008bba70ff97892e, 0x03f603afa032b56f
        .quad   0x0152dfd54ea2a0d3, 0x02ed58c6a003f78d, 0x03d08b2ffb025e8e
        .quad   0x01c872c79af485fe, 0x0216cc1e65b4a8e6, 0x01153df9c6c0ac64

// 63 * G

        .quad   0x035beb6fce8888e5, 0x03df4095dc2b2343, 0x016847586265e75a
        .quad   0x0184c238497b18e6, 0x00d51b08453ae996, 0x03e8377079fd53f9
        .quad   0x00a6e8e1ca21b5af, 0x0115ffa0bde66b2c, 0x01c132753b64640c
        .quad   0x01d15ad2a03dba15, 0x015ed6fd9928ab3a, 0x00f82f0071283af6
        .quad   0x0373b0625af04fde, 0x013aa2238005d3db, 0x019050019657a30d
        .quad   0x005d7961a9e09328, 0x00e05db606b226c8, 0x015347e184197a05

// 65 * G

        .quad   0x0220742a3a199008, 0x014555de3e11512e, 0x0295294b5bb57b76
        .quad   0x0186808e18334202, 0x027b0cbfe2d78bba, 0x02f04e44638f5638
        .quad   0x034cb8c9249faa77, 0x0347477e733d5bbe, 0x0088cf00856250b5
        .quad   0x03a52497eac95796, 0x0218090c4ff70cd2, 0x0238b77a4af68882
        .quad   0x0310396d7e51a93c, 0x035a4cff4cf9debf, 0x02d2e425b4e65f9a
        .quad   0x018f489fbd116fbc, 0x02e23a21554189bf, 0x01f4a90b77abdeca

// 67 * G

        .quad   0x003c408de269096a, 0x00c1b2b871678e46, 0x03478cd900addd76
        .quad   0x02d65c1ccc445ae8, 0x039a48c37be117bf, 0x0087d1a448a995e7
        .quad   0x01100fe439f73417, 0x005812800789b9f3, 0x00897444a8e1e3eb
        .quad   0x01917790490d9309, 0x031f2da2fa9d4286, 0x0062b37586d91347
        .quad   0x029511507ecd1c45, 0x030bce88fa75a808, 0x0051fb1c60dd67c6
        .quad   0x0287b62c149a1793, 0x028aa2c35f0a9f5d, 0x000f53373874693f

// 69 * G

        .quad   0x018859a4df52a9b6, 0x0071efe3d90e8824, 0x0045a5fbf6cbcab4
        .quad   0x020f701ae9754cc2, 0x013ab277595bb39c, 0x02bfd25460ec1bd3
        .quad   0x0296e1670a12a5f1, 0x022ca972fb5d2960, 0x001cca70b1e1ee4b
        .quad   0x03033e442f431f17, 0x037b3502e6efd27b, 0x01edc3b8e7cd9eb8
        .quad   0x0200cbe5f7037f7f, 0x03c30100a95d35de, 0x039e762dca22e2a5
        .quad   0x0225caebf5fc6e81, 0x005622f45d55601f, 0x00faee895c5567d1

// 71 * G

        .quad   0x02496f9d0d4b257b, 0x024b7c46383ffb3e, 0x004692f2389fc414
        .quad   0x00bcced9260222c7, 0x02062d5c72df2c52, 0x021c343eaa3bcd9b
        .quad   0x03d087460291765e, 0x02256d4d78b793b4, 0x01048dad119e2014
        .quad   0x02800fba8f3a49ea, 0x027239ab481b0bff, 0x02188e1b39dcc45f
        .quad   0x01d157a4f504965a, 0x02add33adfe6ae57, 0x021e375c31e0216d
        .quad   0x00c3d15935c6789e, 0x03d79f182a5fa47d, 0x013c23c31b0d2fb9

// 73 * G

        .quad   0x0016a86e871cebde, 0x02ffe1ceec06d12f, 0x0310dcf99f233178
        .quad   0x00e267478d8e0808, 0x02db98922b40a38f, 0x004224a09f5a29e2
        .quad   0x009de3609b24b24d, 0x03be7fed814ce41c, 0x0175390e66e973c9
        .quad   0x0137f13d4c1c76c7, 0x01ab095567139966, 0x01083005e4e5f25a
        .quad   0x013c3c92467ab408, 0x028e673384af5eb2, 0x02508d2ff61fbbbe
        .quad   0x03d26a3b43e60556, 0x03cdee12afb49d4a, 0x0000eb7757b15cba

// 75 * G

        .quad   0x01864b112fd7cc3e, 0x022d94cfee4522f9, 0x038c491d1f64f7c2
        .quad   0x001de75772abb7ab, 0x028bbfa62d9978c4, 0x01b97d257d23d20a
        .quad   0x01a5e26de3db59f1, 0x018d3349964f202f, 0x0103ebfaf8e5e4a0
        .quad   0x01e916c2958590bb, 0x03febc02e326010b, 0x03df94bb9fc0d4e4
        .quad   0x007026ad88b9c100, 0x0118c5f829087cac, 0x0034369cec461c19
        .quad   0x00d39f0aa15e0094, 0x023b4efac9d7df1f, 0x004f2c6f34852618

// 77 * G

        .quad   0x009fcd939590162d, 0x01006119f0824602, 0x03e88407ea3d61bd
        .quad   0x02314ed91bb66906, 0x01bb90d56125356b, 0x02ff33f21629b06a
        .quad   0x01a0c0ae73c6a06f, 0x02b9f8ee723b6250, 0x00ba2d4648a6f879
        .quad   0x02aa7035460273ea, 0x0032df8b7ccdde5c, 0x02b8cf1b38fa14f7
        .quad   0x02851fef187a51bc, 0x016ea5530c7bba85, 0x032a9d2299f4b090
        .quad   0x01b551e324c569ab, 0x00b15747c22a500d, 0x0139980a308d2e68

// 79 * G

        .quad   0x026c148f20520d17, 0x02056e20969f73c8, 0x02711e62027ef685
        .quad   0x02c8865a7ad691eb, 0x00ab3334e8a9c5ab, 0x013fc4c8d4c7cd3a
        .quad   0x037ee7911abaca7a, 0x01925b43e0d2725f, 0x0102b119cf781b99
        .quad   0x0028eebeea5eddb2, 0x00ec023560ec5c35, 0x01a192a14a9db948
        .quad   0x006dfa67e1ac1168, 0x003a388230de4d56, 0x030e5af86635d402
        .quad   0x038e187985d76aa9, 0x020edb1b1aa9662b, 0x0178a456534a8c3e

// 81 * G

        .quad   0x02339416299c8ae0, 0x0282c0a69ec94796, 0x036b0a4731872575
        .quad   0x01c489ed7248d5df, 0x032be7ee8109f671, 0x01991aef114e07f5
        .quad   0x03469cc842de44d2, 0x009aef35f5db5b58, 0x01d1bba380289a77
        .quad   0x021b2160cbb90f01, 0x003221c3de9998bb, 0x015dfca8343eb93b
        .quad   0x02185b8788ec12d3, 0x03172ebc8afec036, 0x00d4a6e40aa603a4
        .quad   0x0270f3e541c9ce6e, 0x01330d6f5a7a4701, 0x01703aee0f7ad824

// 83 * G

        .quad   0x03e70061aa455066, 0x01adb0bac5cf50e7, 0x0384788266c5943a
        .quad   0x01988d4627e67728, 0x03c084bcadb27ba0, 0x00052d613e4d9799
        .quad   0x012fae380eef8a85, 0x0361261e9711c852, 0x00ee23348a012184
        .quad   0x00bc933b1f47b3a9, 0x0282aa6fe6056757, 0x03eef2e51f0ef237
        .quad   0x006a65439f104f15, 0x02392843067711f4, 0x036af40cad437b8f
        .quad   0x0021245afa7b9fb9, 0x03d047cf41d3ab30, 0x001a643c3b3f641d

// 85 * G

        .quad   0x007ad00b3b7d0343, 0x00fc4d6b19781f78, 0x008c18ec5a6a0f5a
        .quad   0x01c5dcd6ffd9defe, 0x024f05574f2fb2f1, 0x0180cd609e520491
        .quad   0x00ea7dc1ac2036d3, 0x036f7504ee3b6c4a, 0x00d817da1cad286e
        .quad   0x00cde2706d617b63, 0x00088f9c88b60873, 0x03bbf5213ee3cec1
        .quad   0x03226e2c094ab906, 0x027d3b50bc5973c2, 0x020bc9f5d463883b
        .quad   0x03b53db176a34274, 0x00a777b21a64bb53, 0x01b561925a7e611d

// 87 * G

        .quad   0x00e586ce88cdb2d4, 0x01f8576db932c154, 0x03e8d4f1fcd901f7
        .quad   0x037434360102bddb, 0x0040ed327ea73bf7, 0x03d8cef2b90f26cb
        .quad   0x003f5c346ef71bee, 0x03c3e16242320fef, 0x00956941e97ba91f
        .quad   0x00b29fa04db5def2, 0x02d19fee6fa4cfd4, 0x0370c3de0b51e782
        .quad   0x00e756a9a4631e24, 0x03745d6d67a9eaaa, 0x00d5fd482849e6e7
        .quad   0x006ff340a18bf966, 0x02a99985a745d36c, 0x00df195a395876f2

// 89 * G

        .quad   0x00ea4d5af9c53ed9, 0x00e8d480d75aa3be, 0x02407aa6fec7e6e8
        .quad   0x03a82076fc3aa7ae, 0x00d4125badbde215, 0x03b52bbdba5fc581
        .quad   0x026f5d3f05d9f4c7, 0x017d16474bd75529, 0x0054b37d5bfae1cd
        .quad   0x01d2926adb7df7d1, 0x01f265eeb8af1d9c, 0x01e35e906aa8f6b2
        .quad   0x00ee938e81eb93c3, 0x03a167aae5f0b07e, 0x02b208c983cb0d3a
        .quad   0x037a4ce09be3ce81, 0x000f7a81117add7e, 0x004335f81df3a5b4

// 91 * G

        .quad   0x00d972e5067e2441, 0x0196c4ceb77ad6f2, 0x0290a109319c45b3
        .quad   0x01578dab0806c2df, 0x01e5ffb047a94310, 0x03146c77581da9ed
        .quad   0x0374856f52d9ec5c, 0x02057b5488f44566, 0x01f569893b956b8d
        .quad   0x038be74d2a8e7370, 0x00d7d013e3e0f51f, 0x01bb311646df9d73
        .quad   0x02d7003e22cb6bb6, 0x035d2839dfc6057a, 0x001b113cf8582220
        .quad   0x03a0929b0223927f, 0x001ef61bfd633d7e, 0x00659ca6c9238031

// 93 * G

        .quad   0x02e2792e7c45e607, 0x02bde4ea5d3fe678, 0x01906fdc75398c77
        .quad   0x0311f0e969e23638, 0x0355aa6ad528ef00, 0x03798519e198b9a5
        .quad   0x00ce6bd144b277cc, 0x03aa53484a58f4f4, 0x00f1349be21c3783
        .quad   0x008fb0b5b6d01f0e, 0x0016c6e4fd6a25ab, 0x016c4d8d8aa978e3
        .quad   0x027e09620d38f496, 0x0067c662e31bd6fe, 0x02240be7fd7ec637
        .quad   0x025a1a36d6084378, 0x0043315f2a4a6946, 0x0106734130e618e1

// 95 * G

        .quad   0x004fce04730f0ca9, 0x0276003f3ff36e25, 0x0289917990e214d1
        .quad   0x01a47f043bb816e1, 0x019b5a66e8a20e1d, 0x030d590715103eb8
        .quad   0x01a42091f36b3cc8, 0x00089855cc5ce36c, 0x00fe55d40008cb5b
        .quad   0x03a3abea114d0fef, 0x01e868ea4d315602, 0x01fad0c8d7b0f8fe
        .quad   0x0244514056253a0e, 0x02ec3ea188e9ba48, 0x025321081a26b815
        .quad   0x00ba4f39a8d21ddb, 0x02e6a6d296c08100, 0x00ee047dbd50f46d

// 97 * G

        .quad   0x0106803fa42ba4a0, 0x0207258d7a9e2470, 0x02d14d51fd76381d
        .quad   0x00f58e9327d7d6b1, 0x019fed6bb9a84871, 0x039c46fff8744f85
        .quad   0x025bd8107a8456ed, 0x00cfc2639a70825c, 0x00b962dbd2455007
        .quad   0x00354d2b7484b4f3, 0x02f1f7ee4459af0b, 0x00e9c71be5c9b974
        .quad   0x0368df45ccdbc709, 0x0349827719c820fd, 0x004c339f17954499
        .quad   0x03225ffc3b2f58bd, 0x00f102e775a1175c, 0x00e214bc30c2ec92

// 99 * G

        .quad   0x03ec4abb6845151c, 0x035f3dafdc318ddc, 0x0186ff25e9690b4a
        .quad   0x0084fb5b343c1014, 0x0150901758f1a08e, 0x02ca9c6a72f0a1da
        .quad   0x02fabba456b453c2, 0x006976a1b9d82b63, 0x018af68c0538b408
        .quad   0x01294a31aa1e82f8, 0x03577024e5402ee4, 0x03b5f403057dec04
        .quad   0x00b2a70f97849a23, 0x01e1f431c74c7777, 0x007c3fa31442ca51
        .quad   0x03ba4e94e02610b3, 0x01cec8f571e4650b, 0x00ccbf5192263f6a

// 101 * G

        .quad   0x0146e8cf249b4ff4, 0x0035f6cf5da54343, 0x002373d5c4719706
        .quad   0x01ad416324de28f8, 0x027c939d7b5bde1f, 0x01b11c2cee8087e9
        .quad   0x029705224d415262, 0x0282e8801e9a75db, 0x015cdf95b6ed0c20
        .quad   0x02b162e58646541f, 0x00b0f6fdf902e3ac, 0x024791b4f2000f35
        .quad   0x00a03898aa4fcd5f, 0x01aff5a258d6a816, 0x0106613f30a063b1
        .quad   0x0288cd75678bd36f, 0x01dde81aa3e8533f, 0x00947381683f97ca

// 103 * G

        .quad   0x003b6a70afc044e6, 0x01f1a89e7c3516c7, 0x00d36c49ec204d3d
        .quad   0x03aac5914afbca7a, 0x01f581db3a3aea8c, 0x031481a94632c251
        .quad   0x00e88f66677d4456, 0x00c6bdfd5812f551, 0x0035d1d662a604dc
        .quad   0x03ff5b7b005f6506, 0x02fafef22a978993, 0x0280021af94c0f48
        .quad   0x00d9d39c97324729, 0x026a8beb23ca238a, 0x01e1f8ac37e6aa33
        .quad   0x015dd06e88e1b1af, 0x0398d60da0361c35, 0x0107721ee953a4ab

// 105 * G

        .quad   0x012b1f1795f085f5, 0x038ea616048d0e35, 0x01f9da90297b1f22
        .quad   0x018e09ec807c317d, 0x00d0a5a3a9dd4106, 0x020387d27aca596d
        .quad   0x01295d5c8dbcd7c9, 0x00533c9cf6366fc8, 0x00ddd8141e1a4427
        .quad   0x00e7924766e02a96, 0x03d70fb7b8c4031a, 0x020f9285b5ea3a89
        .quad   0x03396dc523c7d537, 0x0008d996b01bdbf3, 0x018550494f476644
        .quad   0x0042b9b9ffb7b271, 0x01af65042d931382, 0x007f6e5f892e0a84

// 107 * G

        .quad   0x00acba716c05978e, 0x01a03657046a85ee, 0x03dcd1b258e3b391
        .quad   0x00055c30b000c996, 0x025bf0eebdee2885, 0x0276593883d91760
        .quad   0x019a62fa58638d27, 0x01c0dc0546f61235, 0x01ac2b8e14de77c8
        .quad   0x0274d4d8af9123ec, 0x00a6d30fb878c206, 0x01db640e27641076
        .quad   0x0211c0f5c85d4dfc, 0x00e3c04a531fb805, 0x00313b75d9d17a89
        .quad   0x0264b5c16e07cfd4, 0x007c79343392c6aa, 0x01e0dd5464575709

// 109 * G

        .quad   0x02fa6bc1643992ed, 0x01f5fadf5dedfad5, 0x01e04d62678897ec
        .quad   0x037857297a127f12, 0x008932a513b3f35f, 0x002c715e9fe9faa3
        .quad   0x007fd38476404027, 0x01007301b95fb16b, 0x00058fe762e72228
        .quad   0x0089573711ffc02c, 0x00e4c60a43c96952, 0x02a391fccb08b296
        .quad   0x0145aefa092afa86, 0x03e6c7c355bcf654, 0x03ddaf23d4b3b590
        .quad   0x02a112682f6c1fce, 0x02462c97a809a771, 0x00fda9ffe63f4d2b

// 111 * G

        .quad   0x02ceae89e6e8c856, 0x016d17aad71f7baf, 0x0013a8c89971ff99
        .quad   0x01531e424573c116, 0x0316541c759f6868, 0x0121548fa6ddb56f
        .quad   0x02d3bb4f9e511651, 0x0207fd77bae5799f, 0x001956dca13aed81
        .quad   0x017a8a2ad39f0261, 0x008670345ffbde5a, 0x0083de112d356371
        .quad   0x00a5197a442d3fb7, 0x00715bf321864a94, 0x02a1d06f3bd43b6c
        .quad   0x00aa334d1b4d02fb, 0x004104ebb0518f1f, 0x00983b307563e759

// 113 * G

        .quad   0x02fb9a5c39607cf4, 0x00ee03298d32091e, 0x022590a01cca9c5c
        .quad   0x023e4502f345249a, 0x002ee7221ead2f3b, 0x00553e58db291646
        .quad   0x0333db178c0ee8b3, 0x02fd197317848292, 0x00b77f01270f63d5
        .quad   0x0263f11bc1f3943f, 0x0341ca0c37c83e03, 0x036d31a48f47dcd6
        .quad   0x01c4e70f14715e6d, 0x039e097b2cf43837, 0x025676d40f1bd008
        .quad   0x020ae7d859046454, 0x004c8ff92b9a79a7, 0x0083af28857523d7

// 115 * G

        .quad   0x03a20ec56e906248, 0x00c98178c3b6f084, 0x02e3d88255aff951
        .quad   0x00b147a7376ebeeb, 0x00b483b7d9be283f, 0x03fa74ea6954b96c
        .quad   0x02c57a556e1c85e0, 0x0346620804073288, 0x00d97a6d19edab64
        .quad   0x0178c5a5e31907ba, 0x03442f7bddb6fbce, 0x0115fbc1d5aac5c0
        .quad   0x01fcad29db083dd6, 0x000ebf3cb8f45d5c, 0x0181b7e1e11bbc13
        .quad   0x0080287d5f759f3e, 0x007cfcf3681f414b, 0x00eb4c8a3dd346db

// 117 * G

        .quad   0x0012cede080a2d3b, 0x00bb5eb6e4c09f50, 0x00ad2c334c32a4b1
        .quad   0x000b8338bd8cc40c, 0x00740a60c97bb93c, 0x00398cc951377b92
        .quad   0x03ee067b8a6d5507, 0x02f264b383fff367, 0x002c6dbe6459bc73
        .quad   0x03014c3bb6d52c5e, 0x0194643f927679ca, 0x010e416ab4399b31
        .quad   0x001708f2ac4a07ff, 0x034f8c3fef94beda, 0x01296e5b1206b591
        .quad   0x02c5158be3e75b53, 0x032061e340a64e37, 0x00cd1f71310a5df6

// 119 * G

        .quad   0x00e68e59c7934e3d, 0x0253c8cc32bb7e3b, 0x004e0c9d300b64ff
        .quad   0x03a1d517d04b66d2, 0x01642b7d10473b63, 0x00b05234ff74063d
        .quad   0x02b306d839c53740, 0x01288daf17a9ada4, 0x0179d956e40c9c16
        .quad   0x02de65d6aba05898, 0x0127150789d8d1cf, 0x01b5cccc8ca2d022
        .quad   0x02802eec818fa86e, 0x01010e44c3f2a33d, 0x03efd1fa0f6c68b0
        .quad   0x021d45f55acd0e40, 0x01cc5a279fbf87a9, 0x0079c259e9e900af

// 121 * G

        .quad   0x017465f203bf2751, 0x0393d3b6c0d23ba6, 0x00bfbdbd211797ac
        .quad   0x0030af3f7375d4d8, 0x006930c9a928adf6, 0x01f3dde480b29612
        .quad   0x03943ad5c8e5d108, 0x0007e9b8b5e15231, 0x00a367d0c6dfba20
        .quad   0x03164ce97fdf8192, 0x02a63ee6b6c6e51a, 0x00aa4ccc0cd8d7e0
        .quad   0x0368822d2b0e8ccf, 0x014a08a9e4a91663, 0x018627e0bbb3ce31
        .quad   0x03b4bc69189b3506, 0x01a1b82ea7034b5e, 0x00c1b7b412cf7592

// 123 * G

        .quad   0x02d834c80f6f21c3, 0x03ddd0e9cd6a1b8b, 0x03f6e1f705ce4994
        .quad   0x027572d9e443d198, 0x017f6aa840a84df3, 0x03b312ae8db1e2ba
        .quad   0x015e64d8b69881b8, 0x030eac979453b721, 0x00047b794db70fd9
        .quad   0x007c3b96618fad1f, 0x00efe8c7f60e0ef2, 0x00410908fa1d7af2
        .quad   0x03b98638757a3ada, 0x00fca859e947b7b0, 0x00a0fd79afd55cfb
        .quad   0x039031bc9ab4c37c, 0x0272c6c752e27f35, 0x01750614ce07ba8c

// 125 * G

        .quad   0x035496302e54196f, 0x00ed83aae811874f, 0x0262a97262e35d72
        .quad   0x01cd45ce194bf3ea, 0x0374a35b9e4aced1, 0x018ef7cd98d70734
        .quad   0x016368e9cfe339f7, 0x0356b5c987662e57, 0x011914c7e087fa5c
        .quad   0x00988dbf72658df1, 0x002e0045cb9d38f3, 0x037cd965445f935a
        .quad   0x02ba3bde7dee4b1e, 0x00adcb638548fcbf, 0x021cd44552717a24
        .quad   0x03f38249caa476ce, 0x01f4b4c109535b74, 0x016c0cccb1b14bf8

// 127 * G

        .quad   0x02553f2102f4bd89, 0x009bb4260a184015, 0x00a21bda4bc37683
        .quad   0x02f23f99c5d8d8d5, 0x01704265cb26a6e4, 0x022a93fb967d30a4
        .quad   0x036aadc3781ab9fd, 0x02ad70e99e56fb3b, 0x0144988fc5358ea8
        .quad   0x0049c99e1c6e419f, 0x004559223b56ed65, 0x030d534ec7e253fa
        .quad   0x0206bd140a37fdad, 0x035f9bd256df9730, 0x02ef61a2fe9c3bf4
        .quad   0x033ec86019153052, 0x0120a66ad79f1a41, 0x00400f9cba61124a

// 129 * G

        .quad   0x002cb6e8a2aa9945, 0x039a18fb554df870, 0x01a8218e3a5a4ab5
        .quad   0x0196b1c5a724e73c, 0x02fc04a97210ad51, 0x0195b0921c3dbf1a
        .quad   0x029dfceb43a8209e, 0x01b7ff4e6e684939, 0x005a54f984eaced0
        .quad   0x036e44250e546502, 0x00773a07436a145d, 0x01ae0ba8e020617d
        .quad   0x02716f3b9bb50aa3, 0x0393de5cbc726c78, 0x01d4115be942245e
        .quad   0x0384ebef12410fc2, 0x008b240e748a60e8, 0x01cd9a1b075998ad

// 131 * G

        .quad   0x00cc8b9865c8328e, 0x03e0d0994e2fa2e7, 0x03a94c2298a52f31
        .quad   0x02e1a36c80a5822f, 0x031c5fbd0818fe27, 0x012ac8dcf8955d42
        .quad   0x02ae5d4cb3c642c8, 0x0377e8f4a8d61bf2, 0x01803b85ada09990
        .quad   0x0363f3f4bb1ba5bf, 0x0112e38e626d1387, 0x011a76e951902a21
        .quad   0x02ddb079d67b3790, 0x013f0cfdeb43c542, 0x03a57964f2c02e32
        .quad   0x0127c41b026657d3, 0x0109faf5860270ee, 0x01a3c51e4dbcc4b0

// 133 * G

        .quad   0x0313c1526b0934ff, 0x012fd8f06e89941b, 0x01076a506a188889
        .quad   0x03b5eed6139f75e4, 0x00a24cb5455ce9fb, 0x03355303607fe767
        .quad   0x02de8565089c7ad7, 0x01fc99fff6566de1, 0x01eaf19e6284940a
        .quad   0x02364abc6d9f09ad, 0x0346e37e115d7c03, 0x0206081d666217b0
        .quad   0x000c9aae5fce32be, 0x031535939e77af93, 0x003106474ef31b05
        .quad   0x008c4ea08c06bfec, 0x022cbfb9f0c244d1, 0x00e8ae3be5d68d3f

// 135 * G

        .quad   0x02fe2e9a46abd46d, 0x0037ca84bb0da7a7, 0x02104a9ae676abdb
        .quad   0x036fa7fa07f07159, 0x01cdad9d2016df5e, 0x02c57deb3c285981
        .quad   0x0296a8988402de8e, 0x01524cafdfd4002c, 0x0184eddfafde88a3
        .quad   0x0184e3a63e239368, 0x03e541e5ec60fd84, 0x011ea3b639eacca6
        .quad   0x0055e235d27cfebb, 0x03808aa973b27f5b, 0x00e4d9f076be6f7a
        .quad   0x007da6437cce4e64, 0x0282237f8ae7999a, 0x01785335e680902f

// 137 * G

        .quad   0x0185c40480375fdf, 0x003184e6ee0ef098, 0x001ce698d643ade4
        .quad   0x026135217c948d5f, 0x01d67d72d2d0a407, 0x021ec46d199e330a
        .quad   0x0335be02ae75a7d0, 0x0157a284ca7aeabc, 0x0135fc2740f11381
        .quad   0x0115d7575be94fe1, 0x005ebd9f67faea5c, 0x03e075baf270a51a
        .quad   0x02eb460b3c3ae060, 0x00e5305dea0f23a1, 0x01586962f6e529bd
        .quad   0x01e8d93e2777fa83, 0x032881c6b1f7eb85, 0x00d5133e4e54251a

// 139 * G

        .quad   0x02c3340874520727, 0x02eba965490a861e, 0x03389b8697913dc1
        .quad   0x03827410a0a38bf0, 0x00b1b3a0daf0e0ba, 0x00ddd7ec528f8e3f
        .quad   0x016d658526bf2ed8, 0x000a767b5fbb92dd, 0x014b71411f71b0a6
        .quad   0x00e8bfed37be44c4, 0x001f395f7b95dde2, 0x020272acf323edb5
        .quad   0x0353feedc7486f77, 0x01878462bc2e5446, 0x01da4bf13603cab9
        .quad   0x0201e1b810765620, 0x031a3388c90050fa, 0x01ceb9795985c16b

// 141 * G

        .quad   0x0072aeef36641219, 0x00750334a6b41244, 0x030227cb250525b7
        .quad   0x02ae14be1026d835, 0x00f5c37b916eaf5a, 0x02ee38903317e767
        .quad   0x03e2df59fb50e246, 0x011a882db28ccb81, 0x0078525e4583315d
        .quad   0x03727cb3627a26e3, 0x02ae82be13de716e, 0x03f73b0c9f74e699
        .quad   0x010034180575bf41, 0x03200a66ec95a469, 0x03ba9e8acd0d331b
        .quad   0x03f9876eaa1a20aa, 0x0128510bc19cfa98, 0x00260c5340dd9a52

// 143 * G

        .quad   0x02e5d47af4907d3f, 0x005b2141f879e14c, 0x0193b38a5686b0ca
        .quad   0x03e05f19ce34c2c5, 0x0080bd7d13ff5c16, 0x01f01a8fc427bc88
        .quad   0x03900d79faa308ce, 0x029eed63caa94d9e, 0x00565216409278ec
        .quad   0x0347ad035ae7e944, 0x00922629ad871655, 0x02349b1d75263c6f
        .quad   0x0135cd758baefafb, 0x00acf863d7ff824e, 0x01bec10636db09b4
        .quad   0x0269d912b313d05b, 0x018e2b6ec68ec24c, 0x00b4a5b22fa39f07

// 145 * G

        .quad   0x02e5cde72be7051d, 0x0035a754f63f1dd6, 0x0127770da03bde0c
        .quad   0x02d57d42758bd76b, 0x00356cecacc45ffd, 0x008fdb81e28207f7
        .quad   0x03d8ece9f223e83e, 0x005cc8e2278fe618, 0x0021fd9adabfe1c9
        .quad   0x02331029df315e8b, 0x0032e56d1544ab12, 0x03988dcd94aed66d
        .quad   0x037c25b62ecc616d, 0x02cc239dc4fecbc2, 0x02cf98f6398cb878
        .quad   0x009ee00c16bbcd14, 0x004f5cd4cf2e321e, 0x013a976995287118

// 147 * G

        .quad   0x025154bcfc333022, 0x02acb002e0d6e6a1, 0x03760ba9f8d6cb89
        .quad   0x00c7550588e49c59, 0x02e6abbe11e9148c, 0x0136c2445242675b
        .quad   0x009011cc9cee1272, 0x028d6622831f6ad8, 0x0165ac61d62b85e6
        .quad   0x00fc02600a76b8eb, 0x03be6c4f1c389d35, 0x00c1e0cb0a0efd3a
        .quad   0x0128c8623397d6ad, 0x01bd05c0a007ffdb, 0x015f4828eb71cf33
        .quad   0x01b6ad436d395bd6, 0x032fb63e4c60c94c, 0x00528361ab3c4ccb

// 149 * G

        .quad   0x00d638d68a8c47bc, 0x026d25b26bd406b9, 0x02b4f5c1b18f973f
        .quad   0x01f4c02693b89721, 0x001a8036bb0732e2, 0x005db3897cc05da0
        .quad   0x02008cc5f9465941, 0x0134ed9ea7075425, 0x0093a62d4eacb492
        .quad   0x0287a657ceb6919c, 0x007bfc7576173cd7, 0x033797fef25e9909
        .quad   0x01268c233e79c8f2, 0x02011060a6959b1e, 0x035e0555f6db9ca1
        .quad   0x001362e6a5bcaaab, 0x005e0f6da5191a87, 0x00c9826dcf7b44f8

// 151 * G

        .quad   0x01cfd3ac4c56a2f6, 0x03b7c7d3fee3ad14, 0x0039617b7f188a5d
        .quad   0x02a9dc4fd4e8c5fd, 0x02963168f34658f6, 0x031bbd24d47e1163
        .quad   0x0330a7f5f5298e7e, 0x03743fa0b4a6fd3e, 0x00b25786704582a2
        .quad   0x014ef84fc3b9c759, 0x03966759b832daa8, 0x038e62cf280463bc
        .quad   0x03624f8729c160ea, 0x0221aebbd8602d7f, 0x0051f82987e17538
        .quad   0x028f203264094d37, 0x006155edf8e0c30d, 0x001ebc3f3f97a573

// 153 * G

        .quad   0x036eb810e1c01155, 0x005bb9280d2d2c1c, 0x01d136b9bb75be14
        .quad   0x03c4842fef0ff435, 0x01a2d679fbf23a64, 0x007952398d1729cf
        .quad   0x038e03a89658fcd8, 0x019db3eb8e6e56bf, 0x00d9bf4331f7c402
        .quad   0x020fec045373c207, 0x03183b63626896e0, 0x0044fe71bcf43a7b
        .quad   0x025951e72140cb65, 0x0114985c0253a30d, 0x01a504b481a6ee04
        .quad   0x03533365e5aed03a, 0x011a266ec1a0aef9, 0x003d94f538b5862e

// 155 * G

        .quad   0x02f2ea895c63045e, 0x02713a360cdc3434, 0x01aa966e42372c1d
        .quad   0x02bbc18971f477bc, 0x0284371457f6ec94, 0x014e5036f96361e6
        .quad   0x02d3f7e86a077e4f, 0x026b45cf0a494ff4, 0x0135cb1ee6653f5c
        .quad   0x038f3a21555944af, 0x02fc1ce3077b3040, 0x02c6ce5048fbac8b
        .quad   0x0133eb4f42912246, 0x0077481a78cb44cc, 0x01fc4e68da41a40a
        .quad   0x019f55b9b4075de9, 0x03f84f67e8e7648c, 0x01ae0011227916dd

// 157 * G

        .quad   0x034251ce048c0552, 0x018c5d1c6d1efd84, 0x03592e123fcee6d8
        .quad   0x009bd4f06ad57985, 0x014e38a0734cf1d7, 0x0141ad3cebedc8c5
        .quad   0x007cf53bec410130, 0x0396f0243d9f8ab8, 0x014e8f44bc7dd05e
        .quad   0x02c0378c6692e38a, 0x037fce89531d874d, 0x004fc6360b027769
        .quad   0x02e3c0e52cc4ae91, 0x0226a5799c5173db, 0x015657ab0d73081c
        .quad   0x03347aa7f1a2b3ec, 0x03ff28691fd97567, 0x008415d061f7c603

// 159 * G

        .quad   0x0277a9c3f5d7a383, 0x00d914a19b8d631b, 0x02d261d9f380c031
        .quad   0x007e9120fb40529d, 0x00e5fc000bd9020c, 0x0239d84f437f4f5d
        .quad   0x010c5bbeac7f9fbc, 0x03cf6043783a7e31, 0x010f1b471324c954
        .quad   0x03bf8eedde27f2c6, 0x03bfadfc8782cf59, 0x02aa128af8400f51
        .quad   0x035cab1b67d937d9, 0x03119013fdaeaa5d, 0x001cc0f96ae69941
        .quad   0x0107606212f14bec, 0x0392d45c32cfff15, 0x012aa6e55da56276

// 161 * G

        .quad   0x0063e5e4c6fadafd, 0x0176548ed197de1a, 0x00939465c740eb71
        .quad   0x00d51e2051ab0d08, 0x0043264f24c6e913, 0x003bcb0f38fa09b2
        .quad   0x0081cdfba47c19c6, 0x01d6bbe69a93f6db, 0x0121e13dde1b3f45
        .quad   0x03dab6c8e62bea3c, 0x01881e583b5f9ac8, 0x01f0ce5ad48c5efe
        .quad   0x038ee07559436f5e, 0x00db01809fd85e57, 0x0067b56398db8ec9
        .quad   0x00590465a709697d, 0x037677a5267a230b, 0x01713c02c52634ef

// 163 * G

        .quad   0x03326b3216290519, 0x01242c424dc3118e, 0x022420d881e61d17
        .quad   0x0021af2d1fc206a0, 0x00ca57c46f9d12ca, 0x01a2750981c6094d
        .quad   0x0215efccb7cb76b7, 0x017ea0c6207dcf42, 0x00886ef7d183a017
        .quad   0x005eb0eb9fd6ea5e, 0x02b2a5b46af0e830, 0x03885e192307d29e
        .quad   0x02eada147993a896, 0x034216ac62e4affe, 0x031e295148421328
        .quad   0x033efd0221522d79, 0x021e53d68305b26e, 0x0055cf4faf1d8185

// 165 * G

        .quad   0x004521bd128b30f7, 0x00ea15f938518e3e, 0x036224b8f9721c7a
        .quad   0x032e274a8b231eb9, 0x00c637bb3f382324, 0x02565aa21fb0d451
        .quad   0x002c1f65c6626262, 0x02b9113e7f4d78b3, 0x0010e6268788dc17
        .quad   0x01698b99a719ca98, 0x00fef8e03586e785, 0x00cc6bf054424fc8
        .quad   0x0175edb7617f9a45, 0x037b8e92967c9dd9, 0x0328b1ca5d449608
        .quad   0x03f8db8156af5005, 0x02c6c93dbda29578, 0x0187d451e0c1c1b3

// 167 * G

        .quad   0x00b5fd41f4358978, 0x03d661c2e995f36e, 0x029fc044a5bf9d40
        .quad   0x02d4ee7260608c25, 0x0240e2cb93ee8e4b, 0x00ad7c53fd32478e
        .quad   0x02d7c73de0bddbf0, 0x017e45d28d9d7e7a, 0x0199e016ae55ae3c
        .quad   0x00be016ec9a5add6, 0x019169a060a951ad, 0x028039fc550242b9
        .quad   0x00a02e51e0adabfe, 0x0269d00aa8973864, 0x02a7c5207cbfb57c
        .quad   0x028a780d2b95576c, 0x029d967c187bd71e, 0x01e72afee0e8036f

// 169 * G

        .quad   0x01b4812bd699f1f5, 0x029edf63df30a49d, 0x03b6cf707db6578c
        .quad   0x02afd21417714716, 0x01ab3d9f24f8ba0d, 0x0160e1d8bb762705
        .quad   0x03c359a2fa225fae, 0x010bce2085ec21f2, 0x01111db1f9d303e1
        .quad   0x007a298a64d07b8f, 0x00b01dc0a48972b3, 0x01f2db7b16b4015f
        .quad   0x02b10ce97918f382, 0x0038b936a93ba9d7, 0x032105921b5f8d92
        .quad   0x02153f0d14a7bdbb, 0x02a59f65264299f8, 0x00836c74669fd9cb

// 171 * G

        .quad   0x0040bd4ae56a44f4, 0x01001d17ae9412f0, 0x0371c71ddf42d50f
        .quad   0x0023fa8f6311f239, 0x03a77d15d7727823, 0x02077bd94988345e
        .quad   0x02664674ff2ad0c2, 0x03a4920d38598160, 0x0147e36ab6420324
        .quad   0x01ffce1bb2572388, 0x03fbb8b3f9d2ab2c, 0x0030ea7d35864127
        .quad   0x003c19072ac24cd5, 0x006b105e802e1e4e, 0x0287e0cc5e3e64ed
        .quad   0x01d2e8d810990fc5, 0x021297f5f25915da, 0x018b712dc01c96ac

// 173 * G

        .quad   0x016fb367bac6aab5, 0x031789914ee28f11, 0x02d58cea219e636a
        .quad   0x006e3362608a0082, 0x0125b0db487d3ae9, 0x01653c8c12bd67ca
        .quad   0x025bd3a1b165cd5b, 0x0099e8038aba0e8d, 0x01cc1898672f6392
        .quad   0x01b3a0932cc10793, 0x01601cacdeae0a2a, 0x03a04c79d81147ac
        .quad   0x0004116d3e4a108a, 0x0344bd05062caa47, 0x00758b71e0b23735
        .quad   0x0083c9ae5884b5fe, 0x0386fb7410a9bc55, 0x01a8f2995350f548

// 175 * G

        .quad   0x03595a9127df745c, 0x00e17c30b4caf299, 0x0018946aa9a0a51c
        .quad   0x0143084514e080e4, 0x03086bf2a8e59cff, 0x0103f07cf591336d
        .quad   0x014a9d225e6ab8a5, 0x008f670f81ddecbd, 0x01e1841e0592540e
        .quad   0x03499f369fd05142, 0x006e035d576a3c06, 0x02b8b92b61777f71
        .quad   0x0001f426c04c8173, 0x0020814ca3afc226, 0x026a96641da46cc9
        .quad   0x03584c6266af1137, 0x01220ef733ed758c, 0x0180f34813af7d74

// 177 * G

        .quad   0x0031de4ec9992271, 0x00755fa14a15bc90, 0x02b9f048cd75cdf8
        .quad   0x022ef3096439cff3, 0x02a0aaefb5e5bdad, 0x02cad947e5895595
        .quad   0x028954c93e91150d, 0x00f3004b75cb5618, 0x0132a3d8b298c646
        .quad   0x014917f1d838411a, 0x033f7b04b2500f50, 0x03495393b8ed1d15
        .quad   0x03bacabdcd7e1492, 0x033492a7cd08374c, 0x02311a732386ff8b
        .quad   0x02c40e4dddabdb74, 0x004dedd830ffdb60, 0x011cffe08d3ce9cf

// 179 * G

        .quad   0x02ef6b9f38665280, 0x03eac86e8985907b, 0x03bdeff8499f07a2
        .quad   0x00565eb2920dfc59, 0x008c31a65b5196e4, 0x02b5079cfac91dd9
        .quad   0x021f52706ba09fd8, 0x016c337bcd005a62, 0x01c85c1ae72b9abe
        .quad   0x00d9d781cc892bf4, 0x00f8fd8a20115248, 0x014af35132bb2939
        .quad   0x02c0dcbd24a603a7, 0x00ad5310302a74f1, 0x012ccb792f1ff1b0
        .quad   0x01ec111bf8e1b778, 0x017bda1700c0abf1, 0x00385884cf58bb6d

// 181 * G

        .quad   0x02042c913172d50b, 0x00fe9d3bfd95fb70, 0x02cee784867efe8f
        .quad   0x00f0fa5c0ffde41a, 0x02b9490fa72e895c, 0x00fdd0b95125c67d
        .quad   0x0363affd8f490b31, 0x02ec676de9962d77, 0x01780e1cf5c6e71d
        .quad   0x00d19b3b2a0db21a, 0x024c351646a55469, 0x0170ed3b097d9ada
        .quad   0x0086118bf3e210bb, 0x01c303efd82c7749, 0x021b8493f27fb640
        .quad   0x02af7b87019d2482, 0x01e9e7beb62ebd8d, 0x00402bb893a5c057

// 183 * G

        .quad   0x03de85c58885959a, 0x017c78ff9fe7964b, 0x0042712f2ae35c6d
        .quad   0x013df0822210dd3e, 0x0173d0df94aa521b, 0x007c0a21cbf36161
        .quad   0x00c8b1a611153a17, 0x002fd9e9bfcc7354, 0x010bef8586b5bb80
        .quad   0x01d642c0c6a3d763, 0x033beb6b33918f46, 0x02924b27444422bf
        .quad   0x001097094fae673d, 0x03eb0c50b65dc2e7, 0x00abf019ae6ba405
        .quad   0x033757b9eb1d6b16, 0x02b6013ddf32fd73, 0x00e17241561d933e

// 185 * G

        .quad   0x03c706bdbb46efa3, 0x03a19fba6fd1f8f0, 0x03557c6eef8e570b
        .quad   0x027c05d15ab1213a, 0x02086597cd07ed32, 0x003eac9591bf44ef
        .quad   0x020fdade8efd26ba, 0x008b974c993ec420, 0x0001443b94a33342
        .quad   0x006a8ed5193bfda4, 0x00e709d039bb2e97, 0x002fbad70ec2e240
        .quad   0x02aa4f53821cd831, 0x0284fefe47d2fac9, 0x011034673952370c
        .quad   0x004e17b4506aa510, 0x0136c0cb5e1a5c5b, 0x00e3d16126f42bfb

// 187 * G

        .quad   0x00551c8ecd166a5d, 0x013cba9217d37feb, 0x0324338f6c141454
        .quad   0x02696cd6d9406263, 0x03ced60d98d882da, 0x00dea49e9538d23d
        .quad   0x0223348f4bc1fc42, 0x0234fa9ce43bd596, 0x00ce5c3e3bd3005a
        .quad   0x025ef2919d9f4018, 0x004bb662590d6fb1, 0x0141e27e4e8bda8d
        .quad   0x02049128322b31c0, 0x02aaec703f08f8b6, 0x00f2fb0b3c6a4c2e
        .quad   0x0085a0313d8d3f24, 0x03e882037feea049, 0x012e1edee1c37c89

// 189 * G

        .quad   0x01bd12f0e044913f, 0x0172324f9f198cae, 0x030b7417afddb204
        .quad   0x002474ef66dd507b, 0x0224ac6d2b8b1765, 0x00620718c8d2eaa5
        .quad   0x023a73d35d4e2f94, 0x01bb0e631915520e, 0x01e4afb7b0eaf7fb
        .quad   0x01fa73b1bf83b87e, 0x016ce2aec71927cf, 0x01c00cf8b5a6abd1
        .quad   0x01e6a2042e004109, 0x0099790abd8b761a, 0x02c152c2c1aa18ae
        .quad   0x0009a4d5d30f88cc, 0x024c7bb826c041d6, 0x017e0c48dfe00990

// 191 * G

        .quad   0x031a39fc64dd900f, 0x003728162ac8a6a4, 0x0387407f2a229739
        .quad   0x00dbf4468978aedf, 0x005e62637a2e0b79, 0x031dcabcde50be2e
        .quad   0x01255c4ce1dc91a7, 0x001ea8a754cff38d, 0x017675f871123652
        .quad   0x0281e93c8ad4f07e, 0x01a37f1672d15f9e, 0x0242c1ec2223b5be
        .quad   0x01704d69c63f17a3, 0x003d4f98697ce739, 0x02605146a3089714
        .quad   0x039dfccca18ebd61, 0x02ce9ab777ff8aba, 0x008a8d1c382f2a7d

// 193 * G

        .quad   0x0386e744c373057c, 0x01b14e0106cb7c0d, 0x00c2d6e99159a924
        .quad   0x00cf51ce2f090d5e, 0x019c20979919bfe9, 0x00fc7c8a1fa9a4c6
        .quad   0x02dbab88a5e25ec5, 0x00fa868568b6b916, 0x0002c1bb0a22bf0a
        .quad   0x0281c9d8c90d6233, 0x0169d267b89219b7, 0x03e8786f9e6b9260
        .quad   0x019db75a61a5a623, 0x0221ca90d285be4f, 0x029df0edd96af1c2
        .quad   0x00550474372fd087, 0x024cc47173478efd, 0x003e9f70407161ef

// 195 * G

        .quad   0x03cab8cba25322fc, 0x03cd3628f6202433, 0x031d01d781c50d02
        .quad   0x034b400ea8e9bfba, 0x02e94090006283bb, 0x0251633ae5e26e9a
        .quad   0x0084148f900f9fc0, 0x00140af0695efbfc, 0x013ae4a69f99fa4a
        .quad   0x0307ac95c318b193, 0x016545cb6b75c337, 0x03dbae51d6852adc
        .quad   0x03a6980c5e6b372d, 0x01ac63e1f1f43f16, 0x0306b5af569f1a58
        .quad   0x00b6e3ef05c33ea8, 0x0398f17b02cf3b12, 0x00601d99df0f1787

// 197 * G

        .quad   0x01e9ae51771a6a77, 0x004278097c063892, 0x01db60f688e01ee5
        .quad   0x01fe5e26f30cfb5e, 0x039a64cd7093237a, 0x02633bc7f7eb4c20
        .quad   0x015fb280a03fefba, 0x028b102aa8e48bc8, 0x01f81dda64d69c55
        .quad   0x0117d988e219fa0d, 0x01c787612a7c98ca, 0x01fa89c456deac32
        .quad   0x03c3df8f5dd23c31, 0x032d5a00151b0711, 0x03b98239bd300db9
        .quad   0x02b45f05b59870af, 0x0191c92dddbafcc4, 0x0028611699eae427

// 199 * G

        .quad   0x0107cce4a187cf0f, 0x00720bc4eff75fbe, 0x01d6857d7f610a00
        .quad   0x00f59c86615699ce, 0x01aabca788a2a7d9, 0x03c6b376f1dd5fd6
        .quad   0x01af1b65b76fbfb4, 0x029cef7c32b42175, 0x01c8547adc40246c
        .quad   0x00bffbc77186eb7f, 0x00f6f0e1a1c3dcf8, 0x02ce096c0310154d
        .quad   0x0283e232f1615645, 0x02e8f1c70222420c, 0x025d1400288d0dde
        .quad   0x00b0ac8277afc49e, 0x03041bea6f3c913a, 0x005accb6a9272748

// 201 * G

        .quad   0x0126c2b7959646be, 0x03d9354c7441f89d, 0x02da1e0f486555c8
        .quad   0x033d7f26aa348e0f, 0x025d510e1f0d23f9, 0x032a526f2f2a449d
        .quad   0x01ca9a28655963cf, 0x029931a0b832f2e1, 0x01ca3d4fbdac09ab
        .quad   0x010578854569aa3c, 0x03a7bbb264071f72, 0x030d37d802c60684
        .quad   0x03fb4609c8ec5b2f, 0x02e9f7062836ea15, 0x03450ba92d17bf4b
        .quad   0x039ed897837c75d6, 0x03f1a8524ae6f40d, 0x00df74f5dea455b4

// 203 * G

        .quad   0x00bc573a2d60caab, 0x031de4cef15d5a9c, 0x018f874d77420d14
        .quad   0x0190ec3d21941a6b, 0x00465bc85a518881, 0x01eb9f623a5edc91
        .quad   0x007715759ddfd7e8, 0x01f7640b198ac643, 0x011cff565a2a0519
        .quad   0x02592e75c17026d3, 0x0023602a8f1c7a63, 0x004c96632789e273
        .quad   0x0121ff637730f32b, 0x0360f4432033645a, 0x01b1c50bc1717a35
        .quad   0x014a53a9619e1863, 0x0306f67fe1debef0, 0x0067477c61dccaf5

// 205 * G

        .quad   0x01947da67e8b2c89, 0x020f82bccdc47795, 0x00526bfcdd090561
        .quad   0x032df6c7408ca70e, 0x00090f24b0f84dd8, 0x035a7c9f2be6803e
        .quad   0x035bc11457bbc263, 0x01d82d6c1a7f9635, 0x00e0b90540048659
        .quad   0x00651b8d8f7ea37e, 0x013ebc25d74a7800, 0x015c3908b9d6a18e
        .quad   0x00c18bc890a89ca2, 0x02a40d3f72c4767d, 0x009ba03ca94aa77a
        .quad   0x03ab46f1653ba4a2, 0x02d49f32f4a623fb, 0x015b0920121f6888

// 207 * G

        .quad   0x03deac08829e8865, 0x03eec3697a2e779e, 0x03daa7878315139c
        .quad   0x0112821cccf47c32, 0x01a9ab70552a6fe0, 0x03187cd7c3ca7b7d
        .quad   0x025e70d79315246f, 0x009709950dcf6f4f, 0x0078f96b518266ef
        .quad   0x0059a802511cab26, 0x038d8ede000fc9b1, 0x00d745ec1ff82bdd
        .quad   0x03160dd2f8f2681f, 0x01e917daf53bb87d, 0x01c846ec78048962
        .quad   0x032deb14844eac71, 0x03c8a5eb720e7bc4, 0x013bc2cd30db84d4

// 209 * G

        .quad   0x018153f3dde70be5, 0x03fc172cb0d97bca, 0x03004e7abcbc61d1
        .quad   0x01d1b2bd933f2ed5, 0x03c5a38f1cd06e0a, 0x019d518f487ce86b
        .quad   0x03688cca23c0fcfb, 0x01fad3307d405891, 0x006072b83fd15689
        .quad   0x02f6f18e7a3f0865, 0x0361c8862efb5793, 0x015e4407ba33dfc3
        .quad   0x0284f82dfac5fc47, 0x016e42acc3a58029, 0x02de4211f3989bf2
        .quad   0x03b5b13950674714, 0x01e913ba772db5e0, 0x007881c09ddd530d

// 211 * G

        .quad   0x0260678534c2b800, 0x03a8aa5b288de669, 0x014c857efaac1479
        .quad   0x039e36ef53199603, 0x007eeaa2ddd03989, 0x013c846484158dbc
        .quad   0x03f6716128192ee7, 0x0155fda0df102fef, 0x018a0825683d5772
        .quad   0x022facfabd23c21d, 0x000ec1c4834a9eb4, 0x029d3bc00c9f290f
        .quad   0x00fb80cd5edeae4d, 0x0061014dd4fd15a7, 0x01c3521e8815d9b4
        .quad   0x00435a710643dd27, 0x00865b802c3fcab5, 0x01e8571146c22111

// 213 * G

        .quad   0x010496f923c312e8, 0x03852c36ec8953f7, 0x0307ac67825a61cf
        .quad   0x00b27204e69a96d8, 0x03df37c6fd8fb06e, 0x038a3d5542c968f4
        .quad   0x03723d3d899bb592, 0x035d23b5285b3dbb, 0x0169ad563c4e5b9a
        .quad   0x03e38a9e54422e3d, 0x00bbed7fc09ce8f5, 0x020ebdcbacb2fe8f
        .quad   0x004c519d88c1659b, 0x032e7dbd99e61255, 0x0013fe083d185fd0
        .quad   0x019b986837674667, 0x036c9d296d15469c, 0x01a2c3723c83c5ba

// 215 * G

        .quad   0x013cb256a0151488, 0x00e90d21b6bf72bd, 0x000ca9a421cf831b
        .quad   0x0292d5b624801f16, 0x003a2e2b8f1570e3, 0x0183bfa6187ebe0e
        .quad   0x0149deb2f08859c1, 0x00f111f9dbd69573, 0x01540a51c696fd62
        .quad   0x0369b62ce49c6143, 0x02c8dda64598f557, 0x02d24e11183634c0
        .quad   0x0329cfba119379d4, 0x012b4d4702c18c8f, 0x0105737ef8477378
        .quad   0x0092234e481f66ce, 0x030cb6f9bc1d057b, 0x013400d19a558906

// 217 * G

        .quad   0x02317776b8f88bdf, 0x02e2a5585c1e1a61, 0x0382d43b0c249d2f
        .quad   0x0179e98da22b7188, 0x028d73f6142bd7cd, 0x03ab0000e6bfb67a
        .quad   0x008f6dce445f36da, 0x03fc7db8f2e6a487, 0x01f26e3bf3646440
        .quad   0x00fc2f4ccb8389b1, 0x01479e0232bd02a2, 0x000c91370754c14d
        .quad   0x03915b07d6d5e3a9, 0x021a00734e4334b2, 0x0013636ab6a9718f
        .quad   0x025cad897dd07b7d, 0x021d568dd008be5f, 0x01914c8c589eaaf1

// 219 * G

        .quad   0x004de5add2f10e9b, 0x02788076c7b346b3, 0x00a8eb9f8ccd120d
        .quad   0x03d8b6702fcdc17e, 0x01fcf53ae8a425cd, 0x026d1d59e7530f6a
        .quad   0x001f88277f98942f, 0x00452fbfc1a3b179, 0x01c8068e89872bb8
        .quad   0x021d3ca0486a067c, 0x00070e29d6733064, 0x01fcb564088a8936
        .quad   0x01411fb648317327, 0x033257f09e320dfd, 0x011145ccef24364b
        .quad   0x03f63c67c1237545, 0x00a4a6cdbd142976, 0x00b94072382285c3

// 221 * G

        .quad   0x0358c3adc97f2f57, 0x0047ffab084147e9, 0x020d3f2f8b8bb493
        .quad   0x00ebe5f51a4cd526, 0x00fa3d00ff87cc4f, 0x02b6ea521a10090d
        .quad   0x01d0cd7d3b0b9ea7, 0x01f9a79fc5d4c0ed, 0x016eeb11f8e9ef4e
        .quad   0x032dbbccd8b673ba, 0x02c00469d4f57fe4, 0x01fb92254a4fb270
        .quad   0x0024473c67bde02c, 0x01a166df799f5358, 0x01053fd3f4f9a039
        .quad   0x01e2291bbec08be6, 0x025ce04cdc3d7516, 0x00ba976be660a239

// 223 * G

        .quad   0x01b1e47943196551, 0x027e93a767a7069a, 0x02a40bd8a1f8a9e1
        .quad   0x00715cff2c18012c, 0x03ce442e67f544fb, 0x00d36d8a459f48eb
        .quad   0x03db8b663f3ad422, 0x010543fb0d1c56c7, 0x003324a485cd7d83
        .quad   0x033f0dddaa47ad9f, 0x004b9fc07ef9ce9c, 0x02528a4bf6eee429
        .quad   0x01ae3f9a82b75b57, 0x02ca44330e0810c7, 0x0070ce0ccf749534
        .quad   0x00418d0911f42621, 0x009205e13a75b5de, 0x00939afd696e494d

// 225 * G

        .quad   0x024ce74c3e44c6f0, 0x0059158885c6ec62, 0x01e9ac4605b110b4
        .quad   0x00867c3e3300ce45, 0x00fa8304c3ba29d0, 0x009a2ad86c7d3d4a
        .quad   0x03e1deb740cf5273, 0x007c4d5c895444cd, 0x000afb54b0aa735b
        .quad   0x000eb8be759ea07f, 0x00c289dab5d7bc52, 0x02809d02c835b88b
        .quad   0x038b4317c8a6ef24, 0x03eecfae90d3e1c8, 0x029a6f55095898a3
        .quad   0x02e7b0a1696b6fbf, 0x019cc13a01fa5d41, 0x00229d01e56cd12b

// 227 * G

        .quad   0x0263159c9c7913a5, 0x02d64a251abe18bf, 0x0227917ede72317f
        .quad   0x03147ca67c26deae, 0x00fad018e41386fa, 0x007f3db371b84ced
        .quad   0x03225d59ab679af8, 0x0126f2a1ca5e4f2a, 0x0024e28bc9235ae8
        .quad   0x019371891ca9c8c9, 0x0285301ad413a563, 0x014066387142c3a5
        .quad   0x0315482070316ff5, 0x00b8030c07aeed91, 0x0290734d897d3305
        .quad   0x0072288bb85f27ae, 0x01be47d39dcd1653, 0x00cb8590097b05ed

// 229 * G

        .quad   0x00583ac200b5d723, 0x03d9e39b078b4f87, 0x02189a484ba65128
        .quad   0x03390312500f16e0, 0x014c5c7645f43e17, 0x010cceeda7836324
        .quad   0x0312c511e572eb4f, 0x01f018157959d241, 0x0057d759668a02ae
        .quad   0x024ec10874efbc7d, 0x03fcb3077da5cca4, 0x038ff3d0af7628ec
        .quad   0x01eafec9456074d5, 0x00763391e06126b3, 0x0044fa19d8cf453c
        .quad   0x01c26d7e2ab5e7ff, 0x03df84cf3bb9a6ce, 0x0128cc67a2b05f5a

// 231 * G

        .quad   0x02619616e27a047a, 0x026dfcb6882a5661, 0x008d860050cc83ca
        .quad   0x021a390493a74caf, 0x00ffa6438e8d71d6, 0x00f9b201b4a7cd33
        .quad   0x0149502b150596f9, 0x023f0dbdf8cc8bae, 0x01e0a5f897857c0e
        .quad   0x011e169817b404a7, 0x023bb1d73ae1aebd, 0x011dbda537929418
        .quad   0x02b3ca4a249aadaf, 0x00eabc7e5906a39e, 0x0358fe84484fa719
        .quad   0x00185fc2400ad395, 0x03fc003f0813abb9, 0x00a149fc0a9831eb

// 233 * G

        .quad   0x010a42dcdbc8411b, 0x0233721dae7717f3, 0x01c8eb71f7a54396
        .quad   0x018315b4cb3bd29d, 0x032120eec65ee5a5, 0x0346d4a2c37d6448
        .quad   0x037e54a4f536af22, 0x03f8aba2a794630a, 0x0013055cc93a3d99
        .quad   0x0337ce1dc844017a, 0x0071ff9e5a9831dd, 0x023dea70afb5bbd2
        .quad   0x0100977c9a9a2cd0, 0x0152158dcc0ed13c, 0x0251448f924eb636
        .quad   0x009574161ce58049, 0x020e8019c5103ebe, 0x00904c28e5bb2108

// 235 * G

        .quad   0x022ed0bbbfbd3b18, 0x02b130b14f2a7da7, 0x005c75087a33a164
        .quad   0x002452d4532531af, 0x006d4375e67df3d2, 0x012aa1487da2018d
        .quad   0x01c49ee75367d996, 0x02a12253beaa8830, 0x00fd918653fe99b2
        .quad   0x031ad21a18c43f79, 0x03bdf9d6ad97758b, 0x01dbb94a2f0dc775
        .quad   0x0049dbed938334c1, 0x029a31b26fa227fe, 0x03cd452eb70670bb
        .quad   0x02f7dbaac08ae412, 0x0053193bb9ac4eab, 0x00fe48f6dbd74481

// 237 * G

        .quad   0x00cb0b44b1c67958, 0x00a8d3fb494849fc, 0x0293795cfe87747e
        .quad   0x00ec14a97df4c67f, 0x0052051228d77190, 0x02d5f94a3e24e15a
        .quad   0x01ac9ffdda8c8430, 0x0377200ad1dc70bb, 0x01afe4e84bf2fb8f
        .quad   0x01f3525b08331664, 0x01bee7fc89bb0edb, 0x00b8d1011a370156
        .quad   0x02017d9439ef852f, 0x03d0115c3dbc9aaa, 0x0075743f692778be
        .quad   0x02b586033190266d, 0x01e66aa574f8be2b, 0x01475e79e20a3937

// 239 * G

        .quad   0x03a0fe6dedaa4076, 0x034673ca6a472941, 0x0320c4ff3971a4a2
        .quad   0x027370c1ccf57ed7, 0x0338f1bbec0ac6e6, 0x00201109901ab29b
        .quad   0x02a12bdb13d5cdba, 0x019e3dcfcadba367, 0x01e704574abca774
        .quad   0x002f7d272e110c05, 0x0248f8a09ff05e5d, 0x039d83ec843e0c64
        .quad   0x035274c547aa0564, 0x0358b60b19284ed0, 0x0255603ef2e7eb8a
        .quad   0x00a1142a53a8ce06, 0x013a876dabd53d70, 0x00eb3fa6cb5a7bf9

// 241 * G

        .quad   0x03bba25139706bd9, 0x01d52a4bab975de8, 0x02320f304a3f4412
        .quad   0x03f4adde3d023bed, 0x025a38f097e46d29, 0x011c2c65010a1897
        .quad   0x01158389fe41caab, 0x00c20b5d110b6c7c, 0x01b4ff1412c56df6
        .quad   0x007a6dfe436ccd29, 0x037ce91a9dbba7d7, 0x01d90151d997e0fe
        .quad   0x0347d875b5224aa7, 0x025005a74f6064de, 0x01c049b54986349a
        .quad   0x008697f228653a9c, 0x03b7348afab6f97b, 0x00b09fcdf540b436

// 243 * G

        .quad   0x01d76462abdc8b2b, 0x013020caac9a89e1, 0x0117a81c461a34b1
        .quad   0x01ea4df84142daec, 0x02c90bd93043a737, 0x02ebcb59254022fc
        .quad   0x00a5eb142b4bcb51, 0x005d185f5550bf03, 0x01cb253227b37965
        .quad   0x0274e2a5f2ed15ec, 0x02c2f12ea2413a8f, 0x024aea8351855e70
        .quad   0x00c57acdba4b8792, 0x03bac49c9b1de4af, 0x02120d326012d334
        .quad   0x03c7a745fb21a008, 0x002380df613d6d8d, 0x012fdf35a935ab30

// 245 * G

        .quad   0x03e3493f21716ac9, 0x014e1c1bd9f43dce, 0x0148520f5ce3b249
        .quad   0x00ca7c5af514b78e, 0x00e5b88dad96f80e, 0x03e5b73681a5838b
        .quad   0x00323899ef613925, 0x0367c54b5b04bba1, 0x01d0c14213dd45bf
        .quad   0x03c38249ae1af52a, 0x01d9165eae64adef, 0x00912e9fd896f7e8
        .quad   0x017fdc0057e50825, 0x02f3bdf911663105, 0x02196dee0d6bb58a
        .quad   0x0113171ebdc7adff, 0x026efd750e7b8256, 0x01e25e9bbd4c73e0

// 247 * G

        .quad   0x0024a706702d581e, 0x013d085aca342a18, 0x008a72474f333df9
        .quad   0x03a264cd6e48c55a, 0x033d470393819275, 0x01c4a8ebd24b0795
        .quad   0x00504a061f5f5d88, 0x021ffca481bf9e51, 0x00fd0a381222b42a
        .quad   0x01e64cabe5300a14, 0x0226dd3a2c4027bb, 0x0259fdd1fec56601
        .quad   0x00585e7e826925aa, 0x02a367471d1f4aca, 0x0341c919036066d8
        .quad   0x001a6239babc96c2, 0x009a5c6b0cd48b40, 0x00a44e42ec680127

// 249 * G

        .quad   0x0344955990ec64f7, 0x027b62df26bc58e3, 0x003084b611771676
        .quad   0x01b751fc815a183a, 0x01953e3086a24027, 0x002b3233974f2276
        .quad   0x02506b4e924dcd0a, 0x018d290097cb6e17, 0x00ed1f2166724565
        .quad   0x0164c30e748d544b, 0x036103dc79682f10, 0x039a00a6cccba0ed
        .quad   0x029f490109ad485d, 0x02723b077f1d3f8a, 0x024bd0167f5f1306
        .quad   0x03d4b345db77aaf9, 0x02fedf9c0e3ae62b, 0x011897149c75d497

// 251 * G

        .quad   0x032cabf58817bccb, 0x0240871f7c1aec6b, 0x0084aaec5bb9e12b
        .quad   0x0219043c3fdc6b6c, 0x0395e4af2167ddf5, 0x001fc822e14a0ddb
        .quad   0x01bf49f8ea713b21, 0x00f854677fe47c69, 0x00c1e7f56db03ed0
        .quad   0x0233948b6de59331, 0x0062ff48c0d5fbfa, 0x01bbc70c5d2845d3
        .quad   0x0295e61ce5131c24, 0x022dec55e5319cdf, 0x010c39a574e1e14d
        .quad   0x024466de9a42cb65, 0x01a6943ef641a251, 0x01a4888b2d77d4e9

// 253 * G

        .quad   0x01113cadfcde2e21, 0x03971cbf74fd5a8e, 0x029ac0c206934486
        .quad   0x016b2f43db054c6c, 0x03e299c1df0dc4e4, 0x0250531971ca8ce4
        .quad   0x02db0f17dba1c1e1, 0x00ad44cdfa17ef9e, 0x016cd47e3de4f299
        .quad   0x03c35b8edb435b12, 0x0166521edac3612d, 0x0206552f6266f557
        .quad   0x03990d62a0fedb8c, 0x014d9acddd9fa3ab, 0x01f29868148d7a45
        .quad   0x001e29573696f3a2, 0x0156e8024a1f01c6, 0x00f25ee77aeda88e

// 255 * G

        .quad   0x00b62d89dae33181, 0x00dc8b24ba463376, 0x03ec5cb798978262
        .quad   0x00669b5ba9c2d899, 0x031e57eda620d74c, 0x00bc67aae11354f0
        .quad   0x00bfe7574d6728b5, 0x00e9414f5ad13492, 0x01221c90b2da70ff
        .quad   0x0119da68f5626594, 0x00e001b33cd2ec00, 0x025b7f1707bad726
        .quad   0x036b4add74829dad, 0x013faf985fc20d8f, 0x03699c42d614ff33
        .quad   0x01cd8f2ae8302431, 0x018adba3b654d1a3, 0x01da9807fc1a5bd9

// 257 * G

        .quad   0x003ef7e4b6cf6023, 0x03a5f9f917b0ac74, 0x015a61596e26ab3e
        .quad   0x002b1753e2677107, 0x0302238114c16dc7, 0x00a0383ee8f5b6ad
        .quad   0x01290eb04e75d36f, 0x0376e43b2ac6b7ee, 0x01a87314ade52b31
        .quad   0x00de72b965cdc912, 0x01ba8d92e8faf740, 0x01ca58b2eadd917e
        .quad   0x0169e11c5681b0a8, 0x002add2a273f817e, 0x0043de7b48f11994
        .quad   0x0183d959f9a32533, 0x012ed4e4eca79931, 0x00f350f8d8454be8

// 259 * G

        .quad   0x03eb9cb80ba8abaa, 0x025510085b0e145f, 0x0368f93336019d36
        .quad   0x023a0fe8349cb837, 0x02376a629c9a9868, 0x0270d8fee05c9d1e
        .quad   0x0391510683ce50a5, 0x03296bcaffea2441, 0x001a38642ae80a05
        .quad   0x001abff500db5e34, 0x01ecc84e8a0af3e5, 0x03db99c0e18c0598
        .quad   0x02683d350c5a3d23, 0x00520804b5b6937e, 0x0360ed6ce65c7d39
        .quad   0x0129fbcac5930ce9, 0x000d0f29025a4f75, 0x00970d926a6b85bc

// 261 * G

        .quad   0x03951b4589c093ae, 0x0307ff2574a2bd94, 0x0016073f62accfdf
        .quad   0x01868b119c1c4fc7, 0x01824f59ae32137a, 0x036ecc8118e751ee
        .quad   0x01d9101bdff869b5, 0x01f5defc78f102c0, 0x011d19d4d11f1eca
        .quad   0x0110c3ec3fc16310, 0x02fba594beb9f43e, 0x030bcfc8aa503236
        .quad   0x026b2d53491bddd9, 0x00720d846dfa398c, 0x006ab50106dba49b
        .quad   0x03e733482ba3c6e9, 0x0026a5bc79694ce1, 0x0014282f7a31cd17

// 263 * G

        .quad   0x035e307808154ed1, 0x03e445b8291df7e7, 0x002d8efa6fb99580
        .quad   0x0321625c7086edc6, 0x01694927a89d1e46, 0x00299ff72190a4fe
        .quad   0x0390c43889d5b0ea, 0x025f228b7924c998, 0x01f074404d8db17d
        .quad   0x000c2ccc1afac277, 0x01701c9018514c3f, 0x000c41128ec9e4f0
        .quad   0x014a72b6710986ab, 0x03dbc9e4d58d758f, 0x0128c6dc873c2f99
        .quad   0x03e93935a69521b7, 0x02bd9e0879114163, 0x015ddcf93faf8217

// 265 * G

        .quad   0x01257bff2a7690ff, 0x031fe20dc1f37e29, 0x0182f3a452746ff8
        .quad   0x031f081aa235b595, 0x00a8d244f61263d3, 0x011a3cf1a9001a19
        .quad   0x00a7c1a509c7e226, 0x02c507f53e588608, 0x004de9b61881197a
        .quad   0x035b8b7bbc2fecec, 0x0293ab31bb784b3b, 0x02d0c2c6c5b59d81
        .quad   0x018cde5f78d49a26, 0x0131ca7d0c92e708, 0x00b8ba6d5cba70ec
        .quad   0x00627975b3c91e74, 0x03b0e3029efa9ae4, 0x01cbddebc7c3c930

// 267 * G

        .quad   0x02c1b37080bd0540, 0x0273a5b65c7276a3, 0x013c1c754b22b68d
        .quad   0x0065e93565175a8f, 0x02eaedf588e4cf66, 0x0011fc9a7726faec
        .quad   0x01b2a93b1e13e399, 0x0369a00295b7f343, 0x01488343e32168ca
        .quad   0x017e898352449a4d, 0x03863c983770c457, 0x007625df806cbf66
        .quad   0x004ef6e7c2391fe2, 0x0171b6d6193ad9be, 0x0117b9a0c02d9648
        .quad   0x0166eb80c167fd5c, 0x01dacb6725113302, 0x005fcb70f1cb8901

// 269 * G

        .quad   0x019aec1441bbc42d, 0x004aae30ec8c5dc6, 0x01c391a27e8d0138
        .quad   0x01758c27c8975b13, 0x031e6ce2fd8f47ac, 0x0029d1d759d94585
        .quad   0x01f5fbabccf5d001, 0x0064602a2f3f598a, 0x00c5844d76d143aa
        .quad   0x02be9b37ca23621a, 0x000b6dcd5a1be6d0, 0x02a0e7253717174d
        .quad   0x0024cbf28fac4822, 0x036889b6a56aa833, 0x03943a9fc1b2cdf8
        .quad   0x036e67de2e1bd199, 0x00c63109c1ec21c1, 0x0050e98e8716d2cf

// 271 * G

        .quad   0x01b4a2f246808310, 0x028c391abccc7736, 0x017a8d5f1ca012c0
        .quad   0x01e67fcda8e11aee, 0x014426e1cf6b6bf9, 0x016379d816df0bfc
        .quad   0x03bdf2ab380c706b, 0x00b643cf4a29c3db, 0x013406d19fd051f2
        .quad   0x02cb82e9af76b4dd, 0x00f144270a6a79b4, 0x01a7249bff9f7f5f
        .quad   0x01097b061d717817, 0x027e9933a1a40960, 0x005ec48f1df9a227
        .quad   0x00ec80d796f60f77, 0x02d69b16c0dd3289, 0x002468695add3a5d

// 273 * G

        .quad   0x0032ff2ac1afff19, 0x00a81384b2e73e78, 0x02c7887e75dfce97
        .quad   0x0361ae3a79e299c4, 0x01958b62a495996f, 0x018fd5bc87050529
        .quad   0x01fd7e74a0bcb7b8, 0x031965ecb7139197, 0x000060a88d8596a2
        .quad   0x01f2edeb8914528a, 0x00f5260a2d87d1f0, 0x0101cbcc05945929
        .quad   0x03472ec17c38b163, 0x009e2a8b1d0c5388, 0x006b7cacb942366b
        .quad   0x03fe63cb7cd0a60d, 0x00184d5e34a6031d, 0x0133d1fc0aadba08

// 275 * G

        .quad   0x0153f026ff4bc680, 0x035bdc887167462c, 0x01b1d2c3dec6bb78
        .quad   0x011c7274b00d1642, 0x02863fc7cf8ea2aa, 0x003cc25d51487c29
        .quad   0x008cfa2a028ea5e3, 0x00e87cd5abebfd1a, 0x01aaa19ed96ce304
        .quad   0x005568fda06688d8, 0x00b51450ef4019e9, 0x0240ab447c628b5c
        .quad   0x0043518cbba674bc, 0x0022a7ca4bf2e240, 0x0361ad4edde6b668
        .quad   0x0053d2377b6de507, 0x0154b38a49876cb4, 0x01caa7cd7a6701e3

// 277 * G

        .quad   0x0326856c7fecd5b6, 0x03d76ad491b89d12, 0x0030a32326a0612d
        .quad   0x00d32b10c8207621, 0x03858b481ee6a1bc, 0x02b7950d58be0062
        .quad   0x0175d9848de29ced, 0x03a261dea60bb5bd, 0x001fa71ad9fb824b
        .quad   0x01fd61f3d905a16c, 0x030b9ac6ee3915a8, 0x000d1a5d6c5d1848
        .quad   0x001bf5a7f89e1f0b, 0x03dd0c1b5f905e2e, 0x0396e14930fd93b5
        .quad   0x03c9311450804eb3, 0x0122dd2a8240c3e7, 0x0098c8e9b230f415

// 279 * G

        .quad   0x02cf18a436fab7cb, 0x01f392c8731b448f, 0x02fc220e11e6991a
        .quad   0x02a904f6e4d1b8f7, 0x03d093eebf57ca42, 0x03b768829c2e358a
        .quad   0x01fdfb0facd3cb44, 0x003c746b98e3c201, 0x00b3837a265c036e
        .quad   0x033766919ef7078b, 0x00dd2b36022073be, 0x01423ca82192d114
        .quad   0x03e1f9df882e442e, 0x02947109468885c8, 0x011a88b3f5523917
        .quad   0x0289a0c3c37a5493, 0x03d9844b149b3468, 0x00f6533d58e286ca

// 281 * G

        .quad   0x034d1e5a83314856, 0x01cb96f7c761fc00, 0x026452f457afbabf
        .quad   0x03e6f8ea61037867, 0x03359056d74a39af, 0x0174b962e8b9475c
        .quad   0x004c38978dc510ad, 0x038fd6ee9843c1fd, 0x014d6d00b65ed71a
        .quad   0x039bdb3762df8d30, 0x00638140d3ba91b8, 0x0250c6269beed1ae
        .quad   0x0265b69bb0abacb5, 0x00ebcd39fefe673c, 0x02931e7c239d0547
        .quad   0x00bd212a7203b301, 0x01325f7c76d8334c, 0x00403b55fd1a6ed4

// 283 * G

        .quad   0x02112e114298b37b, 0x00cb49fd9c5501db, 0x00c7dbaaf3343cf6
        .quad   0x00768894fe89a19b, 0x0303bfac9d951a50, 0x007a84e70848c870
        .quad   0x00f8410ae49a6bc7, 0x035ab26fa6ad50ba, 0x002a2e067b9f0e35
        .quad   0x03303ae77505eda0, 0x01cbc5892e2fb8ae, 0x000c955bd85a96f8
        .quad   0x01f53141541d1392, 0x0353d6d4488a9ec8, 0x00cc33bb83c16c47
        .quad   0x01980b639798af7f, 0x03b17da70f1a9980, 0x00bc38d7c88eaeb4

// 285 * G

        .quad   0x03fa86ec9b38315f, 0x0013a09b6ce50e7f, 0x0015260c810b5f15
        .quad   0x00bd9f75d220d1e9, 0x0243a1eb6d75271c, 0x005ac1af1e28bb14
        .quad   0x00fc146aef4add1b, 0x02bbad07dbfbbce4, 0x00c34203ad9af64b
        .quad   0x00ff3dd4aebf5627, 0x005ad0e3146fa3c3, 0x0369326a1e07c2b6
        .quad   0x0244fcc931ba37c6, 0x02dc3195bdeb9ee0, 0x0152e02ab0f6a425
        .quad   0x036cc072e08412c7, 0x00be92e49823324e, 0x015b2912390a6e38

// 287 * G

        .quad   0x03c32382234d5a24, 0x01b45b4cdadd33ca, 0x007245a3133ae47a
        .quad   0x00b4357f5b946618, 0x01dade1c7b32f984, 0x00cc5180c81bc2b1
        .quad   0x03a3639af357b182, 0x0355fa974e639161, 0x005d9a8906ae676a
        .quad   0x0248bc2e69a83ab5, 0x00c8103c2a25bcfc, 0x01fe33f11a99ad42
        .quad   0x03b9c89b638f1a53, 0x02cc1b572e408cbb, 0x007fcd8a6e6718cc
        .quad   0x00cc0d0fdf7278d4, 0x012c224df10974bd, 0x00b7871d7ea3496e

// 289 * G

        .quad   0x022a18a4caee070a, 0x027bdf27b341489b, 0x03131a4892359a2f
        .quad   0x01c90e726cfe65a4, 0x02c701665fc3e5ef, 0x02aadc2eacc3f933
        .quad   0x0028c9fa3e1e7bcb, 0x002c08ab8c500f09, 0x0197aed6f9e146aa
        .quad   0x02221850f68dfadc, 0x003922863778ad6a, 0x015bf80a956a39d8
        .quad   0x0184268979bc8488, 0x02f4a96ac12dba72, 0x03572c2f57b08412
        .quad   0x0143984802e74409, 0x00925f0df0f1d058, 0x012412bad74267ca

// 291 * G

        .quad   0x029442c9ae884848, 0x03145335d8fb8107, 0x008cb80bd8f3ce40
        .quad   0x004868be9cad1267, 0x02242502c5b15feb, 0x02d521b142bb8c4e
        .quad   0x00318f47e6fc7896, 0x01d33da0ac2c7483, 0x012cdc5327fd3e69
        .quad   0x00b837716775652f, 0x0351086da5db6897, 0x005384f80d4246b6
        .quad   0x0207bc9be8dce1d7, 0x0298231d902c1f8b, 0x02317c0d74956eb4
        .quad   0x02be7119cc657a7a, 0x01b5c66eb442b6b9, 0x017e2318526a9912

// 293 * G

        .quad   0x01c5df01c9b03b47, 0x021eb31e28f91c79, 0x037daf7729328e14
        .quad   0x03d00518e3f23c0c, 0x005885c8587ab8fb, 0x0374ce714be96abe
        .quad   0x03d7366d182d4918, 0x019b61026cfceb83, 0x0011d9123fa96cb0
        .quad   0x024446c4e22260f8, 0x02e6ff6e212886c5, 0x0133163178d792ed
        .quad   0x013d91191217a1dc, 0x0220a37c540bb3cf, 0x02e308b12d0b4cf5
        .quad   0x03459f351e58e7a0, 0x035ce7c824cf109f, 0x001f014198ff0fd4

// 295 * G

        .quad   0x02506f7ac15b2705, 0x011d35da71d63e51, 0x0239586cd8da5be5
        .quad   0x01be8819d6a8812b, 0x034966db9a718881, 0x03cd2a3b5127034d
        .quad   0x02c117ea5b465e69, 0x009c975e98b2f381, 0x004bc43dac4dee68
        .quad   0x033614a1592fb5ee, 0x0349a9ee5e73c3db, 0x030e28a66e5447d8
        .quad   0x0254b2f6de75a721, 0x026d409c1fd18fd2, 0x01d7c56d70281602
        .quad   0x03ea039d437c3759, 0x02cce13ab2b43edc, 0x01fd5a9f90233558

// 297 * G

        .quad   0x027106b9d9cf80c6, 0x025486710917cd6f, 0x036d793fe9cd3eba
        .quad   0x0208e4b0e6e21faf, 0x02161c5ab1fbcfa4, 0x03fe19f8b993ed16
        .quad   0x0036c1efb61d1e9a, 0x011d8019a71a0128, 0x00f6df85adab7a6b
        .quad   0x0103118c568e4602, 0x00e00f6d78b60d63, 0x0310c85ddff0ca37
        .quad   0x01b871e157c5144e, 0x0003cae3ce891b0e, 0x0114f2a671e482e5
        .quad   0x015cc6d933591697, 0x02fd7ab75cebb0da, 0x01b652b709e69be0

// 299 * G

        .quad   0x030cdd60aab57d5d, 0x0261a0ead3d0df59, 0x01be3e33555df878
        .quad   0x0004b5de457f41b0, 0x02af7b2006a44af8, 0x01bc9daf81866494
        .quad   0x02437d4f95610b8f, 0x01d0054d3445bba4, 0x00381e66fc2f20db
        .quad   0x032988330b6610b0, 0x03c5d075f6b9161f, 0x008d8d740c136bc1
        .quad   0x028449392531acd5, 0x02c6fcb284914634, 0x027468778453facf
        .quad   0x005f554768f66a4b, 0x02b87378a123b998, 0x00f8a72de31e1e12

// 301 * G

        .quad   0x035253eae98d9ba0, 0x0188c4dd58828029, 0x015a656b3977a85b
        .quad   0x022f725824eae7ec, 0x013ebaaead4cdb30, 0x03b6b1ea11f0b345
        .quad   0x0193058113983316, 0x03215244a71178b3, 0x01b0a0601542c4bd
        .quad   0x0242d824aed7564b, 0x01abb7037098e4cf, 0x019d0404c0c87088
        .quad   0x03dcc35445f1fe8c, 0x01d4145ca7b2bcee, 0x0009144355312dd0
        .quad   0x0133affbb552197b, 0x037a0721b36edc79, 0x007486bf1d87e382

// 303 * G

        .quad   0x00b16091b1f7d1d4, 0x01389607686cc668, 0x003481c988670202
        .quad   0x0299fd9a45afecb5, 0x01b7dc877de5204b, 0x02406d1062303406
        .quad   0x03949de74d67d035, 0x00b643847134d272, 0x0159550352485d5f
        .quad   0x02925c80945f3274, 0x00ae9add0e0fc791, 0x0359eb24711e49a5
        .quad   0x0332ac833c6e2337, 0x03810769a0b5d420, 0x00eb244e92766c9a
        .quad   0x012017189ed3013b, 0x007cc021392c77e5, 0x00bb331871253164

// 305 * G

        .quad   0x015a6db88d806ae1, 0x03b9a861048418e7, 0x02ab98280da2822c
        .quad   0x01ed92a3a4950652, 0x03fa64c8afea7497, 0x036e277274e0250e
        .quad   0x031ec7746a81ddc1, 0x033dc45d06fda3d9, 0x00f9a3e36f450f5e
        .quad   0x0364e3abd0030913, 0x011a6eab01bd1689, 0x02d1f09c5a2b5823
        .quad   0x03acb2e24ffa80d4, 0x031aaa16b1baa9e5, 0x014f63e3617f7478
        .quad   0x01a8100e176c20d8, 0x0103bacc5ace34cd, 0x011ac38612e601ef

// 307 * G

        .quad   0x021aa9e12f59ad2d, 0x00520427a732c75c, 0x03d9934b0e64a9a1
        .quad   0x01e6adda86cfd63a, 0x006508c4451f4676, 0x005be3ff35ae928d
        .quad   0x00431e605f14499a, 0x023ca3eeff30caac, 0x0174c9442f1a68d7
        .quad   0x008e0daa930c9c7e, 0x0214c2b4faa33189, 0x034b6b6d64751c58
        .quad   0x00806785d18ea999, 0x0367579f2da26f88, 0x0055c48a5ea306f7
        .quad   0x00542e94a5a0a00d, 0x00f3d7bee7b3e438, 0x0008f55c82351a3e

// 309 * G

        .quad   0x00ef92dd1a9bff5a, 0x005122297571bc12, 0x0074d3d8863f08ce
        .quad   0x02b7ce5a944f561e, 0x012b3ef3af2cbfad, 0x00a93940fa65bda3
        .quad   0x020e7e65f3c92b8d, 0x0008d0da8807cd1b, 0x006f2d7a5403497a
        .quad   0x01d41d146fe73f0a, 0x02c85215e669be47, 0x024751ee0ab28c94
        .quad   0x038421eef4551662, 0x00ec84664ee87c0c, 0x03ad220ac54976cf
        .quad   0x01fde987ee1c2b40, 0x004be0585623dd66, 0x00521e1db3cdfa04

// 311 * G

        .quad   0x03776003d36067fb, 0x038d11cd4172b6a3, 0x02300856890b5aa3
        .quad   0x02f7e20f27818e58, 0x02e35b07ef07d773, 0x01bef23bda677c4d
        .quad   0x0280b8e28c0a8ef3, 0x0114e8c237646a74, 0x002b2f3f9e0d0383
        .quad   0x0256365e4434dd5b, 0x00181f7f11da9e9c, 0x0011817be72963a9
        .quad   0x00ee2e74e901b342, 0x034470e4882308dc, 0x004854b60dc297a3
        .quad   0x023fae9ee3a1fbb6, 0x03f13e51cb5c9a81, 0x0161ec088e1f2974

// 313 * G

        .quad   0x02b5df5fde9d6750, 0x03af0ac42fe94124, 0x03f68ce75a5a8255
        .quad   0x02a1067d8e0ef35f, 0x02f92071d62cda30, 0x00e9813c122bead7
        .quad   0x01e8cdb1d9bc7bcb, 0x03b97b17efe2b7d2, 0x00f03e60158b40a6
        .quad   0x031eff481cac330a, 0x0366ecad85714308, 0x02a59985de984726
        .quad   0x035fe0ccdbc47d89, 0x02c09b1a1d70dd5c, 0x039bd1fb38772e85
        .quad   0x02a28304c4b07184, 0x01dda28635bc523a, 0x016a8bcdaea83e00

// 315 * G

        .quad   0x01a2ef405b393ea7, 0x01b396905a409e62, 0x03a964c59d882fd1
        .quad   0x0216a5b913f8c1e4, 0x02ad33afeee8470e, 0x017ef5ca92a6dc1b
        .quad   0x01c09f1088abad58, 0x028cfc14632038f3, 0x00db5deb01c8364b
        .quad   0x01204e408155c7d8, 0x01f156272392e798, 0x0105f8ee7151e6a5
        .quad   0x02cb06710f141ebf, 0x013e4d9e02042144, 0x01619ad13f6fb8e5
        .quad   0x0130b497509e27bc, 0x004ed835b8a1a738, 0x014f28e8736019d8

// 317 * G

        .quad   0x02dabd6b1e634eb4, 0x0268d1ff79e2e2ec, 0x010e05ba2c8873dd
        .quad   0x0225b4513440e139, 0x0222db853572f71b, 0x00ba33640b6b0eee
        .quad   0x023beeb9b3f376ec, 0x03e25242428f571b, 0x01928668f3638098
        .quad   0x0061fc4eb1df0c73, 0x02073301364cc3ee, 0x00d543862da79651
        .quad   0x009c7cf2e1aa6d3d, 0x0005d03cf31e3ae4, 0x0153aa51d953a855
        .quad   0x02ec62f380158824, 0x027cbf1760eedd4b, 0x0168910f18de1f7d

// 319 * G

        .quad   0x0044c5fac9df2916, 0x0154ed16b97df680, 0x000979a28552c42b
        .quad   0x01310b3abb9e7a24, 0x01fae88a36e652d4, 0x02ceeab4f4be00db
        .quad   0x03e7bb3c06798e7b, 0x03ee3b6c46f15b48, 0x009063ed00720582
        .quad   0x01dbf9e580749e1c, 0x02a4ce8cb169e8cd, 0x02e0d423f59e198c
        .quad   0x0295eb849737e746, 0x0064ae00e291bf99, 0x020cc60174ff50b8
        .quad   0x00d214bc3f4663d4, 0x00ffc140910103ad, 0x00f5a4a3509f7282

// 321 * G

        .quad   0x038bd6974ae84c05, 0x00b9888e7a6d81cc, 0x002f863e0dae4398
        .quad   0x02818077ee0475ee, 0x0109b8179d396f51, 0x023d21d09beac315
        .quad   0x013130831b532966, 0x003d8d20e0e56c23, 0x01b4113e473841d6
        .quad   0x01029b00f467d05d, 0x000bb267b7667e75, 0x00bfe4b30603ef91
        .quad   0x03979901ee77294f, 0x01797e9f881bb253, 0x01d733358686f95c
        .quad   0x0195aa6bbbe7359d, 0x0229b35b8d392caa, 0x01e3fecd4ab3147c

// 323 * G

        .quad   0x01fa0372ced2a2e4, 0x02b43e0dd27aed81, 0x01ae62f642092cf7
        .quad   0x0352fea7e625cc44, 0x033f9ae6ee159c0e, 0x031d452f4d3bc2ef
        .quad   0x0031f03b5b570f42, 0x03749bf60de36c4b, 0x00167328c69ae499
        .quad   0x005bb85e2e49fe42, 0x008212996640cfa5, 0x032c71f59b78b814
        .quad   0x01676d5a73fca2c5, 0x01c8f4d2edac931d, 0x0069455d98a85b87
        .quad   0x0017b4d240ddd235, 0x0315c1f18c5c69b1, 0x00caf172746bf2ce

// 325 * G

        .quad   0x036d2275c44a6f20, 0x02f4bb6fb09db374, 0x01cc6f2c63821158
        .quad   0x02ca3373cf30520e, 0x028190b69c196f61, 0x00d3cfc8af72f47d
        .quad   0x028d45ffd23def3a, 0x01608c596653b221, 0x00f9c23350e856ce
        .quad   0x000f11080873d3dc, 0x003f43d70c590f19, 0x02ac84121aec4643
        .quad   0x02faa3a9c159d1a0, 0x01abacd913a2c8c0, 0x02f57afbb2a8d633
        .quad   0x00e4a4b9a5f2d333, 0x025abe8d73d0df89, 0x0011e2e3b6a14b06

// 327 * G

        .quad   0x026b16f84145682f, 0x02f3d15ec0d80f96, 0x039c2e87e30ecae9
        .quad   0x00c31ec8eb5a82f9, 0x02038b1109322dca, 0x03681a5742b9c69c
        .quad   0x03d35e93589f1b6f, 0x002d5ae259044ba9, 0x01f244cc017e056d
        .quad   0x01226dbbd3efe0b6, 0x00a56a59b5211016, 0x02761ec71b0bd27c
        .quad   0x00ac9022a3e14e77, 0x01f45b8545aad513, 0x02e025d8e1c176b9
        .quad   0x02bff220bc52fb11, 0x00f2944c21b6e62a, 0x00524bf5c5760337

// 329 * G

        .quad   0x03ebf7a0fb6ed59c, 0x01e987662df42f33, 0x01d48b80ff76ca94
        .quad   0x01e41fc7193fc1e2, 0x036afc82151b1ace, 0x004801db91b56847
        .quad   0x02ef3e61823d0dfe, 0x0387415d7d0a0514, 0x01b78df73b9f81df
        .quad   0x02a9d948cc4e25dd, 0x02a2f3d32cdff59c, 0x00a11a3abd1bbe9e
        .quad   0x023c3700361c47ca, 0x0117119982f24ca6, 0x02e31b2bc2df50d1
        .quad   0x01e5c47f897606a7, 0x0167d3fde627b4a9, 0x01063c4587618094

// 331 * G

        .quad   0x027bdd773c78a92b, 0x005fc2c6dede54d9, 0x03f18e516fdaebd0
        .quad   0x01448d6d977e7c03, 0x01ae14626979df42, 0x007c8a02770b9341
        .quad   0x0366dd8eb9174928, 0x03854c0347a448ad, 0x01009601eddc6ebc
        .quad   0x00d39af63d1beb4e, 0x0041cad28075c277, 0x00d71ad0314c3b23
        .quad   0x015e99480b493a82, 0x02640c1b8eed42db, 0x00ebe97d1cf42d21
        .quad   0x019595f7af37dfa4, 0x0034b81bc3ccfe1c, 0x008f1c9bb5598344

// 333 * G

        .quad   0x001ed12dbfba7365, 0x02bfdf32fa5419c7, 0x031bfbd2c27f0150
        .quad   0x02773fcf7ddab636, 0x0205846570d7dfe5, 0x01a646a4a89a2fb9
        .quad   0x03343029a1273f77, 0x01681a329f6bf469, 0x00f4dc46a3a5e2f8
        .quad   0x011f8a7c993dc2de, 0x00e98a1301062375, 0x03efb268b1a15812
        .quad   0x01a0d85a1852f296, 0x0306ef413b359f9f, 0x030958932acda514
        .quad   0x0071780f37dbc533, 0x030bf2dc1288fe46, 0x00524f792d74ef17

// 335 * G

        .quad   0x00b9e12bda0e1739, 0x0376651fa1766ac4, 0x03cb4ab609fd714e
        .quad   0x02e321edcb0c8615, 0x007d0ccdf9545272, 0x0356d3adb6edc848
        .quad   0x02732c879a3dd0e0, 0x03d9eaece485cbb2, 0x00bbdd6595876392
        .quad   0x01e07ef2bc6a38d2, 0x03f29b8b18c7189c, 0x0173344dd4c04687
        .quad   0x02bf3ec3e5456560, 0x031cb3e71bcf6237, 0x01a6e6a6c0e9c39a
        .quad   0x01e0e73e6e6b2067, 0x00fee72bab67989f, 0x013dfa2831f4a06b

// 337 * G

        .quad   0x034b5fee151168d7, 0x02fd7281cefc318e, 0x0239cc80e770c632
        .quad   0x0180d95928fbf38d, 0x0040a8bad3c24b41, 0x031b31732447cc54
        .quad   0x039229bedec0f830, 0x02caf2ebba14f07a, 0x015cacf76b79dcff
        .quad   0x026e1ef86978d9a5, 0x00c16674d8194ecb, 0x004438cb979efce5
        .quad   0x0310909ae13b2e18, 0x02e6e2dd5f0d09a1, 0x03aec6ab2c903fc5
        .quad   0x03efb9456b785546, 0x00ea1e3efddbdf4c, 0x01d7c3b95bb69d57

// 339 * G

        .quad   0x03eab14e40a4c962, 0x009218b865f39f6e, 0x0271706ff2ee4814
        .quad   0x014c7f97ef90ff5a, 0x003d07b9f54b67e1, 0x02d6053e11cbc6e3
        .quad   0x0363a26117ad832d, 0x0146786246f77f35, 0x01d6ac8870c4f425
        .quad   0x02d7109b18a50529, 0x033da9f27832a47d, 0x03be63ae00a17749
        .quad   0x0186653c5ca79d84, 0x0349fc9c82521b30, 0x03f686efce714c82
        .quad   0x019769010caee9e3, 0x00dc846bfdfbbd1d, 0x00bd28a742247181

// 341 * G

        .quad   0x0376932078ab1a99, 0x0272cc812ab8c4b0, 0x02477eeeb68ab5a6
        .quad   0x0269851f0396f80e, 0x025fc74f9f5a2065, 0x007dbfcd32e509e9
        .quad   0x01777318d88f2aa0, 0x013786eb9932d5a9, 0x01bfe4eba8a005d3
        .quad   0x030184293b4cee5f, 0x00425b6d1653d027, 0x02d9b900ba0a333b
        .quad   0x02e1c01bf0261984, 0x024b17de151480df, 0x008036031f567045
        .quad   0x01e3245925f20b06, 0x02c1061c6e02d9a7, 0x00183b87b99889f5

// 343 * G

        .quad   0x01bc64ce046dd5db, 0x01279d8baf28bae3, 0x011e2220ef013b27
        .quad   0x015d4fdc73416f88, 0x01cf10c8d1cc64c2, 0x022eeb4e9582b385
        .quad   0x001900da731d3c80, 0x005859dfffdd778c, 0x001c8f3617cc5e37
        .quad   0x00aa3746b10145ef, 0x013c336d078bbf1a, 0x036e4fccffaada64
        .quad   0x02df8fa3f4edd587, 0x03e146ab0fa172f6, 0x0360a07afb8a7ecc
        .quad   0x00f6e23af49d17ad, 0x012ded03d7988a37, 0x004b2e26e26db7cc

// 345 * G

        .quad   0x005a3adc7bf2f777, 0x00283283c3d889e9, 0x0386f5b034095683
        .quad   0x03f546fd0f7588dc, 0x01a8b303ca224800, 0x03bf64f8d5b6fd07
        .quad   0x03ca8d2f5e7b1aa8, 0x0336796e41d92800, 0x0169506a527e4ec6
        .quad   0x0336e8cb4ede0ff4, 0x01b5d5d6a788921a, 0x02a40facd394b107
        .quad   0x011c717d345c46a8, 0x01e25baa72832f9e, 0x03e056c028c86dd3
        .quad   0x01dd5c44be222382, 0x03f2ba3908a7c2b2, 0x0016ebc1aeceb8ef

// 347 * G

        .quad   0x00b95e9910bcf75a, 0x0233f41c40b4b8c3, 0x010d3b1e19e889f2
        .quad   0x033f8d621d23d727, 0x01a7c3214dae97db, 0x00a5d6614c96dfc2
        .quad   0x03d5f25befc0e128, 0x00a0e69cbb2b8d6b, 0x010fd78b1d51d1a5
        .quad   0x00ff097a2d19f365, 0x0054fb1129983f14, 0x00f9c53d46bb7d5e
        .quad   0x022daf4283037118, 0x00f1d302aace6fe5, 0x00fdddceb0ca86e6
        .quad   0x034bd0c83d756620, 0x005f194e32771bf4, 0x00159af9ae9c7a7a

// 349 * G

        .quad   0x0369c1c325222668, 0x036c685673cf2e83, 0x0248227dc8380202
        .quad   0x017a656d726df251, 0x018e4daeb87520c6, 0x001912d6d23f1064
        .quad   0x02270e2b51185f46, 0x01338f626b3eea3c, 0x01d43c19f1df6b0c
        .quad   0x012fcd520b25f486, 0x026f253f589c7c1d, 0x0206f059958b0607
        .quad   0x03c909ec90ba876a, 0x02f5eea3f8b8cf8e, 0x02c98e4487b0fec7
        .quad   0x0277731c22dd3d8a, 0x02232bb20fd5ac9d, 0x0073f0d656cba9e6

// 351 * G

        .quad   0x02be313d1a6d8cee, 0x02f3beb932595273, 0x01b29dbbc6551711
        .quad   0x03ce88e872bd3e20, 0x00be8553f845c491, 0x0305e2b1863d4967
        .quad   0x03b6c2d306f39964, 0x00715541acebb40b, 0x0000cb1751361066
        .quad   0x023b5cd869423ca8, 0x029e154c0a137124, 0x02d6f725fd0b0b88
        .quad   0x01a5d1ec00314b22, 0x03ee1e2684a51d89, 0x00c5f5b89c235036
        .quad   0x00d3d27c639031ac, 0x030c248b32ea5ad0, 0x00e551cb114dc70d

// 353 * G

        .quad   0x00cc3d46d3631063, 0x02b67a167a48f52f, 0x001a7cfb61145be8
        .quad   0x0009281793af1982, 0x033913555434d5ef, 0x00944947c84eded2
        .quad   0x035577f9c33e05f3, 0x0130bab57fc885f5, 0x007b5e9924cca0b2
        .quad   0x0097d7778be06735, 0x0313f87447071bb5, 0x0190803267990114
        .quad   0x01ec8cf2e1307491, 0x016eac336c88319a, 0x010e36188efec045
        .quad   0x02c544ea3697b4ad, 0x014d93ae8e0899b9, 0x01cae4dbd583e2f8

// 355 * G

        .quad   0x01c1f96b4c0c9b03, 0x03c2c9ac6bb00970, 0x01a271a0c11d85ce
        .quad   0x0280bfe6638fc868, 0x013aa47f54962451, 0x00936a185022aada
        .quad   0x0145a1a22ecae8cd, 0x000ed2ff068a5676, 0x00aadb5708114381
        .quad   0x01c2cb02dbbb8751, 0x0133e7ce99711e3b, 0x03f2b82e33692542
        .quad   0x0193fbf756e84f2a, 0x0252f4ff6909e657, 0x023147f52d393365
        .quad   0x02fdd41e2c447ea0, 0x03ade0a365f60732, 0x00a258f940ebd89d

// 357 * G

        .quad   0x02b679a55263ddb3, 0x00afdd8e89921d29, 0x02549a15fabcca7e
        .quad   0x0133743051663134, 0x03d76ac5cf29c6f8, 0x0220106618dbe1e1
        .quad   0x03566a38efbfa863, 0x03c73e8def549fe9, 0x00c3fe57d5059bc8
        .quad   0x00a0ee059a8ee3c7, 0x02dab38ccfc2087d, 0x03dc7868b08a6442
        .quad   0x003ec79e5e64c720, 0x01182d558eda33b2, 0x016bfac1cd8730a7
        .quad   0x028c21408aff2f74, 0x004afd0de90c82ae, 0x0128109360496317

// 359 * G

        .quad   0x0256e0ba48d552b7, 0x02991fd1779e0737, 0x027d768f1c2640db
        .quad   0x03bdbf66baa66455, 0x02a5506158edd591, 0x01d909534aaf3eb8
        .quad   0x00ccd2d3ac4b61f0, 0x0176b7b4f65d1683, 0x0084364bf7db2a88
        .quad   0x022617e0f443187e, 0x02bdaeb6ac789d89, 0x02ee6a5f21ec3a88
        .quad   0x0012b0d8606a5993, 0x00516bea1e2a452d, 0x0336bcc1f54c2fd2
        .quad   0x00ee4dd9e0b65eb8, 0x01962c26665c024a, 0x01a3c639e5a5d0e3

// 361 * G

        .quad   0x035506d0ca115570, 0x02534ad7f93c3459, 0x0202299340c19a90
        .quad   0x01dd12a6050efb5e, 0x00e0c15010592df8, 0x0363f893b1302467
        .quad   0x03b2a82792fc2281, 0x00372028442ce73e, 0x00ff7b714bbca470
        .quad   0x008f400ed80322ab, 0x039dfc54d6b40a16, 0x037287639a483981
        .quad   0x00a394a319507376, 0x039a36d23682260d, 0x02b25d858cd4aa35
        .quad   0x0316f722321c250b, 0x005782999a8473eb, 0x0037ac184f1bb868

// 363 * G

        .quad   0x0160afdc75101fa9, 0x01e06448ad399242, 0x03ec7d43f97a6fe7
        .quad   0x025958174a1f5813, 0x004a998bd1e10856, 0x01326a4a6d2a98e0
        .quad   0x0042b344b7b99d91, 0x0321077c4d05c138, 0x01eacc83bab59258
        .quad   0x0249e7150b06b46a, 0x02bff466e95f10b8, 0x036a496f00cb7c82
        .quad   0x03c51047c4863282, 0x033c6626fc074f24, 0x009fb09439536271
        .quad   0x035f573227fb36de, 0x0228b109ac75b482, 0x012c83c9229f67e0

// 365 * G

        .quad   0x0181720b9083fddf, 0x00ad5b092692d22d, 0x02d8b9f2d364dcd7
        .quad   0x02cd3ad1e60389b6, 0x030577be8ebe741b, 0x034e65ff83680c90
        .quad   0x01d2270a2f70c397, 0x010fdef024f7ed36, 0x00f2cf766627e6e8
        .quad   0x027dda6d5e1cc3fd, 0x00776bd50a4a11d3, 0x03f6c5d204340108
        .quad   0x004dfc15682c1fff, 0x0020f8255ceccf63, 0x022fb338e0b340a6
        .quad   0x014d1ce593debaa0, 0x01ab0eee922e272d, 0x005006ce92929ea4

// 367 * G

        .quad   0x0002cf77819eec42, 0x00356de4463471c8, 0x001e2e9e93831ba2
        .quad   0x017141de63554adc, 0x014acb9825b610c5, 0x0086ad182d61f459
        .quad   0x019353b7b38aabf7, 0x032397fbc339ed18, 0x01b794aadf61098e
        .quad   0x0038e46c802a879a, 0x03e5e181cfbc66ba, 0x01eaaadeaef54830
        .quad   0x011d81f1d95d2cd1, 0x0337a6bc06ca1a61, 0x02c31526559a3723
        .quad   0x01f421d99baca902, 0x00e762aa65a38003, 0x016edfa504f0e95d

// 369 * G

        .quad   0x0324075f2d1d7571, 0x0109f0ec776ec6d0, 0x014b33440dcd3e95
        .quad   0x03cee15940293736, 0x00d7356706e068b2, 0x01d2a9fecca9b047
        .quad   0x0225b06ba3668ba8, 0x025d1237f472782e, 0x00204d519eaa8ed3
        .quad   0x01bf4a96448a93e4, 0x0091c815dd46004e, 0x03bedabe3ee16d39
        .quad   0x02e3aab1b500ae65, 0x00ba44efe66c5ea2, 0x0053996781dc7292
        .quad   0x03b9a9753a881fba, 0x03b25436c2a5deaa, 0x006e6ae9b94058cf

// 371 * G

        .quad   0x03eb577e1fb24da4, 0x01780f025c6bdecb, 0x02d3d62ff3b51c09
        .quad   0x016b0a8f344f7cd9, 0x025c3fdf7f056e0c, 0x0203fb84f5cd0f77
        .quad   0x0202d7669a114edd, 0x01d427e23c25bbbe, 0x0084d63e998430a4
        .quad   0x02f7526d91430e00, 0x01c7a9d9a619feb9, 0x037de8302a1cdca5
        .quad   0x027512e465883082, 0x02cad31dde6d51df, 0x022bc44f01f9e033
        .quad   0x00e5c025d7a47b28, 0x000f7f41e2c70184, 0x016095406ff5d3f3

// 373 * G

        .quad   0x030ef4b801b4fe41, 0x00bbe6697df3d4b6, 0x02cc0e96c266d2d4
        .quad   0x03f9c2a640628cdc, 0x006a4571f0f8d779, 0x00d4ae119a2f525b
        .quad   0x01751a1f210a6e05, 0x0218961e5b584593, 0x00e11343c1231589
        .quad   0x0197b252d3f8f288, 0x004077ec036df48a, 0x03b5b47297d80b7e
        .quad   0x033b93c8c75f1ae6, 0x02412e86df025588, 0x0370a515260dcc7b
        .quad   0x03ed327bde789905, 0x011b0d3ecb4abf28, 0x00454a9b9a3d69e0

// 375 * G

        .quad   0x03350c18d20bbc21, 0x027fff5e16feb6c8, 0x038c13601e792ed6
        .quad   0x03c66dce479a09bb, 0x01d1965bc33d006e, 0x035d0fb29a027c23
        .quad   0x00f19d7c770da1f1, 0x0022b7384d8e4d18, 0x0186ba31018dedc5
        .quad   0x0300a96229f75287, 0x028ed186bfb04c4d, 0x01530cce67fb5db7
        .quad   0x02f2edd976f5c2a4, 0x00976c89c82ea52b, 0x034b4b8a1823238a
        .quad   0x0115090780553bf9, 0x031f8e7ccc826de7, 0x008c1a518bfe77e3

// 377 * G

        .quad   0x02d6ba9f38c946fd, 0x024e5f07bbd1f87a, 0x0181398fb3276255
        .quad   0x00fb9b7625713e35, 0x020661ccd02484d6, 0x021fb727606615bf
        .quad   0x00501583e18a3ed4, 0x027a5b371efc12eb, 0x01cd64a8ddfc585d
        .quad   0x025b2edabc2aba3d, 0x03e793deb3ae46d2, 0x01c454c7047b8f9c
        .quad   0x03e7c45f4f89df4a, 0x031c50524362bcdb, 0x036e4357ba4137dd
        .quad   0x024ea183736e6b18, 0x02d91902a32ba9b3, 0x01d74bcf77add1b4

// 379 * G

        .quad   0x01d9a89de6aaf104, 0x016ae2f547d2a419, 0x024b8c54925e567d
        .quad   0x03add453bb6a2112, 0x0140ac1688825cea, 0x00b31db9350cdc60
        .quad   0x00d54d259a9c6f7e, 0x010c571174946883, 0x0166fe6bb1c529e6
        .quad   0x0310b2e0861854e8, 0x00d5364066d5de25, 0x032d69d705dc8eea
        .quad   0x01053b12b3d6d898, 0x007c0675ca2315b5, 0x0192c10fb026ee8c
        .quad   0x0233c6e967e9badf, 0x000c27bb59e56fea, 0x00300e9b746288da

// 381 * G

        .quad   0x01be81d290f60654, 0x00ab8d53952bc7c2, 0x0161013234bd2fa2
        .quad   0x018fa66c5a4c8035, 0x012842d99287d137, 0x026dd61f9628158c
        .quad   0x01ad7233d220b313, 0x02f57eb3ea4b18ea, 0x00e113dfed26b912
        .quad   0x036f15953628d7e3, 0x002975ab181d8324, 0x015b43da37ebeabd
        .quad   0x021060f95b717eb4, 0x0281e50f658fdcc8, 0x03e2935443e6de45
        .quad   0x00d5cdc2ac561cef, 0x0159de87779b130b, 0x00152dd9f6b5e35b

// 383 * G

        .quad   0x03475f1a155f8363, 0x020917245c1a4498, 0x033523bb62c7e6fd
        .quad   0x0392bb691c11d385, 0x02cd265213901098, 0x01d197482e10100a
        .quad   0x0086620a7a49bb85, 0x02d305ba1b59c8b9, 0x0085d9ba5d6b001f
        .quad   0x025c00653d86c7d8, 0x011c670b392c1881, 0x02c1b369791807ab
        .quad   0x00b6c1aa12ad15e2, 0x00ff4d8ba0335db4, 0x02c256ec081548dd
        .quad   0x00503e99ffa7f698, 0x02bac88952257161, 0x0104bd92de113556

// 385 * G

        .quad   0x0197a6df5675e5d4, 0x03b677386adf7cc0, 0x022aed135d917d4f
        .quad   0x01a5bc9c97778f00, 0x0060cba23fb3112e, 0x01873fbd7aebcb2c
        .quad   0x0332c4508a301a89, 0x03ec1827396ceaf1, 0x0067ef727995f9e1
        .quad   0x0365838ce3b851c6, 0x035b82e119688ef5, 0x03ea6e37327d015a
        .quad   0x03c8ff83462d2398, 0x03de4bfc37dcc14d, 0x03183e6448555804
        .quad   0x0056df64d8b85efe, 0x03398c44a8377c50, 0x017ff551f404755c

// 387 * G

        .quad   0x02f31d80b1e6e897, 0x03673d89a4b36fd2, 0x00e45808dd786f9f
        .quad   0x0342b37225f8794a, 0x0338c594b918c7ff, 0x0137cd51f3deae6d
        .quad   0x01d0c2393ff74309, 0x02d6e0c1cdc00d48, 0x0186bebe446f37d9
        .quad   0x027c1e0b3d5b5f93, 0x0168f4e8269b0b8f, 0x034b076f097dc9bf
        .quad   0x0355b501ab5b55df, 0x03cd017f6e54e930, 0x03ff09ade9c8087f
        .quad   0x00f71a0bc2219570, 0x024b65711d36e9fc, 0x011dc6218e03f133

// 389 * G

        .quad   0x03b06cf4e7f60370, 0x02c8f74cd202b10e, 0x01a4183663a33171
        .quad   0x026ce9dc661856ee, 0x019e9e4950f64dd9, 0x02b4b0f03eb21fa4
        .quad   0x032a23dafc8a881b, 0x032f0fc8bc336181, 0x01d9467652c3da40
        .quad   0x00f942ef67ab6ef1, 0x02d4056f3b320562, 0x015e6ae7cbf03123
        .quad   0x00af2162b97556e8, 0x02c7da15d93ff598, 0x003020f5c803c2ea
        .quad   0x01c52e19e7a9308d, 0x0037ed5e95cd5822, 0x00559dca914279b8

// 391 * G

        .quad   0x03b1d1ac183cf579, 0x00618e8c58c6083f, 0x02a28f30670a3213
        .quad   0x008a354e3c9f00a1, 0x01aa715380312cb2, 0x032f52888b71463a
        .quad   0x00ee26ea8554a1ef, 0x02f6d86f7b3f92e7, 0x0054a05d56d333a5
        .quad   0x01a2e5227ee44d5c, 0x01e93da3ae7392ff, 0x025fc749fdad8619
        .quad   0x024ad8e8ae869e2e, 0x007d602717a27f88, 0x01f08ed37a1060ff
        .quad   0x0295d9d333667c24, 0x01d9efef80b0effd, 0x007b1e57db797b01

// 393 * G

        .quad   0x0111c6c6115c4f6e, 0x027d50194b77b30f, 0x02ce870d0c1b8d7d
        .quad   0x025c0bba31180e1f, 0x018b64af500f176e, 0x009140e234195ece
        .quad   0x0221530c729d15e2, 0x02f4986c0f14eeb4, 0x010e7f1aee44578f
        .quad   0x015dde8c7c7adf69, 0x0147eb98e47975cc, 0x00bb715173890846
        .quad   0x017899a456bfea97, 0x03c5d29d06330896, 0x0187d70478f2a022
        .quad   0x00846cb4a6521d7c, 0x0007a2432c09f9f8, 0x01f1ae264e8ccb06

// 395 * G

        .quad   0x028c9aa774f09114, 0x0252a512491379cc, 0x020b223e50b287ec
        .quad   0x00d457ded76c8a93, 0x0347192e8427747b, 0x014a50bc0c11a59f
        .quad   0x00f692d1bdddc9cf, 0x03b556ca9e52a2b6, 0x00b2f0cc07a6e9af
        .quad   0x02f70db564b94297, 0x000eb6da1a8bc936, 0x00fa16a29a4c7f6f
        .quad   0x0174f93d38af8b51, 0x01d77de537a8cb23, 0x03d0310128a1ee65
        .quad   0x03fce4ddb965677f, 0x03e9b1a33428ae89, 0x00de129b841d4e1f

// 397 * G

        .quad   0x0381b7800dcd3963, 0x0311edbd6ce8d13a, 0x03dc8967520d9449
        .quad   0x021061a0bef48c78, 0x00fdf8dc0b509296, 0x003eaaf499211bae
        .quad   0x03bd53044a3e5d61, 0x01227c4011cf77fa, 0x00765283131bc355
        .quad   0x02e66f2b1f290bab, 0x03a90ad56cbb331c, 0x0287c2208cf87088
        .quad   0x03e1918086cb6e3b, 0x018112836216e1a8, 0x00d32965a1ddc44a
        .quad   0x0168a03cbdc9caa2, 0x0192e099f30bbd25, 0x0130de8153c46063

// 399 * G

        .quad   0x0118d2a536202cac, 0x009b42c3a0332401, 0x002913b13d8f4c7b
        .quad   0x00078fb45cf9a24b, 0x0202a4635a8aa4a3, 0x01f074c67d212dc6
        .quad   0x033db6e2fd80ab45, 0x02a9638709e96592, 0x005c58bff6da3e2c
        .quad   0x0099fd354c7ee6bd, 0x01e133be0a033eb9, 0x012a72be08d31c81
        .quad   0x03a9f445bd26a00b, 0x00d012416f4672e8, 0x03f92047b6d8e9c4
        .quad   0x00449e842243b260, 0x034a1201299aeb89, 0x002102a570b95306

// 401 * G

        .quad   0x0129e0b489e33321, 0x017b55fc66a17813, 0x01d5c8f3d40239df
        .quad   0x026377d004e92a98, 0x03985bbbe3fbe4e6, 0x00c7b1fc922fde89
        .quad   0x0259638773727c20, 0x023b717bc25d1fac, 0x015f6300459b8d20
        .quad   0x03e5424f5104d699, 0x017664eae8d04541, 0x011f703fcb5f9a14
        .quad   0x026424928fa1de0d, 0x02b1162dea17fa64, 0x030fcf8bc9cddb01
        .quad   0x02ba28ca2c8ea912, 0x02961be63e09f449, 0x008c8660380003df

// 403 * G

        .quad   0x02aa0c554b5f7e0a, 0x020fce5995ed8b2d, 0x03337a632355620f
        .quad   0x02315a0da5a12e14, 0x0098a0f869aa6405, 0x0308b211312eee07
        .quad   0x01f0f961aa04e6cf, 0x026557decf77082f, 0x0026b712108ec9b3
        .quad   0x02096e528e533f4a, 0x03d8d868cf01d282, 0x02faf2d3b2de283e
        .quad   0x016565e69086c3bf, 0x03213aaa8e89f307, 0x0102604fabf004b5
        .quad   0x032321b553764c06, 0x000a14bea8696a37, 0x000fd9a0332740b6

// 405 * G

        .quad   0x03584a84d94a8b06, 0x008af927e5d1b67b, 0x0111a386d4217fe4
        .quad   0x0075ed633e471b5e, 0x012bd16e34a6ec5d, 0x00d273beda7a36cd
        .quad   0x0298ecc17f368546, 0x035db12af97ff956, 0x018b62d912246f66
        .quad   0x02597874d4caea27, 0x011c55959ee63064, 0x03554ef70bb76e98
        .quad   0x02c6f9c41a0a0cf5, 0x02bb8f4b896c0041, 0x01ad2a240b2dc495
        .quad   0x030d8cacc86079cf, 0x00f03aa9dd8babe1, 0x007fcb62ae7d4c7b

// 407 * G

        .quad   0x03c4b5cda21b7990, 0x033eee4a6b2485e2, 0x015efd67a63000c5
        .quad   0x03c28c9cce3bcbd6, 0x0216550481c02dfa, 0x0331eb263c9fbaad
        .quad   0x020a7af0c502c06b, 0x01713e1da6dab35d, 0x007f6156a6bcacd4
        .quad   0x03acc35d0375854f, 0x032dd628f1cb8858, 0x028dab1042aec657
        .quad   0x02ca0a5171604170, 0x02ea8ac38f4f695a, 0x0211ded6d98d44c2
        .quad   0x013cd2792e893e14, 0x03efc32753ca9f00, 0x00016509558dee4d

// 409 * G

        .quad   0x023599bf884875ef, 0x00a8be91ad4330fb, 0x0379a9c8494fef3b
        .quad   0x01170b4327d57914, 0x00c6e9cb46996cc1, 0x03d04f3a57c4f7fc
        .quad   0x006cf4c434606586, 0x02077e62b75dfaa0, 0x01c416768adaf5ce
        .quad   0x02374e7809d6d86e, 0x02089b253f92564d, 0x01dca78bb1d127f3
        .quad   0x015bf6c6771bd514, 0x0284dce573cd8835, 0x00c98e4fb70f4b9d
        .quad   0x025122966d15f08a, 0x03bdbb1a9896a2f1, 0x01e6b69a78b4f534

// 411 * G

        .quad   0x02e446670fe3ca2d, 0x003b16e3ea5a0946, 0x02555024fff8a3ef
        .quad   0x03428eb3ca07f901, 0x00e518e81aef3dc0, 0x01aa36780acfceba
        .quad   0x01ea25919bb7fda1, 0x02120a25624971f0, 0x00c769648900a844
        .quad   0x01be0ad8b04ba235, 0x0344f75eb377811d, 0x020d6220dc36b403
        .quad   0x01bcbd11c9abff86, 0x009533366bc6bcd7, 0x013f5193593c6764
        .quad   0x001aab8710982f75, 0x012d237e504ac511, 0x01b19660bfb5c4e5

// 413 * G

        .quad   0x001bdd4fd48f5f3a, 0x03189d7c8433a73b, 0x034ecb232047c7fc
        .quad   0x014b6f352323ff5c, 0x014a9b3cfc666dde, 0x023da93d00539325
        .quad   0x01517afe1bec8232, 0x000c6fe59582263d, 0x017aab49a2ab1fc6
        .quad   0x02027df16932807b, 0x035f5def1cb3b551, 0x025af6f97cf4f99f
        .quad   0x00c239e6a7ff7e1e, 0x01539cfb093ef8c0, 0x015f3fe113337b62
        .quad   0x008e5942a394050a, 0x032c90091ec1c2ff, 0x00c2ee4080e40d1d

// 415 * G

        .quad   0x037dcdd1e00abbbe, 0x03f6d44adf969b62, 0x013da0a8ac3a5e49
        .quad   0x012dd9740bb82bdd, 0x02779309247cf5aa, 0x01cbe822caf2cc5b
        .quad   0x0304c671dcb897ce, 0x01a309dcc8fd0d18, 0x012dcd5307a44663
        .quad   0x006a538a0bd4e50a, 0x0209bbef738a5c0b, 0x03d99d18a5b3586a
        .quad   0x03919dac26e539a0, 0x025590e3c9efbd42, 0x03585f3052a03326
        .quad   0x00a24618f42aa382, 0x0362a30c20059243, 0x01021c96b9ff2da7

// 417 * G

        .quad   0x02c57d2ad5e3bcac, 0x0202fff9eeb1ec74, 0x013fc384e18e79ac
        .quad   0x01af9f01ff255ec8, 0x030f321156a16d73, 0x029494bd90ef905a
        .quad   0x01f88bb56c987d11, 0x01e56352ee7563d0, 0x00136a65324130f9
        .quad   0x03fdc38b33bb6b83, 0x0251a8833911e0f2, 0x03a8b21f7e698bb7
        .quad   0x0200ced09027534c, 0x003458da52cceae7, 0x018ac63846573252
        .quad   0x03728cbd28f6705c, 0x03ef6bb9f5edd862, 0x00dd3825497ea03f

// 419 * G

        .quad   0x02d03cf6ce0bbe9d, 0x01f17895b5f00f8a, 0x039d679f0995451b
        .quad   0x0232745779120935, 0x0153737b082a72f7, 0x0314012cdef83379
        .quad   0x025177e9a7d47c99, 0x02a423ed0beb2283, 0x01a73539aa609c3f
        .quad   0x01a37974f9137b5f, 0x00970444bddc6b04, 0x025f53010b2ed25a
        .quad   0x0110d86a5a861d92, 0x009416ded82f9516, 0x02df094353d59c83
        .quad   0x032597a10c7b529b, 0x02a741fef8344a20, 0x01b5042e8ed8f310

// 421 * G

        .quad   0x030a0a508ce96127, 0x03bab0a86ce07490, 0x034b2e12bcb129ce
        .quad   0x035255e22fac506a, 0x01e2104f77859ef6, 0x0043556eadfe3ade
        .quad   0x0329eb7e4cae4074, 0x023422aab180094c, 0x0026492ca52d17ab
        .quad   0x01dcd10207164cfb, 0x01fe97ccb35650ac, 0x03f0f796e64fbd93
        .quad   0x0268b43c79fd4a8a, 0x0209733cfedd1581, 0x00a74bb8580aed15
        .quad   0x0357bce99a432f6b, 0x020438d237b8e18c, 0x012b6009a7424b86

// 423 * G

        .quad   0x0133e5e2815c49b1, 0x01938719ead6aa1b, 0x00688c6e1be76173
        .quad   0x0166009a81279310, 0x035dfd009753180e, 0x02e070ba85161313
        .quad   0x00ba5b5b0771378e, 0x01856ca8a641ab00, 0x00dec3e7e28bbb74
        .quad   0x02d7f5bbd08c9244, 0x00d93125b52f869a, 0x00dbc0a991c52dbf
        .quad   0x0270e383b2d4b07a, 0x02da57a294d32627, 0x0012f85f9b55dd7f
        .quad   0x03b769f01429dfb1, 0x02290b17bd7613aa, 0x00d0b9e05f12e210

// 425 * G

        .quad   0x03eb262ab6e19770, 0x037e3e5a02338061, 0x01427107350a528a
        .quad   0x00a5fee7ae4dded7, 0x03c7d6fcff2d340d, 0x0020aa4f4bc30d43
        .quad   0x007573b3df57771b, 0x036b189fee0386a5, 0x00826e56ae69941d
        .quad   0x03863aee52df97ef, 0x00a2390745a248c7, 0x03ef0d723eb80cd5
        .quad   0x011e2df50f24b8a4, 0x004706ce2dd0614d, 0x030439d011991f49
        .quad   0x03706a6f9cacde0b, 0x030e758021c61285, 0x01aa048095cdfb23

// 427 * G

        .quad   0x0349999db16f366c, 0x01df467336f5e879, 0x003b7b863e3a5140
        .quad   0x02f01e465cb1d650, 0x01097247e771089b, 0x03272c3d3b66ff47
        .quad   0x010532bdd7ffc3d8, 0x0030c7bce48321e4, 0x0186ed6124817fb7
        .quad   0x009f0e5fd9ec93cd, 0x01275ae4f811d14e, 0x020506941b4539fe
        .quad   0x0227a6e6c671c477, 0x03f5fab20dbdf2e8, 0x017b9ac02a51165d
        .quad   0x0173b00c8c6bdec3, 0x0243f374bab3e8a1, 0x00f3609a01753618

// 429 * G

        .quad   0x00c6ff1dfbd8c0be, 0x03d62812cea09beb, 0x01bb8fca765cc77e
        .quad   0x02ffddcf81a5bc85, 0x00c198ef4d600a9f, 0x009e07d0c189ac26
        .quad   0x039e2b7b85e12149, 0x004dcecc4945759d, 0x0185af9797d90126
        .quad   0x01993b2dc6433f06, 0x0024141212484c97, 0x00a647fd12701959
        .quad   0x0090663572afa08f, 0x00b517339f86465e, 0x02eebaaabb79aa56
        .quad   0x037dd77af19b1b48, 0x00256ceb20a1a6b3, 0x01897a113ce90206

// 431 * G

        .quad   0x030deb73a761bee2, 0x03ea75cbd39d81f0, 0x005141754d2aa548
        .quad   0x02418b4667c5a42b, 0x03d44d463470cf95, 0x033427d5fb6c909a
        .quad   0x031c94e76410bc15, 0x0225a9d35bd0b71b, 0x00744f9ef206d608
        .quad   0x0056d55af6fe9d7a, 0x02d2019411dfb360, 0x026526a6e3f73773
        .quad   0x01b7d91cfb978781, 0x01796d3e06b8b702, 0x016f07233ed1f484
        .quad   0x03d140a244f497c5, 0x01ff7b7597abd251, 0x008d02d35c0d74de

// 433 * G

        .quad   0x0132de82a76d358b, 0x000a0fb5337cdafa, 0x006840316ce47ede
        .quad   0x0005b964e93bc18d, 0x0396227f4afaddd1, 0x034f62ae166e99a8
        .quad   0x026fa90b3934a88e, 0x01f0055a38a41cf5, 0x003581db3c88e802
        .quad   0x020bbb760535378a, 0x000e24c5370332f3, 0x0072126224d6ce0f
        .quad   0x030bdd0bc8f185cb, 0x02eb8db01990c36d, 0x024003d7f8c10b54
        .quad   0x02ed4e387f8da08f, 0x02d8bf892a57e93f, 0x014bb31734b9b5be

// 435 * G

        .quad   0x02b49077339ef301, 0x00b4026b966ad17c, 0x000ea68490e78bef
        .quad   0x03bc841d43cdb0dd, 0x013cbd72340a3642, 0x0226dadcafa7ebe7
        .quad   0x018c0074134efc44, 0x002cde8f89bbe57e, 0x00a3f36d6d99a149
        .quad   0x0038b71a1b4a008f, 0x01594dc5a7d43304, 0x022dc11c66c1df16
        .quad   0x014d93331a5b279e, 0x0196efedde89818a, 0x03aa5bbec81772e1
        .quad   0x00f7f0f173d2855a, 0x002a0eb742e71a85, 0x0133eae22f7cf14c

// 437 * G

        .quad   0x01d5079d1e3fc36b, 0x002b7a6c6b044a2a, 0x02836fbcc68d2d0c
        .quad   0x017d5dcdd8102367, 0x0263265ff740b59f, 0x03e8eb515557a7b8
        .quad   0x0367d550c52951c4, 0x018cde2edf6b87ae, 0x00371cd75302e3f4
        .quad   0x034ce5b291af250c, 0x03b10c49e5aacfa3, 0x039509853979b58d
        .quad   0x03cb7f2505de45d6, 0x026b37e387aeae97, 0x03f83ea60318672d
        .quad   0x00aa052e3907f62f, 0x0316585ab8d21c28, 0x01c9c73a29b3e763

// 439 * G

        .quad   0x006942e349fa9bc8, 0x0215baaf56b7e125, 0x00d4d8580cb7f8bb
        .quad   0x003382cccb0b444b, 0x014fe91dfdd1804b, 0x00e347351fb0dc99
        .quad   0x02d0d89f0e0443e8, 0x01178c1c634589ff, 0x008d1bca04d0d865
        .quad   0x037ecf71d2c283f4, 0x02fb65c4ca823ddb, 0x033efb29c7c109a3
        .quad   0x03104bce41199fdd, 0x032207ffaaee8ce8, 0x01ca2332d4e88d2f
        .quad   0x039c5b7a0b253493, 0x00835db7782a0e6a, 0x0092f21af559d77a

// 441 * G

        .quad   0x031fc4de13d7bcfb, 0x008e7456861dd510, 0x02454adc46d1564b
        .quad   0x0331a0cb5a827fb8, 0x00b9d3c92ff6377f, 0x00ecc15e28a12262
        .quad   0x0099599d607b11cc, 0x002a5720b56591e2, 0x00b399083422bcbe
        .quad   0x027d32966a0983b7, 0x011daa2f00a1f816, 0x0110289277c2275a
        .quad   0x034f9991fdd723a6, 0x03aa3c58f0caa74e, 0x02beee0233b41d61
        .quad   0x003d35a33decc653, 0x01d30897f5e5cfc2, 0x01fb72991c67deb2

// 443 * G

        .quad   0x0393146eff158074, 0x03db529cb022f340, 0x01a801d50f020b0e
        .quad   0x021cc4a399693591, 0x0373190388159214, 0x03930ae55fe069b3
        .quad   0x022a14455c3101bb, 0x03aa67256c30da36, 0x018345cbb0e40416
        .quad   0x036826bf96ecd534, 0x01e31a0a41c04580, 0x00b3e9150deec27c
        .quad   0x037655a47d74adf4, 0x030293a0dd131ebb, 0x004fe1c6eb5779a9
        .quad   0x0065cb691eec96f7, 0x01840b79dfb56a7f, 0x01b0aed16cc4c746

// 445 * G

        .quad   0x02189f300370b5da, 0x024d8662e243dd27, 0x0300e64c701865cc
        .quad   0x01ab18b1272ef752, 0x0021185cc76382bc, 0x0319fa20b9a540eb
        .quad   0x0310a69487ae63ff, 0x038f89f149dd297c, 0x00c2c9e48e808f4b
        .quad   0x01d229c289d6f885, 0x00bba268e010c47b, 0x00bc1abf1a478eaa
        .quad   0x00d48d413fa86f31, 0x01e06a2137bde0e9, 0x034019a060c3c0f6
        .quad   0x021a58d59aa2298c, 0x023188bed029e0b5, 0x019ba9bb160ebce5

// 447 * G

        .quad   0x01064425c0a9ca36, 0x0379759674db57da, 0x00b6607882920bce
        .quad   0x03227853bf52cae4, 0x009dab6d2e435e8b, 0x03ed59d044c6a3a2
        .quad   0x02d63c9119d9b67c, 0x004abdf84379732f, 0x001c6622969e6bde
        .quad   0x036b6d8457d5a5e8, 0x0341752de2d5a980, 0x00eb19dfc1fa15a4
        .quad   0x030ddea2c2099511, 0x00c61e6f9c15ae02, 0x02a651b7432a18a6
        .quad   0x039a5393401a5e6c, 0x034a518b85c4a863, 0x01160b2fe10bd8fe

// 449 * G

        .quad   0x00b5389160b89956, 0x03e8623b5713fbdf, 0x0388b90c51f0103b
        .quad   0x032ebf709d18ae3a, 0x00d94f5871ca42a4, 0x025bf2d4128694c9
        .quad   0x01e7eec52c8da821, 0x03ed828fb7017d96, 0x0096858c1328c42f
        .quad   0x01c5b1c308fcb389, 0x0342b765374afe94, 0x039db677e55a4116
        .quad   0x006328edca484a13, 0x01ea4562e5c61a53, 0x031d3174c43fe64e
        .quad   0x00f7c1cd1c531fb1, 0x0355d86fe1f9e7fe, 0x001ba38a3fa891cd

// 451 * G

        .quad   0x03b486713f66dfdd, 0x01d4d5d6a9da84cb, 0x02b6ada1c6cbd9cb
        .quad   0x01169142e93d5c56, 0x00de7f30d6a964fb, 0x0338a568f5bac0d1
        .quad   0x025b25853e6f9c09, 0x01e585c5b0f60d9a, 0x00e5e85395411e7f
        .quad   0x01b978b566fa4592, 0x012b2c4ac51f2023, 0x011f131e8d8832b5
        .quad   0x0368459c66b3c2c9, 0x0214ad2c4b6ed1b1, 0x0357a7bb2e2615cb
        .quad   0x00e79c8d49300b43, 0x02bf74b5b11971b6, 0x005a59b1e7da4ea1

// 453 * G

        .quad   0x0230144248ad3b53, 0x017a2de5ac7c74bc, 0x02df50b4cb82a642
        .quad   0x015ee7b01a0f7ee3, 0x032993ef4fd70b81, 0x03ed09a5e7bfb660
        .quad   0x012ad776da0f1057, 0x01576737b6ae1722, 0x01246fc12a4b88fc
        .quad   0x01c0c92d5db58759, 0x010868699c6591fc, 0x001384fa440e0dee
        .quad   0x01eaa99c57ef7f77, 0x0103487287c7a23c, 0x02283e34a1505515
        .quad   0x038e81484a55e0dc, 0x018d7e58e2203a0c, 0x012a8c026c3d8038

// 455 * G

        .quad   0x01c62e16c15f9666, 0x0097be56cdd3d353, 0x0141f5fdf60d0db5
        .quad   0x002cb0a1b19f69d9, 0x01cffcbe2decd99a, 0x037cf3a06cc9ef82
        .quad   0x0090d30cbe54ba67, 0x02e060c635dfe280, 0x010cde8f34b12922
        .quad   0x020eb913a46cf330, 0x02a086ffb68d7af2, 0x00c1aa9bb5b55dc2
        .quad   0x036a9e340963091c, 0x03592258a48682e2, 0x03548ce3056e45af
        .quad   0x02d0c76182c38daa, 0x03957b56c64b718f, 0x0119f5d0c95cbf37

// 457 * G

        .quad   0x03b27e4a4a7f7fde, 0x02d4bc2bf39ef577, 0x004cae7fe6135817
        .quad   0x005912f5b67cb9e3, 0x0106c16bdff4b717, 0x0139b0285360daeb
        .quad   0x00dd507dc5aa3fab, 0x0218f73a44f6e5da, 0x00b57a2f9e3de11d
        .quad   0x010ea049180318dc, 0x01f6054ec15c16a4, 0x0221e6b7917ac296
        .quad   0x019f1040b14834ca, 0x01857b80b8f478ea, 0x00563bfcf27e8619
        .quad   0x02202a8c66c76464, 0x03fa2d170f457edc, 0x009fff2be07c3a7f

// 459 * G

        .quad   0x018fc4eae20c580c, 0x016deb3f8d990a83, 0x0229f35713dd8f24
        .quad   0x02b12df63459363c, 0x0027da06b771b5c7, 0x03b453e74172b616
        .quad   0x01fc29cc26fafa26, 0x0157e35c8d247c04, 0x010add3d829e6dd4
        .quad   0x038953890a180089, 0x03a20efae0d4acb9, 0x033c88928c930122
        .quad   0x01c824150182074e, 0x025b80fc5de5038d, 0x0033e2d293b92162
        .quad   0x0231ad0bfbf5419d, 0x018ce3b4a0bfd56f, 0x00a3e73da1e11273

// 461 * G

        .quad   0x029a59a029e5edb4, 0x00fa8a6f1d9be684, 0x0138c2d84018b3d1
        .quad   0x02440f31786a8493, 0x009315e59db29b10, 0x002a03eb02e3ce73
        .quad   0x006f63e6bd300088, 0x012c06aa5708ee70, 0x018f90052cd2af43
        .quad   0x018b170bb0564141, 0x01cb16a5dc5ef496, 0x009ed6e8536e88ee
        .quad   0x029e36ea9cd48408, 0x0075ba4273b081a3, 0x01a530f4878414cc
        .quad   0x03316a5f0d8d4fc6, 0x01f8662991280770, 0x001bfddd3e321402

// 463 * G

        .quad   0x005fcb7b7529db6f, 0x00cce4d385512636, 0x0258de11165aa0d5
        .quad   0x013307e5f45bb486, 0x03c8f386986c33ac, 0x01f14dbddc3d675d
        .quad   0x007494c995a4e068, 0x00c7783256428589, 0x0129f4054259663f
        .quad   0x02dc91f7fec04b2d, 0x013ac00e246ed692, 0x02cadb1ba2132da4
        .quad   0x014550764754cda8, 0x01b977e62f7c83d7, 0x036ff2b3cc824404
        .quad   0x026960a7f1fd3164, 0x037c5b4b5a6cbf38, 0x004e7c6f332f7514

// 465 * G

        .quad   0x01a2076c3f7c289d, 0x02b497bd6c960b81, 0x0346b58e1e42bcb8
        .quad   0x0048cd6049679281, 0x027377b29cc20a1d, 0x026f76dbbf7fbafa
        .quad   0x01db454027522b77, 0x000b6eff29b8cdcd, 0x01f1e214c27cec83
        .quad   0x03b42f401df5c6c0, 0x01f7fe8fddd70c78, 0x00c31455e9289647
        .quad   0x039d64c2184de7ea, 0x03119db83b94d639, 0x01eb8c8066971f34
        .quad   0x01a26f4ea83811cc, 0x014143e7e113b1b1, 0x004eafdf402a2816

// 467 * G

        .quad   0x02061b6c08e8692f, 0x01253e1862e0a7f0, 0x015ffa92d72ff70b
        .quad   0x0046498136baf655, 0x01c55e5ccd48f483, 0x01d22bc2d8e28b29
        .quad   0x00c91ef117106d59, 0x03b694a90a2e33c7, 0x01f3d3e9f344a5d0
        .quad   0x00cc373cde91cd6e, 0x00c0aa3bb528a36f, 0x0382e7399c52873a
        .quad   0x024175224b23e441, 0x022920dff202a7f2, 0x02cb87e2ccb10580
        .quad   0x020c9dae2072a535, 0x03c4615d53044d62, 0x00eeed8550453582

// 469 * G

        .quad   0x026e2995afa2103c, 0x013407a2c2be509f, 0x0385566d122bf4a3
        .quad   0x036206a9778530e7, 0x0027d8ef366d6d89, 0x025440ce3eebcfaf
        .quad   0x0271ac0f29d09621, 0x015e87bc90c9d17e, 0x010346d5d5172b3f
        .quad   0x0050a9a368387907, 0x0126ee15c22df346, 0x0372fd6285c79039
        .quad   0x0268e1f1955790fc, 0x027306c65943d58e, 0x03cbf26cb51a623a
        .quad   0x0255e74890ac6967, 0x003f504ed1f0076f, 0x004408538862712e

// 471 * G

        .quad   0x035b31e73b57584e, 0x00c0b4eca4540fe3, 0x025bc03d104ec969
        .quad   0x03823c16a07d3b37, 0x03c017b07601cbcc, 0x021231cb0a1bf843
        .quad   0x006dbe605f191429, 0x038f160379a41cc7, 0x0163766b3534badf
        .quad   0x003c324c6ec73fac, 0x035f0d3b9a55c36f, 0x0087bd3b081b2300
        .quad   0x03430b5b7c19c6b9, 0x01619bb24efba40c, 0x01e9f4c682bf2356
        .quad   0x028aa3052989eacc, 0x02cbc1af7c1b5f93, 0x01175af8aa41f49f

// 473 * G

        .quad   0x03aea6d3a9334bfe, 0x00321c63fdf6adc7, 0x0267270e5133ea39
        .quad   0x02cb4861c820fbe8, 0x01cdc1e3ecf22412, 0x0352229bf8c96814
        .quad   0x034b59e2386cc06b, 0x02a54aae4c7f8704, 0x01624d210c585edf
        .quad   0x00f53995f9176a8a, 0x01d8726d92c56edf, 0x016cd6622ff9d92f
        .quad   0x0393ec3f222d1a05, 0x01afec5b361e9773, 0x022036f7685e4364
        .quad   0x02700eef546d30de, 0x037a81b086229100, 0x01e3e0cf98b54372

// 475 * G

        .quad   0x00d3965f0c176294, 0x0398e1d9b809af48, 0x006558f1bc7a6b5c
        .quad   0x000af7500eb1b3ef, 0x01346733aeeb8592, 0x0131345e3abd58e9
        .quad   0x02bdbb69b6e5b05e, 0x03cdf34667f3e4cb, 0x00e4edeeca639a41
        .quad   0x0093410ebc2324c0, 0x00c9279f59ac72f1, 0x0179b5c24c41bbde
        .quad   0x01660da82067dd28, 0x015717e185af1e03, 0x010043ed88827694
        .quad   0x004e684ec75199ad, 0x01c10f577e92d260, 0x00b80176cc1cfd64

// 477 * G

        .quad   0x0295bc04ca21d49c, 0x019a108158426f67, 0x02148f09263a732f
        .quad   0x015839f8fa01508a, 0x00b883a0f0a31118, 0x007ed0156bc3b775
        .quad   0x01e32e9b85064d51, 0x00513a3368c80bd6, 0x0072eb254a32e4b9
        .quad   0x037a15dd4c279598, 0x0016766f7ea5b49a, 0x0388781be81f0edb
        .quad   0x03d1a8fbb58df802, 0x03009f103a5ffc13, 0x0192c0263e069d40
        .quad   0x0019e81bd8e93809, 0x01b14f5765220c0d, 0x004dd32d54a9cac7

// 479 * G

        .quad   0x03575ccce0ada11b, 0x00f9a44e6b522356, 0x0325802261388ea3
        .quad   0x0052e62fdaea5261, 0x0074598e1d4adfef, 0x0135e3e178328233
        .quad   0x025cee7c4234f637, 0x00059cafe62b2935, 0x015c038df74e958f
        .quad   0x03a4f34493488a83, 0x003ffd2ec0556ec5, 0x0335448bad725226
        .quad   0x019b4f9a30e26987, 0x0106ffe8ccceb1cc, 0x01cbe43e53d7f92a
        .quad   0x006d79d8a90d500b, 0x01f34762519a1b5d, 0x002641c83cf94bcb

// 481 * G

        .quad   0x022c62534809e2a7, 0x00bed2747f9a8a10, 0x0209e6644d383ffa
        .quad   0x01422a43e2a4ad6c, 0x011b8491596d42a9, 0x02b3f014c2e27288
        .quad   0x03fa22fdd8b9bd79, 0x02916cc9bffa3386, 0x002f0f2a6594b1c5
        .quad   0x026af9524d0dcdf8, 0x00712c76178810ac, 0x00521a8f36496498
        .quad   0x0383cfaa4817dbd9, 0x024912d4c7b49fb3, 0x00baffc2934edbad
        .quad   0x02749f0a6c7e3ad6, 0x01d2bfa4e7f8378e, 0x01b3decdf23aaf7b

// 483 * G

        .quad   0x00277b0dc56d643e, 0x00ce53f672503cea, 0x01915c8959fe7e3f
        .quad   0x01479c039e929174, 0x0165513aedad13ae, 0x031046464778cca5
        .quad   0x007b29b71112a398, 0x00145dac9e3ec65a, 0x00d1f05471db55b4
        .quad   0x017e7674cb684ea2, 0x01ce9fc64217ce71, 0x03a985eeabbfcd1e
        .quad   0x02db678644832a90, 0x0067121dad2bea15, 0x021d6801bf5b84df
        .quad   0x020b3c7a1867a950, 0x007da9f9974e12f0, 0x01876d72e98a43e9

// 485 * G

        .quad   0x001d1cb63f1872f6, 0x02f5d996ddb1331a, 0x027a594fd0792555
        .quad   0x03d4e9dc97d0e1db, 0x004a66554aa1e608, 0x02c83671fa13220d
        .quad   0x01b68f6b64c4637f, 0x013cefb9c72dff7a, 0x010404a2306c97f5
        .quad   0x02f55d658b2f8854, 0x0126ad0699c5b9ce, 0x00a58c8078422cd9
        .quad   0x038f687c314dfd76, 0x00c72b0bdb9907d9, 0x0351f8a0cc37e7ab
        .quad   0x02298f8b448bcc47, 0x02e369c8931984e5, 0x0196e55f20d16a92

// 487 * G

        .quad   0x031a768b01c26d6f, 0x00b21216801dcf68, 0x0026553a2a1c1107
        .quad   0x033aa63e437c5e1d, 0x03e4d94455e4b1e5, 0x003fe5cbc262f93c
        .quad   0x0249825d7008079e, 0x019a5eb0b9ae6956, 0x01c50d447c02923d
        .quad   0x0050ce78bf514755, 0x00cb2da05af340db, 0x00071608f370a27e
        .quad   0x0351ef0939e52fac, 0x028c966cc48ed9fb, 0x02400d37e5450121
        .quad   0x00d353ca223148f9, 0x03d2595e19bc42d5, 0x01dde73b2fd73e57

// 489 * G

        .quad   0x033c591aa8544ce3, 0x03ee88ea8d88e70a, 0x0293405553b8f970
        .quad   0x019a9741f8b1af8a, 0x004cbe839cfbd208, 0x00780b4c9fca3b83
        .quad   0x032257e9d6352c41, 0x00ef23406dbf368a, 0x000b9d1bc5c9d8df
        .quad   0x01359e08f8a720d1, 0x00dfdac83a317a1d, 0x03bcdd617a3ae399
        .quad   0x03daf5af54bd3aac, 0x012beb54729fb56e, 0x00da87236a72c2e8
        .quad   0x00a4e0d4e1df346b, 0x029c0bf4aabb9937, 0x004449415b64e2ea

// 491 * G

        .quad   0x0377cf559c32cb9a, 0x00eb4bf708e82701, 0x029488979bb51f68
        .quad   0x006acfaf9c282cd5, 0x01ca5cb2c6645f7b, 0x01945abe1162ffdf
        .quad   0x0324c55dfd639dd6, 0x011a138ed83c6190, 0x00143ca6966b41db
        .quad   0x009100f1272df326, 0x02fd09aa9ac06b70, 0x00f343ec74d440b1
        .quad   0x030eee689320c200, 0x014aa541b61f817d, 0x02c5552fe59177ef
        .quad   0x03ceba1e151989c0, 0x03757155f1ec52ea, 0x01bc0b8921087efe

// 493 * G

        .quad   0x002ce252356d681b, 0x0365b0c493de433b, 0x010f81e0fe8fd5ac
        .quad   0x0296a6df21f4c823, 0x02768789462c5fae, 0x00f1be08a80258b5
        .quad   0x033b18808e7eab33, 0x03b05a2dbec87238, 0x00dae9821e58393b
        .quad   0x017cd553e076076e, 0x02cb1f5a11f357b5, 0x015f7b36c4cda549
        .quad   0x01290f7135684281, 0x02276f06ee3dc935, 0x02fb625b7c76c576
        .quad   0x0079bef6bef0393f, 0x03ab9f52d81ebe15, 0x004dffc6311f497a

// 495 * G

        .quad   0x005028da965254b3, 0x022e629721a47f90, 0x006ae8a33e4cc442
        .quad   0x029a9e00ab44cb47, 0x03deba76b36a47a1, 0x03f4de1ad586cd5d
        .quad   0x0029a3743241cfc0, 0x000c81e148f07272, 0x005f6d346710c18d
        .quad   0x03c48aea162fb9d6, 0x00ccc703652bf89a, 0x01dec56e5641333b
        .quad   0x02e7e7fd68061bb7, 0x019c842b0d5f56b7, 0x03eec5ef640ac0ac
        .quad   0x03850e4b0be2b65d, 0x0342249f935dba21, 0x00225f8c56925096

// 497 * G

        .quad   0x01487917cc21f5ed, 0x03d39bbe8e2da5fe, 0x00af654aa62dbf8e
        .quad   0x00f6997b0b796b1e, 0x0088eebc2c65c0d7, 0x017f18a93383b51d
        .quad   0x028475f8e15f1540, 0x00a4ed0315c3ea7d, 0x013f997c4f536f4c
        .quad   0x0132b6a3353b62be, 0x023eafc4b7a0f808, 0x0063407897b84bde
        .quad   0x00faa87da3929569, 0x03e514c2798a2905, 0x0255d7234dedcdea
        .quad   0x01a7eeef8389ecbd, 0x008bc29759d204f9, 0x0106ee50436bccf3

// 499 * G

        .quad   0x002a494bbee4dcc8, 0x0036b3be7bb89e9d, 0x00d982821d3c0cce
        .quad   0x021279cf1b6ad0f4, 0x0102ca9259786a4e, 0x03423bdc522cb88f
        .quad   0x034497db4b32daca, 0x02a283e8f88876d2, 0x01f6aa3dea29747d
        .quad   0x018d8dcb3b95ae26, 0x01ace055e41b6add, 0x031e49b6c758bc2a
        .quad   0x02f0b91525b82464, 0x01d2499b2a825df0, 0x014e937c0f7f5c92
        .quad   0x0002982b2cb0a401, 0x00eb81e112905b2d, 0x008eacd5dcfde783

// 501 * G

        .quad   0x034036f7f5f2c11f, 0x023b0524926d4d9a, 0x00f69a14a65f35cc
        .quad   0x019cc1e6e4fad34e, 0x02556aae7ac51c54, 0x02a70d11bc527c5b
        .quad   0x03e3508d054ec7ac, 0x03fc289d865f4da5, 0x003f415d94a69997
        .quad   0x030e4f673e9d178b, 0x026525de213bbc25, 0x003f6da26d93b3de
        .quad   0x01281b227a2c4587, 0x01b6fe15565e0470, 0x0263e219c1a2fb87
        .quad   0x013fd53e58e5eaba, 0x00ec884578d92b75, 0x00d1eb806da710cc

// 503 * G

        .quad   0x0302ab423cc69bc3, 0x0242a80b43d61214, 0x012fa545244cea78
        .quad   0x006a92811b934132, 0x022d81103084246f, 0x0013fecbb3d02742
        .quad   0x033d9728c91326a0, 0x027d4e02dc8f755c, 0x011b29ce84b2bdd0
        .quad   0x02587bfb67269c14, 0x01388f004cbe928e, 0x03c958e500996c61
        .quad   0x00cda040076b2214, 0x011b73f7f4e47326, 0x02133ee61f4d0af6
        .quad   0x00db17102f5d6140, 0x03f722a5a3dabeae, 0x005a8d5c6ebd7d0f

// 505 * G

        .quad   0x024cbd652b5b1c32, 0x01a74d5b29b6077b, 0x003f7ffb1ef378e3
        .quad   0x0398bf72a851f3d8, 0x0273d0317f70801f, 0x00a46ee7be3c671a
        .quad   0x021722565d304731, 0x02a8328f38e2c802, 0x001b2702bef28a04
        .quad   0x0104dd35e3d5c3c9, 0x0319c78922019d4b, 0x0097e0565e1b1d76
        .quad   0x00b982fab22a99cb, 0x00054f69a9d35390, 0x003f43fbd53076b8
        .quad   0x03b2787f2894c4d5, 0x01617ff4838a0f7d, 0x017c60f2bbaf6e4f

// 507 * G

        .quad   0x003e0b81b76c0ee3, 0x00f86c2c0a123326, 0x014b688c83732d5d
        .quad   0x001a0e59d70b58f4, 0x018d8b6418a20ae2, 0x018addecf3f20f2a
        .quad   0x002b34d35195f4db, 0x03f09b73a663fc98, 0x00c18a0310d0c21e
        .quad   0x03e5181f428f0fca, 0x0013b0f64da61548, 0x02303ed7e75c86fa
        .quad   0x03c2d1f5f523a25b, 0x027017202f391856, 0x00e6dd4b560921ba
        .quad   0x03daa0a0c0f29845, 0x03f34854ebbce7fc, 0x0004562170c64317

// 509 * G

        .quad   0x0124606f9348973c, 0x02699320728a76c2, 0x01d4d988e92e53de
        .quad   0x0156b57a56a243f9, 0x032b3e95a86fa769, 0x014254e0c9294b19
        .quad   0x015482039796c62a, 0x023d158104b51b07, 0x005c76dac74eb02d
        .quad   0x024645477f4d7140, 0x025087d942750f3a, 0x00b305491a1a033e
        .quad   0x0038857cb67024a4, 0x0019222e820ae7e6, 0x0238deaf197567ad
        .quad   0x00c90a30d34f8066, 0x00dbd183a7b8bb7e, 0x01b93e26f3849397

// 511 * G

        .quad   0x00d7eb38b852ef59, 0x02f3b007131cc629, 0x00c4ab9324b20228
        .quad   0x00b3386b38ebcf87, 0x03363ec62295f098, 0x03cdb97b1d53420f
        .quad   0x022e77a0b538fef8, 0x028383d7cf96b101, 0x015d610286b84dda
        .quad   0x03cac1401aaccc1e, 0x01552343e575dfda, 0x018dfbb78272d39b
        .quad   0x019311eae770efe4, 0x02b4a664c38348b1, 0x032e91d0e56a4984
        .quad   0x0022ee6587ed38a7, 0x02f883afbca96074, 0x016729e42a852a70
