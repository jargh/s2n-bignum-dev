// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Jacobian form scalar multiplication for P-384
// Input scalar[6], point[18]; output res[18]
//
// extern void p384_jscalarmul
//   (uint64_t res[static 18],
//    const uint64_t scalar[static 6],
//    const uint64_t point[static 18]);
//
// Input and output points are assumed to be in Jacobian form, with each
// point argument a triple (x,y,z) representing the affine point (x/z^2,y/z^3)
// when z is nonzero or the point at infinity (group identity) if z = 0.
// The coordinates are in the usual (non-Montgomery) form; the Montgomery-
// domain analog is p384_montjscalarmul.
//
// Given scalar = n and point = P, assumed to be on the NIST elliptic
// curve P-384, returns a representation of n * P. If the result is the
// point at infinity (either because the input point was or because the
// scalar was a multiple of n_384) then the output is guaranteed to
// represent the point at infinity, i.e. to have its z coordinate zero.
//
// The method uses signed odd 6-bit windows and tangent coordinates:
//
//  - The scalar is reduced to k = n MOD n_384. K is the odd one of k and
//    n_384 - k, except that K = n_384 + z when the other one is an even
//    z < 256 (this avoids the one scalar for which the last addition
//    would add two equal points). The result is negated at the end when
//    [k]P = -[K]P. Then K = sum_i d_i * 64^i (i = 0..63) with odd digits
//    d_i = 2 * h_i - 63 in [-63,63], h_i the 6-bit digits of
//    u = (K - 1) / 2 + 2^383; the top digit d_63 is positive.
//
//  - The table holds the 32 points P, 3P, ..., 63P as (X,2Y) at one
//    common scale F: X = x * F^2 and 2Y = 2 * y * F^3 for the affine
//    (x,y) of the point, so they are affine points of a curve isomorphic
//    to P-384. It is computed by doublings and additions over common
//    denominators (217 multiplications and squarings), with F the product
//    of the denominators and z, so no field inversion is needed.
//
//  - The accumulator is in tangent coordinates (X,N,Z,L,G): the Jacobian
//    point (X/(F*Z)^2, N/(2*(F*Z)^3)), L = 3 * X^2 - 3 * (F*Z)^4 (the
//    numerator of the tangent slope) and G = -N^2. A doubling costs
//    4M + 4S (3M + 3S before an addition, whose L is not needed) and the
//    mixed addition of a table point, which updates L by the tangent
//    identity, 10M + 3S. Each doubling and each addition negates the
//    point, which the signs of the table entries absorb: after window i
//    the accumulator holds (-1)^(63-i) * sum_{j>=i} d_j * 64^(j-i) * P.
//
//  - Every field operation is a call of a local routine: byte-identical
//    copies of bignum_mul_p384, bignum_sqr_p384, bignum_add_p384,
//    bignum_sub_p384, bignum_neg_p384, bignum_half_p384,
//    bignum_triple_p384 and bignum_optneg_p384, and fused routines that
//    compute a*b + c*d, a*b + c^2, a^2 + 2*b*c, a^2 + 2*s and -a^2 with a
//    single reduction (two 3-word folds), and a + b without the final
//    reduction.
//
//  - The 64 table lookups are done in two batches of 32 (digits 32..63
//    before the main loop, digits 0..31 after window 32): the table is
//    stored as byte planes (byte b of the 32 entries in 32 consecutive
//    bytes), so one AVX2 pass of shuffles (vpshufb) selects, for each of
//    the 96 byte positions, the bytes of the 32 entries needed, and byte
//    transpositions give the entries. All lookups read the whole table,
//    and the code has no data-dependent branches or memory addresses.
//
// No addition is exceptional: before the last one the two multiples of P
// added are an even multiple and an odd digit, too small to be congruent
// mod n_384, and the last one adds equal points only for K = n_384 - 102,
// which the choice of K excludes; it adds opposite points exactly when
// K = n_384 (k = 0), giving z = 0 as it should.
//
// This version uses the BMI2 and ADX instruction set extensions (MULX,
// ADCX and ADOX), like bignum_mul_p384, and AVX2 for the table lookups.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar, RDX = point
// Microsoft x64 ABI:   RCX = res, RDX = scalar, R8 = point
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_jscalarmul)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_jscalarmul)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_jscalarmul)
        .text
        .balign 64

// The stack frame of the main code: the result and point pointers, the
// sign mask, u, the 64 digit bytes, the scale F, the accumulator state
// (X, N, Z, L, G), the table (later the 32 entries looked up for a batch,
// entry i at A + 96 * i, X then 2Y at + 48) and the table temporaries
// (later the byte planes, plane b at B + 32 * b). The offsets are written
// as numerals since the AWS-LC FIPS delocator rejects nested expressions.
#define RES 0
#define PTR 8
#define NEGM 16
#define U 24
#define DIG 72
#define FSCALE 136
#define STATE 192
#define TABA 448
#define TABB 3520

#define NSPACE 6600

S2N_BN_SYMBOL(p384_jscalarmul):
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
        CFI_CALL(Lp384_jscalarmul_standard)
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

S2N_BN_SIZE_DIRECTIVE(p384_jscalarmul)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_standard)

Lp384_jscalarmul_standard:
        CFI_START
#endif

// Real start of the standard ABI code.

        CFI_PUSH(%r15)
        CFI_PUSH(%r14)
        CFI_PUSH(%r13)
        CFI_PUSH(%r12)
        CFI_PUSH(%rbp)
        CFI_PUSH(%rbx)

        CFI_DEC_RSP(NSPACE)

// Preserve the res and point input arguments

        movq    %rdi, RES(%rsp)
        movq    %rdx, PTR(%rsp)

// Load the scalar and reduce it mod n_384 by one conditional subtraction
// (any 384-bit number is below 2 * n_384): k = n - n_384 unless that
// borrows

        movq    (%rsi), %r8
        movq    8(%rsi), %r9
        movq    16(%rsi), %r10
        movq    24(%rsi), %r11
        movq    32(%rsi), %r12
        movq    40(%rsi), %r13
        movq    %r8, %rbx
        movq    %r9, %rcx
        movq    %r10, %rdx
        movq    %r11, %rbp
        movq    %r12, %rdi
        movq    %r13, %rax
        movq    $0xecec196accc52973, %r14
        subq    %r14, %rbx
        movq    $0x581a0db248b0a77a, %r14
        sbbq    %r14, %rcx
        movq    $0xc7634d81f4372ddf, %r14
        sbbq    %r14, %rdx
        sbbq    $-1, %rbp
        sbbq    $-1, %rdi
        sbbq    $-1, %rax
        cmovncq %rbx, %r8
        cmovncq %rcx, %r9
        cmovncq %rdx, %r10
        cmovncq %rbp, %r11
        cmovncq %rdi, %r12
        cmovncq %rax, %r13

// The other candidate n_384 - k; if k is even, swap: then K = k or
// n_384 - k is odd, the other one is even, and NEGM = -1 iff k was even

        movq    $0xecec196accc52973, %rbx
        movq    $0x581a0db248b0a77a, %rcx
        movq    $0xc7634d81f4372ddf, %rdx
        movq    $-1, %rbp
        movq    $-1, %rdi
        movq    $-1, %rax
        subq    %r8, %rbx
        sbbq    %r9, %rcx
        sbbq    %r10, %rdx
        sbbq    %r11, %rbp
        sbbq    %r12, %rdi
        sbbq    %r13, %rax
        movl    %r8d, %r14d
        andl    $1, %r14d
        subq    $1, %r14
        movq    %r14, NEGM(%rsp)
        movq    %r8, %r15
        cmovcq  %rbx, %r8
        cmovcq  %r15, %rbx
        movq    %r9, %r15
        cmovcq  %rcx, %r9
        cmovcq  %r15, %rcx
        movq    %r10, %r15
        cmovcq  %rdx, %r10
        cmovcq  %r15, %rdx
        movq    %r11, %r15
        cmovcq  %rbp, %r11
        cmovcq  %r15, %rbp
        movq    %r12, %r15
        cmovcq  %rdi, %r12
        cmovcq  %r15, %rdi
        movq    %r13, %r15
        cmovcq  %rax, %r13
        cmovcq  %r15, %rax

// If the other one is below 256, K = n_384 + other instead (K is then
// above n_384 and [K]P = -[k]P or [k]P as before, so NEGM is flipped)

        movq    %rbx, %r14
        shrq    $8, %r14
        orq     %rcx, %r14
        orq     %rdx, %r14
        orq     %rbp, %r14
        orq     %rdi, %r14
        orq     %rax, %r14
        movq    $0xecec196accc52973, %r15
        addq    %rbx, %r15
        cmpq    $1, %r14
        cmovcq  %r15, %r8
        movq    $0x581a0db248b0a77a, %r15
        cmovcq  %r15, %r9
        movq    $0xc7634d81f4372ddf, %r15
        cmovcq  %r15, %r10
        movq    $-1, %r15
        cmovcq  %r15, %r11
        movq    $-1, %r15
        cmovcq  %r15, %r12
        movq    $-1, %r15
        cmovcq  %r15, %r13
        sbbq    %r15, %r15
        xorq    %r15, NEGM(%rsp)

// u = K DIV 2 + 2^383 (K is odd)

        shrdq   $1, %r9, %r8
        shrdq   $1, %r10, %r9
        shrdq   $1, %r11, %r10
        shrdq   $1, %r12, %r11
        shrdq   $1, %r13, %r12
        shrq    $1, %r13
        bts     $63, %r13
        movq    %r8, 24(%rsp)
        movq    %r9, 32(%rsp)
        movq    %r10, 40(%rsp)
        movq    %r11, 48(%rsp)
        movq    %r12, 56(%rsp)
        movq    %r13, 64(%rsp)

// The 64 digit bytes

        leaq    DIG(%rsp), %rdi
        leaq    U(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmul_digits)

// The table, at the scale F, from the input point

        leaq    TABA(%rsp), %rdi
        movq    PTR(%rsp), %rsi
        leaq    TABB(%rsp), %rdx
        leaq    FSCALE(%rsp), %rcx
        CFI_CALL(Lp384_jscalarmul_table)

// The byte planes of the table, then the lookups of digits 32..63

        leaq    TABB(%rsp), %rdi
        leaq    TABA(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmul_planes)
        leaq    TABA(%rsp), %rdi
        leaq    TABB(%rsp), %rsi
        leaq    104(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_select)

// The start: the entry of digit 63 (positive) with Z = 1

        leaq    STATE(%rsp), %rdi
        leaq    3424(%rsp), %rsi
        leaq    FSCALE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_start)

// Windows 62..32

        leaq    STATE(%rsp), %rdi
        leaq    TABA(%rsp), %rsi
        leaq    104(%rsp), %rdx
        movl    $31, %ecx
        CFI_CALL(Lp384_jscalarmul_windows)

// The lookups of digits 0..31, then windows 31..0

        leaq    TABA(%rsp), %rdi
        leaq    TABB(%rsp), %rsi
        leaq    DIG(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_select)
        leaq    STATE(%rsp), %rdi
        leaq    TABA(%rsp), %rsi
        leaq    DIG(%rsp), %rdx
        movl    $32, %ecx
        CFI_CALL(Lp384_jscalarmul_windows)

// The end: the output (X, Y, Z * F) with Y = N / 2, negated unless NEGM

        movq    RES(%rsp), %rdi
        leaq    STATE(%rsp), %rsi
        leaq    FSCALE(%rsp), %rdx
        movq    NEGM(%rsp), %rcx
        CFI_CALL(Lp384_jscalarmul_end)

// Restore stack and registers and return

        CFI_INC_RSP(NSPACE)
        CFI_POP(%rbx)
        CFI_POP(%rbp)
        CFI_POP(%r12)
        CFI_POP(%r13)
        CFI_POP(%r14)
        CFI_POP(%r15)
        CFI_RET

#if WINDOWS_ABI
S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p384_jscalarmul)
#endif

// ****************************************************************************
// Local routine: the 64 digit bytes. Arguments: %rdi = output (64 bytes),
// %rsi = u (6 words). Byte i, for h = (u >> 6 i) AND 63, is the table index
// (h AND 31) XOR (h < 32 ? 31 : 0) plus 128 if h < 32 (digit 2 h - 63 < 0).
// The loop keeps u >> 6 i in %r8, %r9, %r10, %r11, %rbx, %rbp.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_digits)

Lp384_jscalarmul_digits:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        movq    (%rsi), %r8
        movq    8(%rsi), %r9
        movq    16(%rsi), %r10
        movq    24(%rsi), %r11
        movq    32(%rsi), %rbx
        movq    40(%rsi), %rbp
        xorl    %esi, %esi
Lp384_jscalarmul_digits_loop:
        movl    %r8d, %eax
        andl    $63, %eax
        movl    %eax, %ecx
        shrl    $5, %ecx
        subl    $1, %ecx
        movl    %ecx, %edx
        andl    $31, %edx
        xorl    %edx, %eax
        andl    $31, %eax
        andl    $128, %ecx
        orl     %ecx, %eax
        movb     %al, (%rdi,%rsi)
        shrdq   $6, %r9, %r8
        shrdq   $6, %r10, %r9
        shrdq   $6, %r11, %r10
        shrdq   $6, %rbx, %r11
        shrdq   $6, %rbp, %rbx
        shrq    $6, %rbp
        addq    $1, %rsi
        cmpq    $64, %rsi
        jne     Lp384_jscalarmul_digits_loop
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_digits)

// ****************************************************************************
// Local routine: the table. Arguments: %rdi = the table (entry i = (2i+1)P
// at %rdi + 96 * i: X at + 0, 2Y at + 48), %rsi = the input point (x, y, z),
// %rdx = 3072 bytes of temporaries, %rcx = the scale F (6 words). With the
// input read as the affine point (x, y) of the curve with a = -3 z^4, the
// entries are the odd multiples of P at one common scale F: the doubling
// chain P, 2P, 3P (co-Z), 6P, 12P, 24P, 48P, then 5P..15P from 6P, 12P +- P,
// 3P, and 17P..63P from 24P, 48P +- 1P..15P, each level over the common
// denominator of its additions (a product of the differences of x
// coordinates, by prefix and suffix products), F the product of all the
// denominators and z.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_table)

Lp384_jscalarmul_table:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_DEC_RSP(8)
        movq    %rsi, %rbx
        movq    %rdi, %rbp
        movq    %rdx, %r12
        movq    %rcx, %r13
// The constant 2 (for u = 2 * y as a multiplication, whatever y is)
        movq    $2,  3024(%r12)
        movq    $0,  3032(%r12)
        movq    $0,  3040(%r12)
        movq    $0,  3048(%r12)
        movq    $0,  3056(%r12)
        movq    $0,  3064(%r12)
// tz2 = sqr(z)
        leaq    (%r12), %rdi
        leaq    96(%rbx), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// tu = mul(y, two)
        leaq    48(%r12), %rdi
        leaq    48(%rbx), %rsi
        leaq    3024(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tz4 = sqr(tz2)
        leaq    96(%r12), %rdi
        leaq    (%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// txx = sqr(x)
        leaq    (%r12), %rdi
        leaq    (%rbx), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// tg = sqr(tu)
        leaq    144(%r12), %rdi
        leaq    48(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// tl0 = sub(txx, tz4)
        leaq    192(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tl = triple(tl0)
        leaq    (%r12), %rdi
        leaq    192(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_triple)
// tb = mul(tg, x)
        leaq    96(%r12), %rdi
        leaq    144(%r12), %rsi
        leaq    (%rbx), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tll = sqr(tl)
        leaq    192(%r12), %rdi
        leaq    (%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// tX0 = sub(tll, tb)
        leaq    240(%r12), %rdi
        leaq    192(%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tX = sub(tX0, tb)
        leaq    192(%r12), %rdi
        leaq    240(%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tm = sub(tb, tX)
        leaq    240(%r12), %rdi
        leaq    96(%r12), %rsi
        leaq    192(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// th = sub(tX, tb)
        leaq    288(%r12), %rdi
        leaq    192(%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tlm = mul(tl, tm)
        leaq    192(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    240(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// th2 = sqr(th)
        leaq    (%r12), %rdi
        leaq    288(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// tgg = sqr(tg)
        leaq    240(%r12), %rdi
        leaq    144(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// tx1a = mul(tb, th2)
        leaq    144(%r12), %rdi
        leaq    96(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// ts = sub(tlm, tgg)
        leaq    96(%r12), %rdi
        leaq    192(%r12), %rsi
        leaq    240(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tss = sqr(ts)
        leaq    192(%r12), %rdi
        leaq    96(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// th3 = mul(th, th2)
        leaq    336(%r12), %rdi
        leaq    288(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tA0 = sub(tss, tx1a)
        leaq    (%r12), %rdi
        leaq    192(%r12), %rsi
        leaq    144(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tA1 = sub(tA0, tx1a)
        leaq    192(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    144(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tXa = sub(tA1, th3)
        leaq    (%r12), %rdi
        leaq    192(%r12), %rsi
        leaq    336(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// ts2 = add(ts, ts)
        leaq    192(%r12), %rdi
        leaq    96(%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_add)
// tda = sub(tXa, tx1a)
        leaq    384(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    144(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tn1a = mul(tgg, th3)
        leaq    432(%r12), %rdi
        leaq    240(%r12), %rsi
        leaq    336(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tsd = mul(ts2, tda)
        leaq    240(%r12), %rdi
        leaq    192(%r12), %rsi
        leaq    384(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tNa = add(tsd, tn1a)
        leaq    192(%r12), %rdi
        leaq    240(%r12), %rsi
        leaq    432(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_add)
// tea = sub(tda, th3)
        leaq    240(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    336(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tLa = dot(tda, tea, ts, tNa)
        leaq    336(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    240(%r12), %rdx
        leaq    96(%r12), %rcx
        leaq    192(%r12), %r8
        CFI_CALL(Lp384_jscalarmul_dot)
// tg0 = sqr(tNa)
        leaq    96(%r12), %rdi
        leaq    192(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// tb0 = mul(tXa, tg0)
        leaq    240(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tq0 = sqr(tLa)
        leaq    384(%r12), %rdi
        leaq    336(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// tXb0 = sub(tq0, tb0)
        leaq    480(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    240(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tX1 = sub(tXb0, tb0)
        leaq    384(%r12), %rdi
        leaq    480(%r12), %rsi
        leaq    240(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tD0 = sub(tX1, tb0)
        leaq    480(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    240(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tN1 = sqr2dot(tg0, tLa, tD0)
        leaq    240(%r12), %rdi
        leaq    96(%r12), %rsi
        leaq    336(%r12), %rdx
        leaq    480(%r12), %rcx
        CFI_CALL(Lp384_jscalarmul_sqr2dot)
// tL1 = dotsq(tLa, tN1, tD0)
        leaq    96(%r12), %rdi
        leaq    336(%r12), %rsi
        leaq    240(%r12), %rdx
        leaq    480(%r12), %rcx
        CFI_CALL(Lp384_jscalarmul_dotsq)
// tg1 = sqr(tN1)
        leaq    336(%r12), %rdi
        leaq    240(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// tb1 = mul(tX1, tg1)
        leaq    480(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    336(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tq1 = sqr(tL1)
        leaq    384(%r12), %rdi
        leaq    96(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// tXb1 = sub(tq1, tb1)
        leaq    528(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    480(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tX2 = sub(tXb1, tb1)
        leaq    384(%r12), %rdi
        leaq    528(%r12), %rsi
        leaq    480(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tLL1 = add(tL1, tL1)
        leaq    528(%r12), %rdi
        leaq    96(%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_add)
// tD1 = sub(tX2, tb1)
        leaq    576(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    480(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tLD1 = mul(tLL1, tD1)
        leaq    624(%r12), %rdi
        leaq    528(%r12), %rsi
        leaq    576(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tgg1 = sqr(tg1)
        leaq    528(%r12), %rdi
        leaq    336(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// tN2 = add(tLD1, tgg1)
        leaq    336(%r12), %rdi
        leaq    624(%r12), %rsi
        leaq    528(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_add)
// tL2 = dotsq(tL1, tN2, tD1)
        leaq    624(%r12), %rdi
        leaq    96(%r12), %rsi
        leaq    336(%r12), %rdx
        leaq    576(%r12), %rcx
        CFI_CALL(Lp384_jscalarmul_dotsq)
// tg2 = sqr(tN2)
        leaq    96(%r12), %rdi
        leaq    336(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// tb2 = mul(tX2, tg2)
        leaq    576(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tq2 = sqr(tL2)
        leaq    672(%r12), %rdi
        leaq    624(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// tq = mul(tNa, tN1)
        leaq    720(%r12), %rdi
        leaq    192(%r12), %rsi
        leaq    240(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tXb2 = sub(tq2, tb2)
        leaq    240(%r12), %rdi
        leaq    672(%r12), %rsi
        leaq    576(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tX3 = sub(tXb2, tb2)
        leaq    672(%r12), %rdi
        leaq    240(%r12), %rsi
        leaq    576(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tD2 = sub(tX3, tb2)
        leaq    240(%r12), %rdi
        leaq    672(%r12), %rsi
        leaq    576(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tN3 = sqr2dot(tg2, tL2, tD2)
        leaq    576(%r12), %rdi
        leaq    96(%r12), %rsi
        leaq    624(%r12), %rdx
        leaq    240(%r12), %rcx
        CFI_CALL(Lp384_jscalarmul_sqr2dot)
// tqq = sqr(tq)
        leaq    96(%r12), %rdi
        leaq    720(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// te1 = mul(tx1a, tqq)
        leaq    768(%r12), %rdi
        leaq    144(%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// te3 = mul(tXa, tqq)
        leaq    144(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tmm = mul(tN2, tN3)
        leaq    (%r12), %rdi
        leaq    336(%r12), %rsi
        leaq    576(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tH1 = sub(tb1, te1)
        leaq    816(%r12), %rdi
        leaq    480(%r12), %rsi
        leaq    768(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tH2 = sub(tX2, te1)
        leaq    864(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    768(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tH3 = sub(tX2, te3)
        leaq    912(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    144(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// taa = mul(tH1, tH3)
        leaq    960(%r12), %rdi
        leaq    816(%r12), %rsi
        leaq    912(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tvv = mul(tH2, tmm)
        leaq    1008(%r12), %rdi
        leaq    864(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tf0 = mul(taa, tvv)
        leaq    1056(%r12), %rdi
        leaq    960(%r12), %rsi
        leaq    1008(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tqqq = mul(tq, tqq)
        leaq    1104(%r12), %rdi
        leaq    720(%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tf = add(tf0, tf0)
        leaq    96(%r12), %rdi
        leaq    1056(%r12), %rsi
        leaq    1056(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_add)
// tff = sqr(tf)
        leaq    1056(%r12), %rdi
        leaq    96(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// tu1 = mul(tn1a, tqqq)
        leaq    1152(%r12), %rdi
        leaq    432(%r12), %rsi
        leaq    1104(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tfff = mul(tf, tff)
        leaq    432(%r12), %rdi
        leaq    96(%r12), %rsi
        leaq    1056(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tx1b = mul(te1, tff)
        leaq    1200(%r12), %rdi
        leaq    768(%r12), %rsi
        leaq    1056(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tn1b = mul(tu1, tfff)
        leaq    768(%r12), %rdi
        leaq    1152(%r12), %rsi
        leaq    432(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tc6 = mul(tb1, tff)
        leaq    1248(%r12), %rdi
        leaq    480(%r12), %rsi
        leaq    1056(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tl1 = mul(tH3, tvv)
        leaq    480(%r12), %rdi
        leaq    912(%r12), %rsi
        leaq    1008(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// (tx7b, tn7b, tx5b, tn5b) = conj(tgg1, tu1, tl1, tc6, tx1b, tn1b)
        leaq    1296(%r12), %rdi
        leaq    1392(%r12), %rsi
        leaq    528(%r12), %rdx
        leaq    1152(%r12), %rcx
        leaq    480(%r12), %r8
        leaq    1248(%r12), %r9
        leaq    1200(%r12), %r10
        leaq    768(%r12), %r11
        CFI_CALL(Lp384_jscalarmul_conj)
// tu3a = mul(tNa, tqqq)
        leaq    480(%r12), %rdi
        leaq    192(%r12), %rsi
        leaq    1104(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tu3 = neg(tu3a)
        leaq    192(%r12), %rdi
        leaq    480(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_neg)
// tx3b = mul(te3, tff)
        leaq    480(%r12), %rdi
        leaq    144(%r12), %rsi
        leaq    1056(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tn3b = mul(tu3, tfff)
        leaq    144(%r12), %rdi
        leaq    192(%r12), %rsi
        leaq    432(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tc12 = mul(tX2, tff)
        leaq    432(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    1056(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tl2 = mul(tmm, taa)
        leaq    384(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    960(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tl3 = mul(tH1, tvv)
        leaq    (%r12), %rdi
        leaq    816(%r12), %rsi
        leaq    1008(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tu12 = neg(tN2)
        leaq    528(%r12), %rdi
        leaq    336(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_neg)
// (tx13b, tn13b, tx11b, tn11b) = conj(tu12, tu1, tl2, tc12, tx1b, tn1b)
        leaq    1008(%r12), %rdi
        leaq    1488(%r12), %rsi
        leaq    528(%r12), %rdx
        leaq    1152(%r12), %rcx
        leaq    384(%r12), %r8
        leaq    432(%r12), %r9
        leaq    1200(%r12), %r10
        leaq    768(%r12), %r11
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx15b, tn15b, tx9b, tn9b) = conj(tu12, tu3, tl3, tc12, tx3b, tn3b)
        leaq    336(%r12), %rdi
        leaq    1104(%r12), %rsi
        leaq    528(%r12), %rdx
        leaq    192(%r12), %rcx
        leaq    (%r12), %r8
        leaq    432(%r12), %r9
        leaq    480(%r12), %r10
        leaq    144(%r12), %r11
        CFI_CALL(Lp384_jscalarmul_conj)
// tr0 = mul(tH2, taa)
        leaq    (%r12), %rdi
        leaq    864(%r12), %rsi
        leaq    960(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tg3 = sqr(tN3)
        leaq    192(%r12), %rdi
        leaq    576(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// tb3 = mul(tX3, tg3)
        leaq    432(%r12), %rdi
        leaq    672(%r12), %rsi
        leaq    192(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tr = add(tr0, tr0)
        leaq    528(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_add)
// trr = sqr(tr)
        leaq    (%r12), %rdi
        leaq    528(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// te24 = mul(tb3, trr)
        leaq    672(%r12), %rdi
        leaq    432(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tL3 = dotsq(tL2, tN3, tD2)
        leaq    816(%r12), %rdi
        leaq    624(%r12), %rsi
        leaq    576(%r12), %rdx
        leaq    240(%r12), %rcx
        CFI_CALL(Lp384_jscalarmul_dotsq)
// td0 = sub(te24, tx1b)
        leaq    240(%r12), %rdi
        leaq    672(%r12), %rsi
        leaq    1200(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// td1 = sub(te24, tx3b)
        leaq    576(%r12), %rdi
        leaq    672(%r12), %rsi
        leaq    480(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// ta1 = mul(td0, td1)
        leaq    624(%r12), %rdi
        leaq    240(%r12), %rsi
        leaq    576(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tq3 = sqr(tL3)
        leaq    864(%r12), %rdi
        leaq    816(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// td2 = sub(te24, tx5b)
        leaq    912(%r12), %rdi
        leaq    672(%r12), %rsi
        leaq    1392(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// ta2 = mul(ta1, td2)
        leaq    960(%r12), %rdi
        leaq    624(%r12), %rsi
        leaq    912(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tXb3 = sub(tq3, tb3)
        leaq    1248(%r12), %rdi
        leaq    864(%r12), %rsi
        leaq    432(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tX4 = sub(tXb3, tb3)
        leaq    864(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    432(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// te48 = mul(tX4, trr)
        leaq    1248(%r12), %rdi
        leaq    864(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// td3 = sub(te24, tx7b)
        leaq    1584(%r12), %rdi
        leaq    672(%r12), %rsi
        leaq    1296(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// ta3 = mul(ta2, td3)
        leaq    1632(%r12), %rdi
        leaq    960(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// td4 = sub(te48, tx1b)
        leaq    1680(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    1200(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// ta4 = mul(ta3, td4)
        leaq    1728(%r12), %rdi
        leaq    1632(%r12), %rsi
        leaq    1680(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// td5 = sub(te48, tx3b)
        leaq    1776(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    480(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// td10 = sub(te48, tx13b)
        leaq    1824(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    1008(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// td11 = sub(te48, tx15b)
        leaq    1872(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    336(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// ta5 = mul(ta4, td5)
        leaq    1920(%r12), %rdi
        leaq    1728(%r12), %rsi
        leaq    1776(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tbs10 = mul(td11, td10)
        leaq    1968(%r12), %rdi
        leaq    1872(%r12), %rsi
        leaq    1824(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// td6 = sub(te48, tx5b)
        leaq    2016(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    1392(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// td9 = sub(te48, tx11b)
        leaq    2064(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    1488(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// ta6 = mul(ta5, td6)
        leaq    2112(%r12), %rdi
        leaq    1920(%r12), %rsi
        leaq    2016(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tbs9 = mul(tbs10, td9)
        leaq    2160(%r12), %rdi
        leaq    1968(%r12), %rsi
        leaq    2064(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// td7 = sub(te48, tx7b)
        leaq    2208(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    1296(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// td8 = sub(te48, tx9b)
        leaq    2256(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    1104(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// ta7 = mul(ta6, td7)
        leaq    2304(%r12), %rdi
        leaq    2112(%r12), %rsi
        leaq    2208(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tbs8 = mul(tbs9, td8)
        leaq    2352(%r12), %rdi
        leaq    2160(%r12), %rsi
        leaq    2256(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// ta8 = mul(ta7, td8)
        leaq    2400(%r12), %rdi
        leaq    2304(%r12), %rsi
        leaq    2256(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tbs7 = mul(tbs8, td7)
        leaq    2256(%r12), %rdi
        leaq    2352(%r12), %rsi
        leaq    2208(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// ta9 = mul(ta8, td9)
        leaq    2208(%r12), %rdi
        leaq    2400(%r12), %rsi
        leaq    2064(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tbs6 = mul(tbs7, td6)
        leaq    2064(%r12), %rdi
        leaq    2256(%r12), %rsi
        leaq    2016(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// ta10 = mul(ta9, td10)
        leaq    2016(%r12), %rdi
        leaq    2208(%r12), %rsi
        leaq    1824(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tbs5 = mul(tbs6, td5)
        leaq    1824(%r12), %rdi
        leaq    2064(%r12), %rsi
        leaq    1776(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// ta11 = mul(ta10, td11)
        leaq    1776(%r12), %rdi
        leaq    2016(%r12), %rsi
        leaq    1872(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tbs4 = mul(tbs5, td4)
        leaq    2448(%r12), %rdi
        leaq    1824(%r12), %rsi
        leaq    1680(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tg3f = add(ta11, ta11)
        leaq    1680(%r12), %rdi
        leaq    1776(%r12), %rsi
        leaq    1776(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_add)
// tbs3 = mul(tbs4, td3)
        leaq    1776(%r12), %rdi
        leaq    2448(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tg3ff = sqr(tg3f)
        leaq    1584(%r12), %rdi
        leaq    1680(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// tLL3 = add(tL3, tL3)
        leaq    2496(%r12), %rdi
        leaq    816(%r12), %rsi
        leaq    816(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_add)
// tD3 = sub(tX4, tb3)
        leaq    816(%r12), %rdi
        leaq    864(%r12), %rsi
        leaq    432(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// tLD3 = mul(tLL3, tD3)
        leaq    432(%r12), %rdi
        leaq    2496(%r12), %rsi
        leaq    816(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tgg3 = sqr(tg3)
        leaq    816(%r12), %rdi
        leaq    192(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// trrr = mul(tr, trr)
        leaq    192(%r12), %rdi
        leaq    528(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tg3fff = mul(tg3f, tg3ff)
        leaq    (%r12), %rdi
        leaq    1680(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tbs2 = mul(tbs3, td2)
        leaq    528(%r12), %rdi
        leaq    1776(%r12), %rsi
        leaq    912(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tN4 = add(tLD3, tgg3)
        leaq    864(%r12), %rdi
        leaq    432(%r12), %rsi
        leaq    816(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_add)
// tu48a = mul(tN4, trrr)
        leaq    432(%r12), %rdi
        leaq    864(%r12), %rsi
        leaq    192(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tu24 = mul(tgg3, trrr)
        leaq    864(%r12), %rdi
        leaq    816(%r12), %rsi
        leaq    192(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tc24 = mul(te24, tg3ff)
        leaq    192(%r12), %rdi
        leaq    672(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tc48 = mul(te48, tg3ff)
        leaq    672(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tx1 = mul(tx1b, tg3ff)
        leaq    (%rbp), %rdi
        leaq    1200(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tn1 = mul(tn1b, tg3fff)
        leaq    48(%rbp), %rdi
        leaq    768(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tx3 = mul(tx3b, tg3ff)
        leaq    96(%rbp), %rdi
        leaq    480(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tn3 = mul(tn3b, tg3fff)
        leaq    144(%rbp), %rdi
        leaq    144(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tx5 = mul(tx5b, tg3ff)
        leaq    192(%rbp), %rdi
        leaq    1392(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tn5 = mul(tn5b, tg3fff)
        leaq    240(%rbp), %rdi
        leaq    1440(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tx7 = mul(tx7b, tg3ff)
        leaq    288(%rbp), %rdi
        leaq    1296(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tn7 = mul(tn7b, tg3fff)
        leaq    336(%rbp), %rdi
        leaq    1344(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tx9 = mul(tx9b, tg3ff)
        leaq    384(%rbp), %rdi
        leaq    1104(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tn9 = mul(tn9b, tg3fff)
        leaq    432(%rbp), %rdi
        leaq    1152(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tx11 = mul(tx11b, tg3ff)
        leaq    480(%rbp), %rdi
        leaq    1488(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tn11 = mul(tn11b, tg3fff)
        leaq    528(%rbp), %rdi
        leaq    1536(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tx13 = mul(tx13b, tg3ff)
        leaq    576(%rbp), %rdi
        leaq    1008(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tn13 = mul(tn13b, tg3fff)
        leaq    624(%rbp), %rdi
        leaq    1056(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tx15 = mul(tx15b, tg3ff)
        leaq    672(%rbp), %rdi
        leaq    336(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tn15 = mul(tn15b, tg3fff)
        leaq    720(%rbp), %rdi
        leaq    384(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tk10 = mul(ta9, td11)
        leaq    (%r12), %rdi
        leaq    2208(%r12), %rsi
        leaq    1872(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tk9 = mul(ta8, tbs10)
        leaq    336(%r12), %rdi
        leaq    2400(%r12), %rsi
        leaq    1968(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tk8 = mul(ta7, tbs9)
        leaq    480(%r12), %rdi
        leaq    2304(%r12), %rsi
        leaq    2160(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tk7 = mul(ta6, tbs8)
        leaq    816(%r12), %rdi
        leaq    2112(%r12), %rsi
        leaq    2352(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tk6 = mul(ta5, tbs7)
        leaq    912(%r12), %rdi
        leaq    1920(%r12), %rsi
        leaq    2256(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tk5 = mul(ta4, tbs6)
        leaq    1008(%r12), %rdi
        leaq    1728(%r12), %rsi
        leaq    2064(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tk4 = mul(ta3, tbs5)
        leaq    1104(%r12), %rdi
        leaq    1632(%r12), %rsi
        leaq    1824(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tk3 = mul(ta2, tbs4)
        leaq    1200(%r12), %rdi
        leaq    960(%r12), %rsi
        leaq    2448(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tk2 = mul(ta1, tbs3)
        leaq    960(%r12), %rdi
        leaq    624(%r12), %rsi
        leaq    1776(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tk1 = mul(td0, tbs2)
        leaq    624(%r12), %rdi
        leaq    240(%r12), %rsi
        leaq    528(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tbs1 = mul(tbs2, td1)
        leaq    240(%r12), %rdi
        leaq    528(%r12), %rsi
        leaq    576(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tu48 = neg(tu48a)
        leaq    528(%r12), %rdi
        leaq    432(%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_neg)
// (tx63, tn63, tx33, tn33) = conj(tu48, tn15b, ta10, tc48, tx15, tn15)
        leaq    2976(%rbp), %rdi
        leaq    1536(%rbp), %rsi
        leaq    528(%r12), %rdx
        leaq    384(%r12), %rcx
        leaq    2016(%r12), %r8
        leaq    672(%r12), %r9
        leaq    672(%rbp), %r10
        leaq    720(%rbp), %r11
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx61, tn61, tx35, tn35) = conj(tu48, tn13b, tk10, tc48, tx13, tn13)
        leaq    2880(%rbp), %rdi
        leaq    1632(%rbp), %rsi
        leaq    528(%r12), %rdx
        leaq    1056(%r12), %rcx
        leaq    (%r12), %r8
        leaq    672(%r12), %r9
        leaq    576(%rbp), %r10
        leaq    624(%rbp), %r11
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx59, tn59, tx37, tn37) = conj(tu48, tn11b, tk9, tc48, tx11, tn11)
        leaq    2784(%rbp), %rdi
        leaq    1728(%rbp), %rsi
        leaq    528(%r12), %rdx
        leaq    1536(%r12), %rcx
        leaq    336(%r12), %r8
        leaq    672(%r12), %r9
        leaq    480(%rbp), %r10
        leaq    528(%rbp), %r11
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx57, tn57, tx39, tn39) = conj(tu48, tn9b, tk8, tc48, tx9, tn9)
        leaq    2688(%rbp), %rdi
        leaq    1824(%rbp), %rsi
        leaq    528(%r12), %rdx
        leaq    1152(%r12), %rcx
        leaq    480(%r12), %r8
        leaq    672(%r12), %r9
        leaq    384(%rbp), %r10
        leaq    432(%rbp), %r11
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx55, tn55, tx41, tn41) = conj(tu48, tn7b, tk7, tc48, tx7, tn7)
        leaq    2592(%rbp), %rdi
        leaq    1920(%rbp), %rsi
        leaq    528(%r12), %rdx
        leaq    1344(%r12), %rcx
        leaq    816(%r12), %r8
        leaq    672(%r12), %r9
        leaq    288(%rbp), %r10
        leaq    336(%rbp), %r11
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx53, tn53, tx43, tn43) = conj(tu48, tn5b, tk6, tc48, tx5, tn5)
        leaq    2496(%rbp), %rdi
        leaq    2016(%rbp), %rsi
        leaq    528(%r12), %rdx
        leaq    1440(%r12), %rcx
        leaq    912(%r12), %r8
        leaq    672(%r12), %r9
        leaq    192(%rbp), %r10
        leaq    240(%rbp), %r11
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx51, tn51, tx45, tn45) = conj(tu48, tn3b, tk5, tc48, tx3, tn3)
        leaq    2400(%rbp), %rdi
        leaq    2112(%rbp), %rsi
        leaq    528(%r12), %rdx
        leaq    144(%r12), %rcx
        leaq    1008(%r12), %r8
        leaq    672(%r12), %r9
        leaq    96(%rbp), %r10
        leaq    144(%rbp), %r11
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx49, tn49, tx47, tn47) = conj(tu48, tn1b, tk4, tc48, tx1, tn1)
        leaq    2304(%rbp), %rdi
        leaq    2208(%rbp), %rsi
        leaq    528(%r12), %rdx
        leaq    768(%r12), %rcx
        leaq    1104(%r12), %r8
        leaq    672(%r12), %r9
        leaq    (%rbp), %r10
        leaq    48(%rbp), %r11
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx31, tn31, tx17, tn17) = conj(tu24, tn7b, tk3, tc24, tx7, tn7)
        leaq    1440(%rbp), %rdi
        leaq    768(%rbp), %rsi
        leaq    864(%r12), %rdx
        leaq    1344(%r12), %rcx
        leaq    1200(%r12), %r8
        leaq    192(%r12), %r9
        leaq    288(%rbp), %r10
        leaq    336(%rbp), %r11
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx29, tn29, tx19, tn19) = conj(tu24, tn5b, tk2, tc24, tx5, tn5)
        leaq    1344(%rbp), %rdi
        leaq    864(%rbp), %rsi
        leaq    864(%r12), %rdx
        leaq    1440(%r12), %rcx
        leaq    960(%r12), %r8
        leaq    192(%r12), %r9
        leaq    192(%rbp), %r10
        leaq    240(%rbp), %r11
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx27, tn27, tx21, tn21) = conj(tu24, tn3b, tk1, tc24, tx3, tn3)
        leaq    1248(%rbp), %rdi
        leaq    960(%rbp), %rsi
        leaq    864(%r12), %rdx
        leaq    144(%r12), %rcx
        leaq    624(%r12), %r8
        leaq    192(%r12), %r9
        leaq    96(%rbp), %r10
        leaq    144(%rbp), %r11
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx25, tn25, tx23, tn23) = conj(tu24, tn1b, tbs1, tc24, tx1, tn1)
        leaq    1152(%rbp), %rdi
        leaq    1056(%rbp), %rsi
        leaq    864(%r12), %rdx
        leaq    768(%r12), %rcx
        leaq    240(%r12), %r8
        leaq    192(%r12), %r9
        leaq    (%rbp), %r10
        leaq    48(%rbp), %r11
        CFI_CALL(Lp384_jscalarmul_conj)
// tF1 = mul(tu, th)
        leaq    (%r12), %rdi
        leaq    48(%r12), %rsi
        leaq    288(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tF2 = mul(tF1, tq)
        leaq    48(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    720(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tF3 = mul(tF2, tf)
        leaq    (%r12), %rdi
        leaq    48(%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tF4 = mul(tF3, tg3f)
        leaq    48(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    1680(%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// tF = mul(tF4, z)
        leaq    (%r13), %rdi
        leaq    48(%r12), %rsi
        leaq    96(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
        CFI_INC_RSP(8)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_table)

// ****************************************************************************
// Local routine: a conjugate pair C + Q, C - Q over one denominator.
// Arguments: %rdi = output C + Q (x, then 2y at + 48), %rsi = output C - Q,
// %rdx = u, %rcx = v (2y of C and of Q at the old scale), %r8 = l (the factor
// of the new scale over the old one divided by twice the difference of the
// x coordinates at the old scale), %r9 = xc, %r10 = xq (x of C and of Q at
// the new scale), %r11 = nq (2y of Q at the new scale). With t = xc + xq:
// s = (u -+ v) l, X = s^2 - t, N = 2 s (xq - X) -+ nq.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_conj)

Lp384_jscalarmul_conj:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(216)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
        movq    %rcx, %r13
        movq    %r8, %r14
        movq    %r9, %r15
        movq    %r10, (%rsp)
        movq    %r11, 8(%rsp)
// ct = add(cxc, cxq)
        leaq    16(%rsp), %rdi
        leaq    (%r15), %rsi
        movq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_add)
// cs0 = sub(cu, cv)
        leaq    64(%rsp), %rdi
        leaq    (%r12), %rsi
        leaq    (%r13), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// cs1 = mul(cs0, ck)
        leaq    112(%rsp), %rdi
        leaq    64(%rsp), %rsi
        leaq    (%r14), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// cq1 = sqr(cs1)
        leaq    64(%rsp), %rdi
        leaq    112(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// cx1 = sub(cq1, ct)
        leaq    (%rbx), %rdi
        leaq    64(%rsp), %rsi
        leaq    16(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// cd1 = sub(cxq, cx1)
        leaq    64(%rsp), %rdi
        movq    (%rsp), %rsi
        leaq    (%rbx), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// ce1 = add(cs1, cs1)
        leaq    160(%rsp), %rdi
        leaq    112(%rsp), %rsi
        leaq    112(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_add)
// cm1 = mul(ce1, cd1)
        leaq    112(%rsp), %rdi
        leaq    160(%rsp), %rsi
        leaq    64(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// cn1 = sub(cm1, cnq)
        leaq    48(%rbx), %rdi
        leaq    112(%rsp), %rsi
        movq    8(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// cw0 = add(cu, cv)
        leaq    64(%rsp), %rdi
        leaq    (%r12), %rsi
        leaq    (%r13), %rdx
        CFI_CALL(Lp384_jscalarmul_add)
// cs2 = mul(cw0, ck)
        leaq    112(%rsp), %rdi
        leaq    64(%rsp), %rsi
        leaq    (%r14), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// cq2 = sqr(cs2)
        leaq    64(%rsp), %rdi
        leaq    112(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// cx2 = sub(cq2, ct)
        leaq    (%rbp), %rdi
        leaq    64(%rsp), %rsi
        leaq    16(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// cd2 = sub(cxq, cx2)
        leaq    16(%rsp), %rdi
        movq    (%rsp), %rsi
        leaq    (%rbp), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// ce2 = add(cs2, cs2)
        leaq    64(%rsp), %rdi
        leaq    112(%rsp), %rsi
        leaq    112(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_add)
// cm2 = mul(ce2, cd2)
        leaq    112(%rsp), %rdi
        leaq    64(%rsp), %rsi
        leaq    16(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// cn2 = add(cm2, cnq)
        leaq    48(%rbp), %rdi
        leaq    112(%rsp), %rsi
        movq    8(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_add)
        CFI_INC_RSP(216)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_conj)

// ****************************************************************************
// Local routine: the byte planes of the table. Arguments: %rdi = output
// (plane b, byte b of the 32 entries, at %rdi + 32 * b, b = 0..95), %rsi =
// the table (32 entries of 96 bytes). Six transpositions of blocks of 16
// bytes of the 32 entries (entries 0..15 in the low halves, 16..31 in the
// high halves).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_planes)

Lp384_jscalarmul_planes:
        CFI_START
        CFI_DEC_RSP(8)
        CFI_CALL(Lp384_jscalarmul_transposeP)
        addq    $16, %rsi
        addq    $512, %rdi
        CFI_CALL(Lp384_jscalarmul_transposeP)
        addq    $16, %rsi
        addq    $512, %rdi
        CFI_CALL(Lp384_jscalarmul_transposeP)
        addq    $16, %rsi
        addq    $512, %rdi
        CFI_CALL(Lp384_jscalarmul_transposeP)
        addq    $16, %rsi
        addq    $512, %rdi
        CFI_CALL(Lp384_jscalarmul_transposeP)
        addq    $16, %rsi
        addq    $512, %rdi
        CFI_CALL(Lp384_jscalarmul_transposeP)
        vzeroupper
        CFI_INC_RSP(8)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_planes)

// ****************************************************************************
// Local routine: byte transposition for the planes. Arguments: %rsi = 16
// rows of two 16-byte halves (row r at %rsi + 96 * r and %rsi + 96 * r +
// 1536), %rdi = output (column w, 32 bytes, at %rdi + 32 * w). In each
// half: 4 x 4 dword transposes of each group of four rows, a fixed byte
// shuffle within each dword quadruple, and 4 x 4 dword transposes again
// (C4A's transposition). Modifies %rax, %ymm0-ymm5, %ymm15 and its frame.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_transposeP)

Lp384_jscalarmul_transposeP:
        CFI_START
        CFI_DEC_RSP(520)
        movq    $0x0d0905010c080400, %rax
        vmovq   %rax, %xmm15
        movq    $0x0f0b07030e0a0602, %rax
        vpinsrq $1, %rax, %xmm15, %xmm15
        vinserti128 $1, %xmm15, %ymm15, %ymm15
        vmovdqu (%rsi), %xmm0
        vinserti128 $1, 1536(%rsi), %ymm0, %ymm0
        vmovdqu 96(%rsi), %xmm1
        vinserti128 $1, 1632(%rsi), %ymm1, %ymm1
        vmovdqu 192(%rsi), %xmm2
        vinserti128 $1, 1728(%rsi), %ymm2, %ymm2
        vmovdqu 288(%rsi), %xmm3
        vinserti128 $1, 1824(%rsi), %ymm3, %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vpshufb %ymm15, %ymm0, %ymm0
        vmovdqu %ymm0, (%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 32(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 64(%rsp)
        vpshufb %ymm15, %ymm3, %ymm3
        vmovdqu %ymm3, 96(%rsp)
        vmovdqu 384(%rsi), %xmm0
        vinserti128 $1, 1920(%rsi), %ymm0, %ymm0
        vmovdqu 480(%rsi), %xmm1
        vinserti128 $1, 2016(%rsi), %ymm1, %ymm1
        vmovdqu 576(%rsi), %xmm2
        vinserti128 $1, 2112(%rsi), %ymm2, %ymm2
        vmovdqu 672(%rsi), %xmm3
        vinserti128 $1, 2208(%rsi), %ymm3, %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vpshufb %ymm15, %ymm0, %ymm0
        vmovdqu %ymm0, 128(%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 160(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 192(%rsp)
        vpshufb %ymm15, %ymm3, %ymm3
        vmovdqu %ymm3, 224(%rsp)
        vmovdqu 768(%rsi), %xmm0
        vinserti128 $1, 2304(%rsi), %ymm0, %ymm0
        vmovdqu 864(%rsi), %xmm1
        vinserti128 $1, 2400(%rsi), %ymm1, %ymm1
        vmovdqu 960(%rsi), %xmm2
        vinserti128 $1, 2496(%rsi), %ymm2, %ymm2
        vmovdqu 1056(%rsi), %xmm3
        vinserti128 $1, 2592(%rsi), %ymm3, %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vpshufb %ymm15, %ymm0, %ymm0
        vmovdqu %ymm0, 256(%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 288(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 320(%rsp)
        vpshufb %ymm15, %ymm3, %ymm3
        vmovdqu %ymm3, 352(%rsp)
        vmovdqu 1152(%rsi), %xmm0
        vinserti128 $1, 2688(%rsi), %ymm0, %ymm0
        vmovdqu 1248(%rsi), %xmm1
        vinserti128 $1, 2784(%rsi), %ymm1, %ymm1
        vmovdqu 1344(%rsi), %xmm2
        vinserti128 $1, 2880(%rsi), %ymm2, %ymm2
        vmovdqu 1440(%rsi), %xmm3
        vinserti128 $1, 2976(%rsi), %ymm3, %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vpshufb %ymm15, %ymm0, %ymm0
        vmovdqu %ymm0, 384(%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 416(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 448(%rsp)
        vpshufb %ymm15, %ymm3, %ymm3
        vmovdqu %ymm3, 480(%rsp)
        vmovdqu (%rsp), %ymm0
        vmovdqu 128(%rsp), %ymm1
        vmovdqu 256(%rsp), %ymm2
        vmovdqu 384(%rsp), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vmovdqu %ymm0, (%rdi)
        vmovdqu %ymm1, 32(%rdi)
        vmovdqu %ymm2, 64(%rdi)
        vmovdqu %ymm3, 96(%rdi)
        vmovdqu 32(%rsp), %ymm0
        vmovdqu 160(%rsp), %ymm1
        vmovdqu 288(%rsp), %ymm2
        vmovdqu 416(%rsp), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vmovdqu %ymm0, 128(%rdi)
        vmovdqu %ymm1, 160(%rdi)
        vmovdqu %ymm2, 192(%rdi)
        vmovdqu %ymm3, 224(%rdi)
        vmovdqu 64(%rsp), %ymm0
        vmovdqu 192(%rsp), %ymm1
        vmovdqu 320(%rsp), %ymm2
        vmovdqu 448(%rsp), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vmovdqu %ymm0, 256(%rdi)
        vmovdqu %ymm1, 288(%rdi)
        vmovdqu %ymm2, 320(%rdi)
        vmovdqu %ymm3, 352(%rdi)
        vmovdqu 96(%rsp), %ymm0
        vmovdqu 224(%rsp), %ymm1
        vmovdqu 352(%rsp), %ymm2
        vmovdqu 480(%rsp), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vmovdqu %ymm0, 384(%rdi)
        vmovdqu %ymm1, 416(%rdi)
        vmovdqu %ymm2, 448(%rdi)
        vmovdqu %ymm3, 480(%rdi)
        CFI_INC_RSP(520)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_transposeP)

// ****************************************************************************
// Local routine: 32 lookups. Arguments: %rdi = output (the entry of digit j
// at %rdi + 96 * j), %rsi = the byte planes, %rdx = the 32 digit bytes (index
// in bits 0..4). Six blocks of 16 planes (unrolled): the selected bytes
// (selrows), then a transposition (transposeS) to bytes 16 k .. 16 k + 15 of
// the entries.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_select)

Lp384_jscalarmul_select:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_DEC_RSP(520)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
// The controls: %ymm8 for digits 0..15, %ymm9 for digits 16..31
        movl    $0x1f1f1f1f, %eax
        vmovd   %eax, %xmm10
        vpbroadcastd %xmm10, %ymm10
        movl    $0x10101010, %eax
        vmovd   %eax, %xmm11
        vpbroadcastd %xmm11, %xmm11
        vpxor   %xmm12, %xmm12, %xmm12
        vinserti128 $1, %xmm11, %ymm12, %ymm11
        movl    $0x70707070, %eax
        vmovd   %eax, %xmm12
        vpbroadcastd %xmm12, %ymm12
        vmovdqu (%rdx), %xmm8
        vinserti128 $1, %xmm8, %ymm8, %ymm8
        vpand   %ymm10, %ymm8, %ymm8
        vpxor   %ymm11, %ymm8, %ymm8
        vpaddb  %ymm12, %ymm8, %ymm8
        vmovdqu 16(%rdx), %xmm9
        vinserti128 $1, %xmm9, %ymm9, %ymm9
        vpand   %ymm10, %ymm9, %ymm9
        vpxor   %ymm11, %ymm9, %ymm9
        vpaddb  %ymm12, %ymm9, %ymm9
// Block 0: planes 0..15, bytes 0..15 of the entries
        movq    %rsp, %rdi
        leaq    (%rbp), %rsi
        CFI_CALL(Lp384_jscalarmul_selrows)
        movq    %rsp, %rsi
        leaq    (%rbx), %rdi
        CFI_CALL(Lp384_jscalarmul_transposeS)
// Block 1: planes 16..31, bytes 16..31 of the entries
        movq    %rsp, %rdi
        leaq    512(%rbp), %rsi
        CFI_CALL(Lp384_jscalarmul_selrows)
        movq    %rsp, %rsi
        leaq    16(%rbx), %rdi
        CFI_CALL(Lp384_jscalarmul_transposeS)
// Block 2: planes 32..47, bytes 32..47 of the entries
        movq    %rsp, %rdi
        leaq    1024(%rbp), %rsi
        CFI_CALL(Lp384_jscalarmul_selrows)
        movq    %rsp, %rsi
        leaq    32(%rbx), %rdi
        CFI_CALL(Lp384_jscalarmul_transposeS)
// Block 3: planes 48..63, bytes 48..63 of the entries
        movq    %rsp, %rdi
        leaq    1536(%rbp), %rsi
        CFI_CALL(Lp384_jscalarmul_selrows)
        movq    %rsp, %rsi
        leaq    48(%rbx), %rdi
        CFI_CALL(Lp384_jscalarmul_transposeS)
// Block 4: planes 64..79, bytes 64..79 of the entries
        movq    %rsp, %rdi
        leaq    2048(%rbp), %rsi
        CFI_CALL(Lp384_jscalarmul_selrows)
        movq    %rsp, %rsi
        leaq    64(%rbx), %rdi
        CFI_CALL(Lp384_jscalarmul_transposeS)
// Block 5: planes 80..95, bytes 80..95 of the entries
        movq    %rsp, %rdi
        leaq    2560(%rbp), %rsi
        CFI_CALL(Lp384_jscalarmul_selrows)
        movq    %rsp, %rsi
        leaq    80(%rbx), %rdi
        CFI_CALL(Lp384_jscalarmul_transposeS)
        vzeroupper
        CFI_INC_RSP(520)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_select)

// ****************************************************************************
// Local routine: the selected bytes of 16 planes. Arguments: %rdi = output
// (16 rows of 32 bytes), %rsi = the 16 planes (32 bytes each), %ymm8 and %ymm9
// = the controls of digits 0..15 and 16..31: for a digit with index t,
// byte j of the low lane is (t XOR 0) + 0x70 and of the high lane (t XOR
// 16) + 0x70, so vpshufb gives byte t of the low group (entries 0..15) in
// the low lane if t < 16 and byte t - 16 of the high group in the high lane
// if t >= 16, and zero otherwise. The two lanes are combined by XOR: row
// r = [the bytes of digits 0..15 | of digits 16..31] of plane r.
// Modifies %ymm0-ymm3.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_selrows)

Lp384_jscalarmul_selrows:
        CFI_START
        vmovdqu (%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, (%rdi)
        vmovdqu 32(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 32(%rdi)
        vmovdqu 64(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 64(%rdi)
        vmovdqu 96(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 96(%rdi)
        vmovdqu 128(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 128(%rdi)
        vmovdqu 160(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 160(%rdi)
        vmovdqu 192(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 192(%rdi)
        vmovdqu 224(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 224(%rdi)
        vmovdqu 256(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 256(%rdi)
        vmovdqu 288(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 288(%rdi)
        vmovdqu 320(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 320(%rdi)
        vmovdqu 352(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 352(%rdi)
        vmovdqu 384(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 384(%rdi)
        vmovdqu 416(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 416(%rdi)
        vmovdqu 448(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 448(%rdi)
        vmovdqu 480(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 480(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_selrows)

// ****************************************************************************
// Local routine: byte transposition for the lookups. Arguments: %rsi = 16
// rows of 32 bytes (row r at %rsi + 32 * r), %rdi = output: the low half of
// column w at %rdi + 96 * w and the high half at %rdi + 96 * w + 1536. As
// for transposeP. Modifies %rax, %ymm0-ymm5, %ymm15 and its frame.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_transposeS)

Lp384_jscalarmul_transposeS:
        CFI_START
        CFI_DEC_RSP(520)
        movq    $0x0d0905010c080400, %rax
        vmovq   %rax, %xmm15
        movq    $0x0f0b07030e0a0602, %rax
        vpinsrq $1, %rax, %xmm15, %xmm15
        vinserti128 $1, %xmm15, %ymm15, %ymm15
        vmovdqu (%rsi), %ymm0
        vmovdqu 32(%rsi), %ymm1
        vmovdqu 64(%rsi), %ymm2
        vmovdqu 96(%rsi), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vpshufb %ymm15, %ymm0, %ymm0
        vmovdqu %ymm0, (%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 32(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 64(%rsp)
        vpshufb %ymm15, %ymm3, %ymm3
        vmovdqu %ymm3, 96(%rsp)
        vmovdqu 128(%rsi), %ymm0
        vmovdqu 160(%rsi), %ymm1
        vmovdqu 192(%rsi), %ymm2
        vmovdqu 224(%rsi), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vpshufb %ymm15, %ymm0, %ymm0
        vmovdqu %ymm0, 128(%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 160(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 192(%rsp)
        vpshufb %ymm15, %ymm3, %ymm3
        vmovdqu %ymm3, 224(%rsp)
        vmovdqu 256(%rsi), %ymm0
        vmovdqu 288(%rsi), %ymm1
        vmovdqu 320(%rsi), %ymm2
        vmovdqu 352(%rsi), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vpshufb %ymm15, %ymm0, %ymm0
        vmovdqu %ymm0, 256(%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 288(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 320(%rsp)
        vpshufb %ymm15, %ymm3, %ymm3
        vmovdqu %ymm3, 352(%rsp)
        vmovdqu 384(%rsi), %ymm0
        vmovdqu 416(%rsi), %ymm1
        vmovdqu 448(%rsi), %ymm2
        vmovdqu 480(%rsi), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vpshufb %ymm15, %ymm0, %ymm0
        vmovdqu %ymm0, 384(%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 416(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 448(%rsp)
        vpshufb %ymm15, %ymm3, %ymm3
        vmovdqu %ymm3, 480(%rsp)
        vmovdqu (%rsp), %ymm0
        vmovdqu 128(%rsp), %ymm1
        vmovdqu 256(%rsp), %ymm2
        vmovdqu 384(%rsp), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vmovdqu %xmm0, (%rdi)
        vextracti128 $1, %ymm0, 1536(%rdi)
        vmovdqu %xmm1, 96(%rdi)
        vextracti128 $1, %ymm1, 1632(%rdi)
        vmovdqu %xmm2, 192(%rdi)
        vextracti128 $1, %ymm2, 1728(%rdi)
        vmovdqu %xmm3, 288(%rdi)
        vextracti128 $1, %ymm3, 1824(%rdi)
        vmovdqu 32(%rsp), %ymm0
        vmovdqu 160(%rsp), %ymm1
        vmovdqu 288(%rsp), %ymm2
        vmovdqu 416(%rsp), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vmovdqu %xmm0, 384(%rdi)
        vextracti128 $1, %ymm0, 1920(%rdi)
        vmovdqu %xmm1, 480(%rdi)
        vextracti128 $1, %ymm1, 2016(%rdi)
        vmovdqu %xmm2, 576(%rdi)
        vextracti128 $1, %ymm2, 2112(%rdi)
        vmovdqu %xmm3, 672(%rdi)
        vextracti128 $1, %ymm3, 2208(%rdi)
        vmovdqu 64(%rsp), %ymm0
        vmovdqu 192(%rsp), %ymm1
        vmovdqu 320(%rsp), %ymm2
        vmovdqu 448(%rsp), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vmovdqu %xmm0, 768(%rdi)
        vextracti128 $1, %ymm0, 2304(%rdi)
        vmovdqu %xmm1, 864(%rdi)
        vextracti128 $1, %ymm1, 2400(%rdi)
        vmovdqu %xmm2, 960(%rdi)
        vextracti128 $1, %ymm2, 2496(%rdi)
        vmovdqu %xmm3, 1056(%rdi)
        vextracti128 $1, %ymm3, 2592(%rdi)
        vmovdqu 96(%rsp), %ymm0
        vmovdqu 224(%rsp), %ymm1
        vmovdqu 352(%rsp), %ymm2
        vmovdqu 480(%rsp), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vmovdqu %xmm0, 1152(%rdi)
        vextracti128 $1, %ymm0, 2688(%rdi)
        vmovdqu %xmm1, 1248(%rdi)
        vextracti128 $1, %ymm1, 2784(%rdi)
        vmovdqu %xmm2, 1344(%rdi)
        vextracti128 $1, %ymm2, 2880(%rdi)
        vmovdqu %xmm3, 1440(%rdi)
        vextracti128 $1, %ymm3, 2976(%rdi)
        CFI_INC_RSP(520)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_transposeS)

// ****************************************************************************
// Local routine: the start of the chain. Arguments: %rdi = the state
// (X, N, Z, L, G), %rsi = the entry (X, 2Y), %rdx = the scale F. X, N := the
// entry, Z := 1, L := 3 (X - F^2) (X + F^2), G := -N^2.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_start)

Lp384_jscalarmul_start:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_DEC_RSP(192)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
        movq    (%rbp), %rax
        movq    %rax, (%rbx)
        movq    8(%rbp), %rax
        movq    %rax, 8(%rbx)
        movq    16(%rbp), %rax
        movq    %rax, 16(%rbx)
        movq    24(%rbp), %rax
        movq    %rax, 24(%rbx)
        movq    32(%rbp), %rax
        movq    %rax, 32(%rbx)
        movq    40(%rbp), %rax
        movq    %rax, 40(%rbx)
        movq    48(%rbp), %rax
        movq    %rax, 48(%rbx)
        movq    56(%rbp), %rax
        movq    %rax, 56(%rbx)
        movq    64(%rbp), %rax
        movq    %rax, 64(%rbx)
        movq    72(%rbp), %rax
        movq    %rax, 72(%rbx)
        movq    80(%rbp), %rax
        movq    %rax, 80(%rbx)
        movq    88(%rbp), %rax
        movq    %rax, 88(%rbx)
        movq    $1,  96(%rbx)
        movq    $0,  104(%rbx)
        movq    $0,  112(%rbx)
        movq    $0,  120(%rbx)
        movq    $0,  128(%rbx)
        movq    $0,  136(%rbx)
// ssf = sqr(Fs)
        leaq    (%rsp), %rdi
        leaq    (%r12), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// ssa = sub(xe, ssf)
        leaq    48(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// ssb = add(xe, ssf)
        leaq    96(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_add)
// sst = mul(ssa, ssb)
        leaq    (%rsp), %rdi
        leaq    48(%rsp), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// ssL = triple(sst)
        leaq    144(%rbx), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_jscalarmul_triple)
// ssG = negsqr(ne)
        leaq    192(%rbx), %rdi
        leaq    48(%rbx), %rsi
        CFI_CALL(Lp384_jscalarmul_negsqr)
        CFI_INC_RSP(192)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_start)

// ****************************************************************************
// Local routine: the windows of one batch. Arguments: %rdi = the state, %rsi =
// the 32 entries looked up (entry j at %rsi + 96 * j), %rdx = their 32 digit
// bytes, %rcx = the number of windows c (31 or 32). For j = c - 1 down to 0:
// window j, with the entry negated iff (digit byte j >= 128) XOR (j odd)
// (each doubling and addition negates the accumulator, and the windows of a
// batch have the parity of their position in the scalar).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_windows)

Lp384_jscalarmul_windows:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_DEC_RSP(8)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
        movq    %rcx, %r13
Lp384_jscalarmul_windows_loop:
        subq    $1, %r13
        movzbl (%r12,%r13), %eax
        shrl    $7, %eax
        movl    %r13d, %edx
        andl    $1, %edx
        xorl    %eax, %edx
        negq    %rdx
        leaq    (%r13,%r13,2), %rsi
        shlq    $5, %rsi
        addq    %rbp, %rsi
        movq    %rbx, %rdi
        CFI_CALL(Lp384_jscalarmul_window)
        testq   %r13, %r13
        jnz     Lp384_jscalarmul_windows_loop
        CFI_INC_RSP(8)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_windows)

// ****************************************************************************
// Local routine: one window. Arguments: %rdi = the state, %rsi = the entry
// looked up (X, 2Y), %rdx = 0 or -1 (negate the entry). Five doublings with
// the tangent, a doubling, the entry's 2Y negated mod p_384 (optneg) if
// %rdx = -1, and the mixed addition.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_window)

Lp384_jscalarmul_window:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_DEC_RSP(48)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
        movq    %rbx, %rdi
        CFI_CALL(Lp384_jscalarmul_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp384_jscalarmul_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp384_jscalarmul_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp384_jscalarmul_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp384_jscalarmul_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp384_jscalarmul_dbl)
// ne = optneg(%rdx, 2Y): the entry's 2Y, negated if %rdx is nonzero
        leaq    (%rsp), %rdi
        movq    %r12, %rsi
        leaq    48(%rbp), %rdx
        CFI_CALL(Lp384_jscalarmul_optneg)
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movq    %rsp, %rdx
        CFI_CALL(Lp384_jscalarmul_madd)
        CFI_INC_RSP(48)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_window)

// ****************************************************************************
// Local routine: a doubling with the tangent. Argument: %rdi = the state
// (X, N, Z, L, G), updated to the state of -2 times the point: v = X G,
// X := L^2 + 2 v, D = X + v (not reduced), Z := Z N, N := G^2 + 2 L D,
// L := L N + D^2, G := -N^2.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_dbltan)

Lp384_jscalarmul_dbltan:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_DEC_RSP(96)
        movq    %rdi, %rbx
// dv = mul(X, G)
        leaq    (%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    192(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// dX = sqrplus(L, dv)
        leaq    (%rbx), %rdi
        leaq    144(%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_sqrplus)
// dD = lazyadd(dX, dv)
        leaq    48(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_lazyadd)
// dZ = mul(Z, N)
        leaq    96(%rbx), %rdi
        leaq    96(%rbx), %rsi
        leaq    48(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// dN = sqr2dot(G, L, dD)
        leaq    48(%rbx), %rdi
        leaq    192(%rbx), %rsi
        leaq    144(%rbx), %rdx
        leaq    48(%rsp), %rcx
        CFI_CALL(Lp384_jscalarmul_sqr2dot)
// dL = dotsq(L, dN, dD)
        leaq    144(%rbx), %rdi
        leaq    144(%rbx), %rsi
        leaq    48(%rbx), %rdx
        leaq    48(%rsp), %rcx
        CFI_CALL(Lp384_jscalarmul_dotsq)
// dG = negsqr(dN)
        leaq    192(%rbx), %rdi
        leaq    48(%rbx), %rsi
        CFI_CALL(Lp384_jscalarmul_negsqr)
        CFI_INC_RSP(96)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_dbltan)

// ****************************************************************************
// Local routine: a doubling without the tangent (before an addition).
// Argument: %rdi = the state; X, N, Z updated as in dbltan, L and G not.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_dbl)

Lp384_jscalarmul_dbl:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_DEC_RSP(96)
        movq    %rdi, %rbx
// dv = mul(X, G)
        leaq    (%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    192(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// dX = sqrplus(L, dv)
        leaq    (%rbx), %rdi
        leaq    144(%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_sqrplus)
// dD = lazyadd(dX, dv)
        leaq    48(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_lazyadd)
// dZ = mul(Z, N)
        leaq    96(%rbx), %rdi
        leaq    96(%rbx), %rsi
        leaq    48(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// dN = sqr2dot(G, L, dD)
        leaq    48(%rbx), %rdi
        leaq    192(%rbx), %rsi
        leaq    144(%rbx), %rdx
        leaq    48(%rsp), %rcx
        CFI_CALL(Lp384_jscalarmul_sqr2dot)
        CFI_INC_RSP(96)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_dbl)

// ****************************************************************************
// Local routine: the mixed addition with the tangent. Arguments: %rdi = the
// state (X, N, Z) (L, G are outputs only), %rsi = the X of the entry, %rdx =
// its 2Y. The state becomes that of -(R + T) for R the state point and T
// the entry point, with L and G: zz = Z^2, h = x zz - X, zzz = Z zz, r =
// n zzz - N, R = r / 2, hh = h^2, V = X hh, J = h hh, X := R^2 - 2 V - J,
// w = X - V, vv = w - J, Z := Z h, N := r w + N J, L := w vv + R N,
// G := -N^2.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_madd)

Lp384_jscalarmul_madd:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_DEC_RSP(336)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
// mzz = sqr(Z)
        leaq    (%rsp), %rdi
        leaq    96(%rbx), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// mt1 = mul(xe, mzz)
        leaq    48(%rsp), %rdi
        leaq    (%rbp), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// mh = sub(mt1, X)
        leaq    96(%rsp), %rdi
        leaq    48(%rsp), %rsi
        leaq    (%rbx), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// mzzz = mul(Z, mzz)
        leaq    48(%rsp), %rdi
        leaq    96(%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// mhh = sqr(mh)
        leaq    (%rsp), %rdi
        leaq    96(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// mt2 = mul(ne, mzzz)
        leaq    144(%rsp), %rdi
        leaq    (%r12), %rsi
        leaq    48(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// mr = sub(mt2, N)
        leaq    48(%rsp), %rdi
        leaq    144(%rsp), %rsi
        leaq    48(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// mR = half(mr)
        leaq    144(%rsp), %rdi
        leaq    48(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmul_half)
// mV = mul(X, mhh)
        leaq    192(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// mJ = mul(mh, mhh)
        leaq    240(%rsp), %rdi
        leaq    96(%rsp), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// mt3 = sqr(mR)
        leaq    (%rsp), %rdi
        leaq    144(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmul_sqr)
// mX1 = sub(mt3, mV)
        leaq    288(%rsp), %rdi
        leaq    (%rsp), %rsi
        leaq    192(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// mX2 = sub(mX1, mV)
        leaq    (%rsp), %rdi
        leaq    288(%rsp), %rsi
        leaq    192(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// mX = sub(mX2, mJ)
        leaq    (%rbx), %rdi
        leaq    (%rsp), %rsi
        leaq    240(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// mw = sub(mX, mV)
        leaq    (%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    192(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// mvv = sub(mw, mJ)
        leaq    192(%rsp), %rdi
        leaq    (%rsp), %rsi
        leaq    240(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_sub)
// mZ = mul(Z, mh)
        leaq    96(%rbx), %rdi
        leaq    96(%rbx), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// mN = dot(mr, mw, N, mJ)
        leaq    48(%rbx), %rdi
        leaq    48(%rsp), %rsi
        leaq    (%rsp), %rdx
        leaq    48(%rbx), %rcx
        leaq    240(%rsp), %r8
        CFI_CALL(Lp384_jscalarmul_dot)
// mL = dot(mw, mvv, mR, mN)
        leaq    144(%rbx), %rdi
        leaq    (%rsp), %rsi
        leaq    192(%rsp), %rdx
        leaq    144(%rsp), %rcx
        leaq    48(%rbx), %r8
        CFI_CALL(Lp384_jscalarmul_dot)
// mG = negsqr(mN)
        leaq    192(%rbx), %rdi
        leaq    48(%rbx), %rsi
        CFI_CALL(Lp384_jscalarmul_negsqr)
        CFI_INC_RSP(336)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_madd)

// ****************************************************************************
// Local routine: the end. Arguments: %rdi = res, %rsi = the state, %rdx = F,
// %rcx = NEGM. res := (X, Y, Z F) with Y = N / 2, negated if NEGM = 0.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_end)

Lp384_jscalarmul_end:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_DEC_RSP(56)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
        movq    %rcx, %r13
// zo = mul(Z, F): res.z
        leaq    96(%rbx), %rdi
        leaq    96(%rbp), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmul_mul)
// t = half(N)
        leaq    (%rsp), %rdi
        leaq    48(%rbp), %rsi
        CFI_CALL(Lp384_jscalarmul_half)
// yo = optneg(t): res.y = -t if NEGM = 0, else t
        leaq    48(%rbx), %rdi
        movq    %r13, %rsi
        notq    %rsi
        movq    %rsp, %rdx
        CFI_CALL(Lp384_jscalarmul_optneg)
// res.x = X
        movq    (%rbp), %rax
        movq    %rax, (%rbx)
        movq    8(%rbp), %rax
        movq    %rax, 8(%rbx)
        movq    16(%rbp), %rax
        movq    %rax, 16(%rbx)
        movq    24(%rbp), %rax
        movq    %rax, 24(%rbx)
        movq    32(%rbp), %rax
        movq    %rax, 32(%rbx)
        movq    40(%rbp), %rax
        movq    %rax, 40(%rbx)
        CFI_INC_RSP(56)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_end)

// ****************************************************************************
// Local copy of bignum_mul_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_mul)

Lp384_jscalarmul_mul:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(48)
        movq    %rdx, %rcx
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        movq    %r8, (%rsp)
        mulxq   8(%rsi), %rbx, %r10
        adcxq   %rbx, %r9
        mulxq   16(%rsi), %rbx, %r11
        adcxq   %rbx, %r10
        mulxq   24(%rsi), %rbx, %r12
        adcxq   %rbx, %r11
        mulxq   32(%rsi), %rbx, %r13
        adcxq   %rbx, %r12
        mulxq   40(%rsi), %rbx, %r8
        adcxq   %rbx, %r13
        adcxq   %rbp, %r8
        movq    8(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        movq    %r9, 8(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   40(%rsi), %rax, %r9
        adcxq   %rax, %r8
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        movq    16(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    %r10, 16(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   40(%rsi), %rax, %r10
        adcxq   %rax, %r9
        adoxq   %rbp, %r10
        adcxq   %rbp, %r10
        movq    24(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    %r11, 24(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %rbp, %r11
        adcxq   %rbp, %r11
        movq    32(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    %r12, 32(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        adoxq   %rbp, %r12
        adcxq   %rbp, %r12
        movq    40(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        movq    %r13, 40(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   40(%rsi), %rax, %r13
        adcxq   %rax, %r12
        adoxq   %rbp, %r13
        adcxq   %rbp, %r13
        movq    24(%rsp), %rbx
        movq    32(%rsp), %rcx
        movq    40(%rsp), %rdx
        xorl    %ebp, %ebp
        movl    $1, %esi
        movq    %rbp, %r14
        addq    %r11, %rbx
        adcq    %r12, %rcx
        adcq    %r13, %rdx
        adcq    %r12, %r8
        adcq    %r13, %r9
        adcq    $0, %r14
        movq    %r11, %rax
        shldq   $32, %r13, %rbp
        shldq   $32, %r12, %r13
        shldq   $32, %r11, %r12
        shlq    $32, %rax
        subq    %rax, %rbx
        sbbq    %r12, %rax
        sbbq    %r13, %r12
        sbbq    %rbp, %r13
        sbbq    $0, %rbp
        addq    %r11, %r12
        adcq    %rsi, %r13
        adcq    $0, %rbp
        addq    %rax, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %r8
        adcq    %rbp, %r9
        adcq    %r14, %r10
        movl    $0, %ebp
        adcq    $0, %rbp
        movq    %rbp, %rsi
        movq    (%rsp), %r11
        movq    8(%rsp), %r12
        movq    16(%rsp), %r13
        movq    %rbp, %r14
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    $0, %r14
        movq    %r8, %rax
        shldq   $32, %r10, %rbp
        shldq   $32, %r9, %r10
        shldq   $32, %r8, %r9
        shlq    $32, %rax
        subq    %rax, %r11
        sbbq    %r9, %rax
        sbbq    %r10, %r9
        sbbq    %rbp, %r10
        sbbq    $0, %rbp
        addq    %r8, %r9
        adcq    %rsi, %r10
        adcq    $0, %rbp
        addq    %rax, %r12
        adcq    %r9, %r13
        adcq    %r10, %rbx
        adcq    %rbp, %rcx
        adcq    %r14, %rdx
        movq    $-1, %rax
        adcq    $0, %rax
        movl    %eax, %r8d
        movq    %rax, %r9
        xorq    %r8, %r9
        leaq    (%rax,%rax), %r10
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %rax, %rbx
        adcq    %rax, %rcx
        adcq    %rax, %rdx
        movq    %r11, (%rdi)
        movq    %r12, 8(%rdi)
        movq    %r13, 16(%rdi)
        movq    %rbx, 24(%rdi)
        movq    %rcx, 32(%rdi)
        movq    %rdx, 40(%rdi)
        CFI_INC_RSP(48)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_mul)

// ****************************************************************************
// Local copy of bignum_sqr_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_sqr)

Lp384_jscalarmul_sqr:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(48)
        movq    (%rsi), %rdx
        mulxq   8(%rsi), %rbx, %rbp
        mulxq   24(%rsi), %r14, %r15
        mulxq   40(%rsi), %r13, %r8
        movq    24(%rsi), %rdx
        mulxq   32(%rsi), %r9, %r10
        xorl    %r12d, %r12d
        movq    16(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %rbp
        adoxq   %rcx, %r14
        mulxq   8(%rsi), %rax, %rcx
        adcxq   %rax, %r14
        adoxq   %rcx, %r15
        movq    8(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        adcxq   %r12, %r9
        adoxq   %r12, %r10
        adcxq   %r12, %r10
        xorl    %r12d, %r12d
        movq    32(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        movq    24(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %r12, %r11
        movq    32(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        movl    $0, %eax
        adoxq   %rax, %r12
        adcxq   %rax, %r12
        xorl    %eax, %eax
        movq    (%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        movq    %rax, (%rsp)
        adcxq   %rbx, %rbx
        adoxq   %rdx, %rbx
        movq    8(%rsi), %rdx
        movq    %rbx, 8(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %rbp, %rbp
        adoxq   %rax, %rbp
        adcxq   %r14, %r14
        adoxq   %rdx, %r14
        movq    16(%rsi), %rdx
        movq    %rbp, 16(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r15, %r15
        adoxq   %rax, %r15
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    24(%rsi), %rdx
        movq    %r14, 24(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r8, %r8
        adoxq   %rax, %r8
        adcxq   %r9, %r9
        adoxq   %rdx, %r9
        movq    32(%rsi), %rdx
        movq    %r15, 32(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    40(%rsi), %rdx
        movq    %r13, 40(%rsp)
        mulxq   %rdx, %rax, %r13
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        movl    $0, %eax
        adcxq   %rax, %r13
        adoxq   %rax, %r13
        movq    24(%rsp), %rbx
        movq    32(%rsp), %rcx
        movq    40(%rsp), %rdx
        xorl    %ebp, %ebp
        movl    $1, %esi
        movq    %rbp, %r14
        addq    %r11, %rbx
        adcq    %r12, %rcx
        adcq    %r13, %rdx
        adcq    %r12, %r8
        adcq    %r13, %r9
        adcq    $0, %r14
        movq    %r11, %rax
        shldq   $32, %r13, %rbp
        shldq   $32, %r12, %r13
        shldq   $32, %r11, %r12
        shlq    $32, %rax
        subq    %rax, %rbx
        sbbq    %r12, %rax
        sbbq    %r13, %r12
        sbbq    %rbp, %r13
        sbbq    $0, %rbp
        addq    %r11, %r12
        adcq    %rsi, %r13
        adcq    $0, %rbp
        addq    %rax, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %r8
        adcq    %rbp, %r9
        adcq    %r14, %r10
        movl    $0, %ebp
        adcq    $0, %rbp
        movq    %rbp, %rsi
        movq    (%rsp), %r11
        movq    8(%rsp), %r12
        movq    16(%rsp), %r13
        movq    %rbp, %r14
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    $0, %r14
        movq    %r8, %rax
        shldq   $32, %r10, %rbp
        shldq   $32, %r9, %r10
        shldq   $32, %r8, %r9
        shlq    $32, %rax
        subq    %rax, %r11
        sbbq    %r9, %rax
        sbbq    %r10, %r9
        sbbq    %rbp, %r10
        sbbq    $0, %rbp
        addq    %r8, %r9
        adcq    %rsi, %r10
        adcq    $0, %rbp
        addq    %rax, %r12
        adcq    %r9, %r13
        adcq    %r10, %rbx
        adcq    %rbp, %rcx
        adcq    %r14, %rdx
        movq    $-1, %rax
        adcq    $0, %rax
        movl    %eax, %r8d
        movq    %rax, %r9
        xorq    %r8, %r9
        leaq    (%rax,%rax), %r10
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %rax, %rbx
        adcq    %rax, %rcx
        adcq    %rax, %rdx
        movq    %r11, (%rdi)
        movq    %r12, 8(%rdi)
        movq    %r13, 16(%rdi)
        movq    %rbx, 24(%rdi)
        movq    %rcx, 32(%rdi)
        movq    %rdx, 40(%rdi)
        CFI_INC_RSP(48)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_sqr)

// ****************************************************************************
// Local copy of bignum_add_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_add)

Lp384_jscalarmul_add:
        CFI_START
        movq    (%rsi), %rax
        addq    (%rdx), %rax
        movq    8(%rsi), %rcx
        adcq    8(%rdx), %rcx
        movq    16(%rsi), %r8
        adcq    16(%rdx), %r8
        movq    24(%rsi), %r9
        adcq    24(%rdx), %r9
        movq    32(%rsi), %r10
        adcq    32(%rdx), %r10
        movq    40(%rsi), %r11
        adcq    40(%rdx), %r11
        movl    $0, %edx
        adcq    %rdx, %rdx
        movq    $0xffffffff00000001, %rsi
        addq    %rsi, %rax
        movl    $0x00000000ffffffff, %esi
        adcq    %rsi, %rcx
        adcq    $1, %r8
        adcq    $0, %r9
        adcq    $0, %r10
        adcq    $0, %r11
        adcq    $-1, %rdx
        andq    %rsi, %rdx
        xorq    %rsi, %rsi
        subq    %rdx, %rsi
        subq    %rsi, %rax
        movq    %rax, (%rdi)
        sbbq    %rdx, %rcx
        movq    %rcx, 8(%rdi)
        sbbq    %rax, %rax
        andq    %rsi, %rdx
        negq    %rax
        sbbq    %rdx, %r8
        movq    %r8, 16(%rdi)
        sbbq    $0, %r9
        movq    %r9, 24(%rdi)
        sbbq    $0, %r10
        movq    %r10, 32(%rdi)
        sbbq    $0, %r11
        movq    %r11, 40(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_add)

// ****************************************************************************
// Local copy of bignum_sub_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_sub)

Lp384_jscalarmul_sub:
        CFI_START
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    8(%rsi), %rcx
        sbbq    8(%rdx), %rcx
        movq    16(%rsi), %r8
        sbbq    16(%rdx), %r8
        movq    24(%rsi), %r9
        sbbq    24(%rdx), %r9
        movq    32(%rsi), %r10
        sbbq    32(%rdx), %r10
        movq    40(%rsi), %r11
        sbbq    40(%rdx), %r11
        sbbq    %rdx, %rdx
        movl    $0x00000000ffffffff, %esi
        andq    %rsi, %rdx
        xorq    %rsi, %rsi
        subq    %rdx, %rsi
        subq    %rsi, %rax
        movq    %rax, (%rdi)
        sbbq    %rdx, %rcx
        movq    %rcx, 8(%rdi)
        sbbq    %rax, %rax
        andq    %rsi, %rdx
        negq    %rax
        sbbq    %rdx, %r8
        movq    %r8, 16(%rdi)
        sbbq    $0, %r9
        movq    %r9, 24(%rdi)
        sbbq    $0, %r10
        movq    %r10, 32(%rdi)
        sbbq    $0, %r11
        movq    %r11, 40(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_sub)

// ****************************************************************************
// Local copy of bignum_neg_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_neg)

Lp384_jscalarmul_neg:
        CFI_START
        movq    (%rsi), %rax
        orq     8(%rsi), %rax
        movq    16(%rsi), %rcx
        orq     24(%rsi), %rcx
        movq    32(%rsi), %rdx
        orq     40(%rsi), %rdx
        orq     %rcx, %rax
        orq     %rdx, %rax
        negq    %rax
        sbbq    %r10, %r10
        movl    $0x00000000ffffffff, %eax
        andq    %r10, %rax
        movq    $0xffffffff00000000, %rcx
        andq    %r10, %rcx
        movq    $0xfffffffffffffffe, %rdx
        andq    %r10, %rdx
        movq    %r10, %r8
        movq    %r10, %r9
        subq    (%rsi), %rax
        sbbq    8(%rsi), %rcx
        sbbq    16(%rsi), %rdx
        sbbq    24(%rsi), %r8
        sbbq    32(%rsi), %r9
        sbbq    40(%rsi), %r10
        movq    %rax, (%rdi)
        movq    %rcx, 8(%rdi)
        movq    %rdx, 16(%rdi)
        movq    %r8, 24(%rdi)
        movq    %r9, 32(%rdi)
        movq    %r10, 40(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_neg)

// ****************************************************************************
// Local copy of bignum_half_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_half)

Lp384_jscalarmul_half:
        CFI_START
        movq    (%rsi), %rax
        movl    $1, %r9d
        andq    %rax, %r9
        negq    %r9
        movl    $0x00000000ffffffff, %ecx
        andq    %r9, %rcx
        movq    %rcx, %rdx
        xorq    %r9, %rdx
        movq    %r9, %r8
        addq    %r8, %r8
        andq    %r9, %r8
        movq    %r9, %r10
        movq    %r9, %r11
        addq    %rax, %rcx
        adcq    8(%rsi), %rdx
        adcq    16(%rsi), %r8
        adcq    24(%rsi), %r9
        adcq    32(%rsi), %r10
        adcq    40(%rsi), %r11
        sbbq    %rax, %rax
        shrdq   $1, %rdx, %rcx
        movq    %rcx, (%rdi)
        shrdq   $1, %r8, %rdx
        movq    %rdx, 8(%rdi)
        shrdq   $1, %r9, %r8
        movq    %r8, 16(%rdi)
        shrdq   $1, %r10, %r9
        movq    %r9, 24(%rdi)
        shrdq   $1, %r11, %r10
        movq    %r10, 32(%rdi)
        shrdq   $1, %rax, %r11
        movq    %r11, 40(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_half)

// ****************************************************************************
// Local copy of bignum_triple_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_triple)

Lp384_jscalarmul_triple:
        CFI_START
        CFI_PUSH(%rbx)
        xorl    %eax, %eax
        movq    (%rsi), %rdx
        movq    %rdx, %r8
        adcxq   %rdx, %rdx
        adoxq   %rdx, %r8
        movq    8(%rsi), %rdx
        movq    %rdx, %r9
        adcxq   %rdx, %rdx
        adoxq   %rdx, %r9
        movq    16(%rsi), %rdx
        movq    %rdx, %r10
        adcxq   %rdx, %rdx
        adoxq   %rdx, %r10
        movq    24(%rsi), %rdx
        movq    %rdx, %r11
        adcxq   %rdx, %rdx
        adoxq   %rdx, %r11
        movq    32(%rsi), %rdx
        movq    %rdx, %rbx
        adcxq   %rdx, %rdx
        adoxq   %rdx, %rbx
        movq    40(%rsi), %rdx
        movq    %rdx, %rsi
        adcxq   %rdx, %rdx
        adoxq   %rdx, %rsi
        movl    $1, %edx
        adcxq   %rax, %rdx
        adoxq   %rax, %rdx
        movq    %rdx, %rcx
        shlq    $32, %rcx
        movq    %rdx, %rax
        subq    %rcx, %rax
        sbbq    $0, %rcx
        addq    %rax, %r8
        adcq    %rcx, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        adcq    $0, %rbx
        adcq    $0, %rsi
        sbbq    %rcx, %rcx
        notq    %rcx
        movl    $0x00000000ffffffff, %edx
        xorl    %eax, %eax
        andq    %rcx, %rdx
        subq    %rdx, %rax
        negq    %rcx
        subq    %rax, %r8
        movq    %r8, (%rdi)
        sbbq    %rdx, %r9
        movq    %r9, 8(%rdi)
        sbbq    %rcx, %r10
        movq    %r10, 16(%rdi)
        sbbq    $0, %r11
        movq    %r11, 24(%rdi)
        sbbq    $0, %rbx
        movq    %rbx, 32(%rdi)
        sbbq    $0, %rsi
        movq    %rsi, 40(%rdi)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_triple)

// ****************************************************************************
// Local copy of bignum_optneg_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_optneg)

Lp384_jscalarmul_optneg:
        CFI_START
        movq    (%rdx), %rax
        orq     8(%rdx), %rax
        movq    16(%rdx), %rcx
        orq     24(%rdx), %rcx
        movq    32(%rdx), %r8
        orq     40(%rdx), %r8
        orq     %rcx, %rax
        orq     %r8, %rax
        negq    %rax
        sbbq    %rax, %rax
        andq    %rax, %rsi
        negq    %rsi
        sbbq    %rsi, %rsi
        notq    %rsi
        movl    $0x00000000ffffffff, %eax
        orq     %rsi, %rax
        movq    $0xffffffff00000000, %rcx
        orq     %rsi, %rcx
        movq    $0xfffffffffffffffe, %r8
        orq     %rsi, %r8
        movq    $0xffffffffffffffff, %r9
        movq    %r9, %r10
        movq    %r9, %r11
        subq    (%rdx), %rax
        sbbq    8(%rdx), %rcx
        sbbq    16(%rdx), %r8
        sbbq    24(%rdx), %r9
        sbbq    32(%rdx), %r10
        sbbq    40(%rdx), %r11
        xorq    %rsi, %rax
        movq    %rax, (%rdi)
        xorq    %rsi, %rcx
        movq    %rcx, 8(%rdi)
        xorq    %rsi, %r8
        movq    %r8, 16(%rdi)
        xorq    %rsi, %r9
        movq    %r9, 24(%rdi)
        xorq    %rsi, %r10
        movq    %r10, 32(%rdi)
        xorq    %rsi, %r11
        movq    %r11, 40(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_optneg)

// ****************************************************************************
// Local routine dot:
// z = (a * b + c * d) mod p_384 (%rdi = z, %rsi = a, %rdx = b, %rcx = c,
// %r8 = d; inputs < 2^384): c * d, then the rows of a * b with it added,
// and one reduction of the 13-word sum (top word <= 1).
// The reduction: two 3-word folds of the words above 2^384 (2^384 ==
// 2^128 + 2^96 - 2^32 + 1 mod p_384), the first with a bias of 2^384,
// then p_384 added unless the second carries out (removing the bias).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_dot)

Lp384_jscalarmul_dot:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(176)
        movq    %rsi, 64(%rsp)
        movq    %rdx, 72(%rsp)
        movq    %rcx, %rsi
        movq    %r8, %rcx
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        movq    %r8, 80(%rsp)
        mulxq   8(%rsi), %rbx, %r10
        adcxq   %rbx, %r9
        mulxq   16(%rsi), %rbx, %r11
        adcxq   %rbx, %r10
        mulxq   24(%rsi), %rbx, %r12
        adcxq   %rbx, %r11
        mulxq   32(%rsi), %rbx, %r13
        adcxq   %rbx, %r12
        mulxq   40(%rsi), %rbx, %r8
        adcxq   %rbx, %r13
        adcxq   %rbp, %r8
        movq    8(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        movq    %r9, 88(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   40(%rsi), %rax, %r9
        adcxq   %rax, %r8
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        movq    16(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    %r10, 96(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   40(%rsi), %rax, %r10
        adcxq   %rax, %r9
        adoxq   %rbp, %r10
        adcxq   %rbp, %r10
        movq    24(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    %r11, 104(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %rbp, %r11
        adcxq   %rbp, %r11
        movq    32(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    %r12, 112(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        adoxq   %rbp, %r12
        adcxq   %rbp, %r12
        movq    40(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        movq    %r13, 120(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   40(%rsi), %rax, %r13
        adcxq   %rax, %r12
        adoxq   %rbp, %r13
        adcxq   %rbp, %r13
        movq    %r8, 128(%rsp)
        movq    %r9, 136(%rsp)
        movq    %r10, 144(%rsp)
        movq    %r11, 152(%rsp)
        movq    %r12, 160(%rsp)
        movq    %r13, 168(%rsp)
        movq    64(%rsp), %rsi
        movq    72(%rsp), %rcx
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        adoxq   80(%rsp), %r8
        movq    %r8, (%rsp)
        mulxq   8(%rsi), %rbx, %r10
        adcxq   %rbx, %r9
        adoxq   88(%rsp), %r9
        mulxq   16(%rsi), %rbx, %r11
        adcxq   %rbx, %r10
        adoxq   96(%rsp), %r10
        mulxq   24(%rsi), %rbx, %r12
        adcxq   %rbx, %r11
        adoxq   104(%rsp), %r11
        mulxq   32(%rsi), %rbx, %r13
        adcxq   %rbx, %r12
        adoxq   112(%rsp), %r12
        mulxq   40(%rsi), %rbx, %r8
        adcxq   %rbx, %r13
        adoxq   120(%rsp), %r13
        adcxq   %rbp, %r8
        adoxq   %rbp, %r8
        movq    8(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        movq    %r9, 8(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   40(%rsi), %rax, %r9
        adcxq   %rax, %r8
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        movq    16(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    %r10, 16(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   40(%rsi), %rax, %r10
        adcxq   %rax, %r9
        adoxq   %rbp, %r10
        adcxq   %rbp, %r10
        movq    24(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    %r11, 24(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %rbp, %r11
        adcxq   %rbp, %r11
        movq    32(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    %r12, 32(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        adoxq   %rbp, %r12
        adcxq   %rbp, %r12
        movq    40(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        movq    %r13, 40(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   40(%rsi), %rax, %r13
        adcxq   %rax, %r12
        adoxq   %rbp, %r13
        adcxq   %rbp, %r13
        addq    128(%rsp), %r8
        adcq    136(%rsp), %r9
        adcq    144(%rsp), %r10
        adcq    152(%rsp), %r11
        adcq    160(%rsp), %r12
        adcq    168(%rsp), %r13
        movl    $0, %eax
        adcq    $0, %rax
        movq    %rax, 48(%rsp)
        movq    24(%rsp), %rbx
        movq    32(%rsp), %rcx
        movq    40(%rsp), %rdx
        movq    48(%rsp), %rbp
        leaq    1(%rbp), %rsi
        movq    %rbp, %r14
        addq    %r11, %rbx
        adcq    %r12, %rcx
        adcq    %r13, %rdx
        adcq    %r12, %r8
        adcq    %r13, %r9
        adcq    $0, %r14
        movq    %r11, %rax
        shldq   $32, %r13, %rbp
        shldq   $32, %r12, %r13
        shldq   $32, %r11, %r12
        shlq    $32, %rax
        subq    %rax, %rbx
        sbbq    %r12, %rax
        sbbq    %r13, %r12
        sbbq    %rbp, %r13
        sbbq    $0, %rbp
        addq    %r11, %r12
        adcq    %rsi, %r13
        adcq    $0, %rbp
        addq    %rax, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %r8
        adcq    %rbp, %r9
        adcq    %r14, %r10
        movl    $0, %ebp
        adcq    $0, %rbp
        movq    %rbp, %rsi
        movq    (%rsp), %r11
        movq    8(%rsp), %r12
        movq    16(%rsp), %r13
        movq    %rbp, %r14
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    $0, %r14
        movq    %r8, %rax
        shldq   $32, %r10, %rbp
        shldq   $32, %r9, %r10
        shldq   $32, %r8, %r9
        shlq    $32, %rax
        subq    %rax, %r11
        sbbq    %r9, %rax
        sbbq    %r10, %r9
        sbbq    %rbp, %r10
        sbbq    $0, %rbp
        addq    %r8, %r9
        adcq    %rsi, %r10
        adcq    $0, %rbp
        addq    %rax, %r12
        adcq    %r9, %r13
        adcq    %r10, %rbx
        adcq    %rbp, %rcx
        adcq    %r14, %rdx
        movq    $-1, %rax
        adcq    $0, %rax
        movl    %eax, %r8d
        movq    %rax, %r9
        xorq    %r8, %r9
        leaq    (%rax,%rax), %r10
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %rax, %rbx
        adcq    %rax, %rcx
        adcq    %rax, %rdx
        movq    %r11, (%rdi)
        movq    %r12, 8(%rdi)
        movq    %r13, 16(%rdi)
        movq    %rbx, 24(%rdi)
        movq    %rcx, 32(%rdi)
        movq    %rdx, 40(%rdi)
        CFI_INC_RSP(176)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_dot)

// ****************************************************************************
// Local routine dotsq:
// z = (a * b + c^2) mod p_384 (%rdi = z, %rsi = a, %rdx = b, %rcx = c; inputs
// < 2^384): c^2 (the code of bignum_sqr_p384), then the rows of a * b with
// it added, and one reduction.
// The reduction: two 3-word folds of the words above 2^384 (2^384 ==
// 2^128 + 2^96 - 2^32 + 1 mod p_384), the first with a bias of 2^384,
// then p_384 added unless the second carries out (removing the bias).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_dotsq)

Lp384_jscalarmul_dotsq:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(176)
        movq    %rsi, 64(%rsp)
        movq    %rdx, 72(%rsp)
        movq    %rcx, %rsi
        movq    (%rsi), %rdx
        mulxq   8(%rsi), %rbx, %rbp
        mulxq   24(%rsi), %r14, %r15
        mulxq   40(%rsi), %r13, %r8
        movq    24(%rsi), %rdx
        mulxq   32(%rsi), %r9, %r10
        xorl    %r12d, %r12d
        movq    16(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %rbp
        adoxq   %rcx, %r14
        mulxq   8(%rsi), %rax, %rcx
        adcxq   %rax, %r14
        adoxq   %rcx, %r15
        movq    8(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        adcxq   %r12, %r9
        adoxq   %r12, %r10
        adcxq   %r12, %r10
        xorl    %r12d, %r12d
        movq    32(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        movq    24(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %r12, %r11
        movq    32(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        movl    $0, %eax
        adoxq   %rax, %r12
        adcxq   %rax, %r12
        xorl    %eax, %eax
        movq    (%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        movq    %rax, 80(%rsp)
        adcxq   %rbx, %rbx
        adoxq   %rdx, %rbx
        movq    8(%rsi), %rdx
        movq    %rbx, 88(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %rbp, %rbp
        adoxq   %rax, %rbp
        adcxq   %r14, %r14
        adoxq   %rdx, %r14
        movq    16(%rsi), %rdx
        movq    %rbp, 96(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r15, %r15
        adoxq   %rax, %r15
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    24(%rsi), %rdx
        movq    %r14, 104(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r8, %r8
        adoxq   %rax, %r8
        adcxq   %r9, %r9
        adoxq   %rdx, %r9
        movq    32(%rsi), %rdx
        movq    %r15, 112(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    40(%rsi), %rdx
        movq    %r13, 120(%rsp)
        mulxq   %rdx, %rax, %r13
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        movl    $0, %eax
        adcxq   %rax, %r13
        adoxq   %rax, %r13
        movq    %r8, 128(%rsp)
        movq    %r9, 136(%rsp)
        movq    %r10, 144(%rsp)
        movq    %r11, 152(%rsp)
        movq    %r12, 160(%rsp)
        movq    %r13, 168(%rsp)
        movq    64(%rsp), %rsi
        movq    72(%rsp), %rcx
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        adoxq   80(%rsp), %r8
        movq    %r8, (%rsp)
        mulxq   8(%rsi), %rbx, %r10
        adcxq   %rbx, %r9
        adoxq   88(%rsp), %r9
        mulxq   16(%rsi), %rbx, %r11
        adcxq   %rbx, %r10
        adoxq   96(%rsp), %r10
        mulxq   24(%rsi), %rbx, %r12
        adcxq   %rbx, %r11
        adoxq   104(%rsp), %r11
        mulxq   32(%rsi), %rbx, %r13
        adcxq   %rbx, %r12
        adoxq   112(%rsp), %r12
        mulxq   40(%rsi), %rbx, %r8
        adcxq   %rbx, %r13
        adoxq   120(%rsp), %r13
        adcxq   %rbp, %r8
        adoxq   %rbp, %r8
        movq    8(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        movq    %r9, 8(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   40(%rsi), %rax, %r9
        adcxq   %rax, %r8
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        movq    16(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    %r10, 16(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   40(%rsi), %rax, %r10
        adcxq   %rax, %r9
        adoxq   %rbp, %r10
        adcxq   %rbp, %r10
        movq    24(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    %r11, 24(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %rbp, %r11
        adcxq   %rbp, %r11
        movq    32(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    %r12, 32(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        adoxq   %rbp, %r12
        adcxq   %rbp, %r12
        movq    40(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        movq    %r13, 40(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   40(%rsi), %rax, %r13
        adcxq   %rax, %r12
        adoxq   %rbp, %r13
        adcxq   %rbp, %r13
        addq    128(%rsp), %r8
        adcq    136(%rsp), %r9
        adcq    144(%rsp), %r10
        adcq    152(%rsp), %r11
        adcq    160(%rsp), %r12
        adcq    168(%rsp), %r13
        movl    $0, %eax
        adcq    $0, %rax
        movq    %rax, 48(%rsp)
        movq    24(%rsp), %rbx
        movq    32(%rsp), %rcx
        movq    40(%rsp), %rdx
        movq    48(%rsp), %rbp
        leaq    1(%rbp), %rsi
        movq    %rbp, %r14
        addq    %r11, %rbx
        adcq    %r12, %rcx
        adcq    %r13, %rdx
        adcq    %r12, %r8
        adcq    %r13, %r9
        adcq    $0, %r14
        movq    %r11, %rax
        shldq   $32, %r13, %rbp
        shldq   $32, %r12, %r13
        shldq   $32, %r11, %r12
        shlq    $32, %rax
        subq    %rax, %rbx
        sbbq    %r12, %rax
        sbbq    %r13, %r12
        sbbq    %rbp, %r13
        sbbq    $0, %rbp
        addq    %r11, %r12
        adcq    %rsi, %r13
        adcq    $0, %rbp
        addq    %rax, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %r8
        adcq    %rbp, %r9
        adcq    %r14, %r10
        movl    $0, %ebp
        adcq    $0, %rbp
        movq    %rbp, %rsi
        movq    (%rsp), %r11
        movq    8(%rsp), %r12
        movq    16(%rsp), %r13
        movq    %rbp, %r14
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    $0, %r14
        movq    %r8, %rax
        shldq   $32, %r10, %rbp
        shldq   $32, %r9, %r10
        shldq   $32, %r8, %r9
        shlq    $32, %rax
        subq    %rax, %r11
        sbbq    %r9, %rax
        sbbq    %r10, %r9
        sbbq    %rbp, %r10
        sbbq    $0, %rbp
        addq    %r8, %r9
        adcq    %rsi, %r10
        adcq    $0, %rbp
        addq    %rax, %r12
        adcq    %r9, %r13
        adcq    %r10, %rbx
        adcq    %rbp, %rcx
        adcq    %r14, %rdx
        movq    $-1, %rax
        adcq    $0, %rax
        movl    %eax, %r8d
        movq    %rax, %r9
        xorq    %r8, %r9
        leaq    (%rax,%rax), %r10
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %rax, %rbx
        adcq    %rax, %rcx
        adcq    %rax, %rdx
        movq    %r11, (%rdi)
        movq    %r12, 8(%rdi)
        movq    %r13, 16(%rdi)
        movq    %rbx, 24(%rdi)
        movq    %rcx, 32(%rdi)
        movq    %rdx, 40(%rdi)
        CFI_INC_RSP(176)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_dotsq)

// ****************************************************************************
// Local routine sqr2dot:
// z = (a^2 + 2 * b * c) mod p_384 (%rdi = z, %rsi = a, %rdx = b, %rcx = c;
// inputs < 2^384): b * c, then the off-diagonal products of a^2 with it
// added before the doubling, the diagonal, and one reduction.
// The reduction: two 3-word folds of the words above 2^384 (2^384 ==
// 2^128 + 2^96 - 2^32 + 1 mod p_384), the first with a bias of 2^384,
// then p_384 added unless the second carries out (removing the bias).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_sqr2dot)

Lp384_jscalarmul_sqr2dot:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(176)
        movq    %rdi, 56(%rsp)
        movq    %rsi, 64(%rsp)
        movq    %rdx, %rsi
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        movq    %r8, 80(%rsp)
        mulxq   8(%rsi), %rbx, %r10
        adcxq   %rbx, %r9
        mulxq   16(%rsi), %rbx, %r11
        adcxq   %rbx, %r10
        mulxq   24(%rsi), %rbx, %r12
        adcxq   %rbx, %r11
        mulxq   32(%rsi), %rbx, %r13
        adcxq   %rbx, %r12
        mulxq   40(%rsi), %rbx, %r8
        adcxq   %rbx, %r13
        adcxq   %rbp, %r8
        movq    8(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        movq    %r9, 88(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   40(%rsi), %rax, %r9
        adcxq   %rax, %r8
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        movq    16(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    %r10, 96(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   40(%rsi), %rax, %r10
        adcxq   %rax, %r9
        adoxq   %rbp, %r10
        adcxq   %rbp, %r10
        movq    24(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    %r11, 104(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %rbp, %r11
        adcxq   %rbp, %r11
        movq    32(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    %r12, 112(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        adoxq   %rbp, %r12
        adcxq   %rbp, %r12
        movq    40(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        movq    %r13, 120(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   40(%rsi), %rax, %r13
        adcxq   %rax, %r12
        adoxq   %rbp, %r13
        adcxq   %rbp, %r13
        movq    %r8, 128(%rsp)
        movq    %r9, 136(%rsp)
        movq    %r10, 144(%rsp)
        movq    %r11, 152(%rsp)
        movq    %r12, 160(%rsp)
        movq    %r13, 168(%rsp)
        movq    64(%rsp), %rsi
        movq    (%rsi), %rdx
        mulxq   8(%rsi), %rbx, %rbp
        mulxq   24(%rsi), %r14, %r15
        mulxq   40(%rsi), %r13, %r8
        movq    24(%rsi), %rdx
        mulxq   32(%rsi), %r9, %r10
        xorl    %r12d, %r12d
        movq    16(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %rbp
        adoxq   %rcx, %r14
        mulxq   8(%rsi), %rax, %rcx
        adcxq   %rax, %r14
        adoxq   %rcx, %r15
        movq    8(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        adcxq   %r12, %r9
        adoxq   %r12, %r10
        adcxq   %r12, %r10
        xorl    %r12d, %r12d
        movq    32(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        movq    24(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %r12, %r11
        movq    32(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        movl    $0, %eax
        adoxq   %rax, %r12
        adcxq   %rax, %r12
        movq    80(%rsp), %rcx
        addq    88(%rsp), %rbx
        adcq    96(%rsp), %rbp
        adcq    104(%rsp), %r14
        adcq    112(%rsp), %r15
        adcq    120(%rsp), %r13
        adcq    128(%rsp), %r8
        adcq    136(%rsp), %r9
        adcq    144(%rsp), %r10
        adcq    152(%rsp), %r11
        adcq    160(%rsp), %r12
        movq    168(%rsp), %rdi
        adcq    $0, %rdi
        movl    $0, %eax
        adcq    $0, %rax
        movq    %rax, 48(%rsp)
        xorl    %eax, %eax
        movq    (%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %rcx, %rcx
        adoxq   %rax, %rcx
        movq    %rcx, (%rsp)
        adcxq   %rbx, %rbx
        adoxq   %rdx, %rbx
        movq    8(%rsi), %rdx
        movq    %rbx, 8(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %rbp, %rbp
        adoxq   %rax, %rbp
        adcxq   %r14, %r14
        adoxq   %rdx, %r14
        movq    16(%rsi), %rdx
        movq    %rbp, 16(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r15, %r15
        adoxq   %rax, %r15
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    24(%rsi), %rdx
        movq    %r14, 24(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r8, %r8
        adoxq   %rax, %r8
        adcxq   %r9, %r9
        adoxq   %rdx, %r9
        movq    32(%rsi), %rdx
        movq    %r15, 32(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    40(%rsi), %rdx
        movq    %r13, 40(%rsp)
        mulxq   %rdx, %rax, %r13
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %rdi, %rdi
        adoxq   %r13, %rdi
        movq    %rdi, %r13
        movq    48(%rsp), %rax
        movl    $0, %ecx
        adcxq   %rax, %rax
        adoxq   %rcx, %rax
        movq    %rax, 48(%rsp)
        movq    56(%rsp), %rdi
        movq    24(%rsp), %rbx
        movq    32(%rsp), %rcx
        movq    40(%rsp), %rdx
        movq    48(%rsp), %rbp
        leaq    1(%rbp), %rsi
        movq    %rbp, %r14
        addq    %r11, %rbx
        adcq    %r12, %rcx
        adcq    %r13, %rdx
        adcq    %r12, %r8
        adcq    %r13, %r9
        adcq    $0, %r14
        movq    %r11, %rax
        shldq   $32, %r13, %rbp
        shldq   $32, %r12, %r13
        shldq   $32, %r11, %r12
        shlq    $32, %rax
        subq    %rax, %rbx
        sbbq    %r12, %rax
        sbbq    %r13, %r12
        sbbq    %rbp, %r13
        sbbq    $0, %rbp
        addq    %r11, %r12
        adcq    %rsi, %r13
        adcq    $0, %rbp
        addq    %rax, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %r8
        adcq    %rbp, %r9
        adcq    %r14, %r10
        movl    $0, %ebp
        adcq    $0, %rbp
        movq    %rbp, %rsi
        movq    (%rsp), %r11
        movq    8(%rsp), %r12
        movq    16(%rsp), %r13
        movq    %rbp, %r14
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    $0, %r14
        movq    %r8, %rax
        shldq   $32, %r10, %rbp
        shldq   $32, %r9, %r10
        shldq   $32, %r8, %r9
        shlq    $32, %rax
        subq    %rax, %r11
        sbbq    %r9, %rax
        sbbq    %r10, %r9
        sbbq    %rbp, %r10
        sbbq    $0, %rbp
        addq    %r8, %r9
        adcq    %rsi, %r10
        adcq    $0, %rbp
        addq    %rax, %r12
        adcq    %r9, %r13
        adcq    %r10, %rbx
        adcq    %rbp, %rcx
        adcq    %r14, %rdx
        movq    $-1, %rax
        adcq    $0, %rax
        movl    %eax, %r8d
        movq    %rax, %r9
        xorq    %r8, %r9
        leaq    (%rax,%rax), %r10
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %rax, %rbx
        adcq    %rax, %rcx
        adcq    %rax, %rdx
        movq    %r11, (%rdi)
        movq    %r12, 8(%rdi)
        movq    %r13, 16(%rdi)
        movq    %rbx, 24(%rdi)
        movq    %rcx, 32(%rdi)
        movq    %rdx, 40(%rdi)
        CFI_INC_RSP(176)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_sqr2dot)

// ****************************************************************************
// Local routine sqrplus:
// z = (a^2 + 2 * s) mod p_384 (%rdi = z, %rsi = a, %rdx = s; inputs
// < 2^384): s added to the off-diagonal products of a^2 before the
// doubling, the diagonal, and one reduction.
// The reduction: two 3-word folds of the words above 2^384 (2^384 ==
// 2^128 + 2^96 - 2^32 + 1 mod p_384), the first with a bias of 2^384,
// then p_384 added unless the second carries out (removing the bias).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_sqrplus)

Lp384_jscalarmul_sqrplus:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(176)
        movq    %rdi, 56(%rsp)
        movq    %rdx, 72(%rsp)
        movq    (%rsi), %rdx
        mulxq   8(%rsi), %rbx, %rbp
        mulxq   24(%rsi), %r14, %r15
        mulxq   40(%rsi), %r13, %r8
        movq    24(%rsi), %rdx
        mulxq   32(%rsi), %r9, %r10
        xorl    %r12d, %r12d
        movq    16(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %rbp
        adoxq   %rcx, %r14
        mulxq   8(%rsi), %rax, %rcx
        adcxq   %rax, %r14
        adoxq   %rcx, %r15
        movq    8(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        adcxq   %r12, %r9
        adoxq   %r12, %r10
        adcxq   %r12, %r10
        xorl    %r12d, %r12d
        movq    32(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        movq    24(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %r12, %r11
        movq    32(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        movl    $0, %eax
        adoxq   %rax, %r12
        adcxq   %rax, %r12
        movq    72(%rsp), %rdi
        movq    (%rdi), %rcx
        addq    8(%rdi), %rbx
        adcq    16(%rdi), %rbp
        adcq    24(%rdi), %r14
        adcq    32(%rdi), %r15
        adcq    40(%rdi), %r13
        adcq    $0, %r8
        adcq    $0, %r9
        adcq    $0, %r10
        adcq    $0, %r11
        adcq    $0, %r12
        movl    $0, %edi
        adcq    $0, %rdi
        movl    $0, %eax
        adcq    $0, %rax
        movq    %rax, 48(%rsp)
        xorl    %eax, %eax
        movq    (%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %rcx, %rcx
        adoxq   %rax, %rcx
        movq    %rcx, (%rsp)
        adcxq   %rbx, %rbx
        adoxq   %rdx, %rbx
        movq    8(%rsi), %rdx
        movq    %rbx, 8(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %rbp, %rbp
        adoxq   %rax, %rbp
        adcxq   %r14, %r14
        adoxq   %rdx, %r14
        movq    16(%rsi), %rdx
        movq    %rbp, 16(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r15, %r15
        adoxq   %rax, %r15
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    24(%rsi), %rdx
        movq    %r14, 24(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r8, %r8
        adoxq   %rax, %r8
        adcxq   %r9, %r9
        adoxq   %rdx, %r9
        movq    32(%rsi), %rdx
        movq    %r15, 32(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    40(%rsi), %rdx
        movq    %r13, 40(%rsp)
        mulxq   %rdx, %rax, %r13
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %rdi, %rdi
        adoxq   %r13, %rdi
        movq    %rdi, %r13
        movq    48(%rsp), %rax
        movl    $0, %ecx
        adcxq   %rax, %rax
        adoxq   %rcx, %rax
        movq    %rax, 48(%rsp)
        movq    56(%rsp), %rdi
        movq    24(%rsp), %rbx
        movq    32(%rsp), %rcx
        movq    40(%rsp), %rdx
        movq    48(%rsp), %rbp
        leaq    1(%rbp), %rsi
        movq    %rbp, %r14
        addq    %r11, %rbx
        adcq    %r12, %rcx
        adcq    %r13, %rdx
        adcq    %r12, %r8
        adcq    %r13, %r9
        adcq    $0, %r14
        movq    %r11, %rax
        shldq   $32, %r13, %rbp
        shldq   $32, %r12, %r13
        shldq   $32, %r11, %r12
        shlq    $32, %rax
        subq    %rax, %rbx
        sbbq    %r12, %rax
        sbbq    %r13, %r12
        sbbq    %rbp, %r13
        sbbq    $0, %rbp
        addq    %r11, %r12
        adcq    %rsi, %r13
        adcq    $0, %rbp
        addq    %rax, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %r8
        adcq    %rbp, %r9
        adcq    %r14, %r10
        movl    $0, %ebp
        adcq    $0, %rbp
        movq    %rbp, %rsi
        movq    (%rsp), %r11
        movq    8(%rsp), %r12
        movq    16(%rsp), %r13
        movq    %rbp, %r14
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    $0, %r14
        movq    %r8, %rax
        shldq   $32, %r10, %rbp
        shldq   $32, %r9, %r10
        shldq   $32, %r8, %r9
        shlq    $32, %rax
        subq    %rax, %r11
        sbbq    %r9, %rax
        sbbq    %r10, %r9
        sbbq    %rbp, %r10
        sbbq    $0, %rbp
        addq    %r8, %r9
        adcq    %rsi, %r10
        adcq    $0, %rbp
        addq    %rax, %r12
        adcq    %r9, %r13
        adcq    %r10, %rbx
        adcq    %rbp, %rcx
        adcq    %r14, %rdx
        movq    $-1, %rax
        adcq    $0, %rax
        movl    %eax, %r8d
        movq    %rax, %r9
        xorq    %r8, %r9
        leaq    (%rax,%rax), %r10
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %rax, %rbx
        adcq    %rax, %rcx
        adcq    %rax, %rdx
        movq    %r11, (%rdi)
        movq    %r12, 8(%rdi)
        movq    %r13, 16(%rdi)
        movq    %rbx, 24(%rdi)
        movq    %rcx, 32(%rdi)
        movq    %rdx, 40(%rdi)
        CFI_INC_RSP(176)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_sqrplus)

// ****************************************************************************
// Local routine negsqr:
// z = p_384 - (a^2 mod p_384), in (0, p_384] (%rdi = z, %rsi = a; a < 2^384):
// the square of bignum_sqr_p384 and the reduction with a negated end.
// The reduction: two 3-word folds of the words above 2^384 (2^384 ==
// 2^128 + 2^96 - 2^32 + 1 mod p_384), the first with a bias of 2^384,
// then p_384 added unless the second carries out (removing the bias).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_negsqr)

Lp384_jscalarmul_negsqr:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(56)
        movq    (%rsi), %rdx
        mulxq   8(%rsi), %rbx, %rbp
        mulxq   24(%rsi), %r14, %r15
        mulxq   40(%rsi), %r13, %r8
        movq    24(%rsi), %rdx
        mulxq   32(%rsi), %r9, %r10
        xorl    %r12d, %r12d
        movq    16(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %rbp
        adoxq   %rcx, %r14
        mulxq   8(%rsi), %rax, %rcx
        adcxq   %rax, %r14
        adoxq   %rcx, %r15
        movq    8(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        adcxq   %r12, %r9
        adoxq   %r12, %r10
        adcxq   %r12, %r10
        xorl    %r12d, %r12d
        movq    32(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        movq    24(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %r12, %r11
        movq    32(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        movl    $0, %eax
        adoxq   %rax, %r12
        adcxq   %rax, %r12
        xorl    %eax, %eax
        movq    (%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        movq    %rax, (%rsp)
        adcxq   %rbx, %rbx
        adoxq   %rdx, %rbx
        movq    8(%rsi), %rdx
        movq    %rbx, 8(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %rbp, %rbp
        adoxq   %rax, %rbp
        adcxq   %r14, %r14
        adoxq   %rdx, %r14
        movq    16(%rsi), %rdx
        movq    %rbp, 16(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r15, %r15
        adoxq   %rax, %r15
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    24(%rsi), %rdx
        movq    %r14, 24(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r8, %r8
        adoxq   %rax, %r8
        adcxq   %r9, %r9
        adoxq   %rdx, %r9
        movq    32(%rsi), %rdx
        movq    %r15, 32(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    40(%rsi), %rdx
        movq    %r13, 40(%rsp)
        mulxq   %rdx, %rax, %r13
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        movl    $0, %eax
        adcxq   %rax, %r13
        adoxq   %rax, %r13
        movq    $0,  48(%rsp)
        movq    24(%rsp), %rbx
        movq    32(%rsp), %rcx
        movq    40(%rsp), %rdx
        movq    48(%rsp), %rbp
        leaq    1(%rbp), %rsi
        movq    %rbp, %r14
        addq    %r11, %rbx
        adcq    %r12, %rcx
        adcq    %r13, %rdx
        adcq    %r12, %r8
        adcq    %r13, %r9
        adcq    $0, %r14
        movq    %r11, %rax
        shldq   $32, %r13, %rbp
        shldq   $32, %r12, %r13
        shldq   $32, %r11, %r12
        shlq    $32, %rax
        subq    %rax, %rbx
        sbbq    %r12, %rax
        sbbq    %r13, %r12
        sbbq    %rbp, %r13
        sbbq    $0, %rbp
        addq    %r11, %r12
        adcq    %rsi, %r13
        adcq    $0, %rbp
        addq    %rax, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %r8
        adcq    %rbp, %r9
        adcq    %r14, %r10
        movl    $0, %ebp
        adcq    $0, %rbp
        movq    %rbp, %rsi
        movq    (%rsp), %r11
        movq    8(%rsp), %r12
        movq    16(%rsp), %r13
        movq    %rbp, %r14
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    $0, %r14
        movq    %r8, %rax
        shldq   $32, %r10, %rbp
        shldq   $32, %r9, %r10
        shldq   $32, %r8, %r9
        shlq    $32, %rax
        subq    %rax, %r11
        sbbq    %r9, %rax
        sbbq    %r10, %r9
        sbbq    %rbp, %r10
        sbbq    $0, %rbp
        addq    %r8, %r9
        adcq    %rsi, %r10
        adcq    $0, %rbp
        addq    %rax, %r12
        adcq    %r9, %r13
        adcq    %r10, %rbx
        adcq    %rbp, %rcx
        adcq    %r14, %rdx
        movq    $-1, %rax
        adcq    $0, %rax
        notq    %rax
        movl    %eax, %r8d
        movq    %rax, %r9
        xorq    %r8, %r9
        leaq    (%rax,%rax), %r10
        subq    %r11, %r8
        sbbq    %r12, %r9
        sbbq    %r13, %r10
        movq    %rax, %r11
        sbbq    %rbx, %r11
        movq    %rax, %rbx
        sbbq    %rcx, %rbx
        sbbq    %rdx, %rax
        movq    %r8, (%rdi)
        movq    %r9, 8(%rdi)
        movq    %r10, 16(%rdi)
        movq    %r11, 24(%rdi)
        movq    %rbx, 32(%rdi)
        movq    %rax, 40(%rdi)
        CFI_INC_RSP(56)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_negsqr)

// ****************************************************************************
// Local routine lazyadd:
// z = a + b if that is below 2^384, else a + b - p_384 (%rdi = z, %rsi = a,
// %rdx = b; a <= p_384, b < 2^384), so z < 2^384 and z == a + b.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_lazyadd)

Lp384_jscalarmul_lazyadd:
        CFI_START
        CFI_PUSH(%rbx)
        movq    (%rsi), %rax
        movq    8(%rsi), %rcx
        movq    16(%rsi), %r8
        movq    24(%rsi), %r9
        movq    32(%rsi), %r10
        movq    40(%rsi), %r11
        addq    (%rdx), %rax
        adcq    8(%rdx), %rcx
        adcq    16(%rdx), %r8
        adcq    24(%rdx), %r9
        adcq    32(%rdx), %r10
        adcq    40(%rdx), %r11
        sbbq    %rdx, %rdx
        movl    %edx, %esi
        movq    %rsi, %rbx
        negq    %rbx
        negq    %rdx
        addq    %rbx, %rax
        adcq    %rsi, %rcx
        adcq    %rdx, %r8
        adcq    $0, %r9
        adcq    $0, %r10
        adcq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 8(%rdi)
        movq    %r8, 16(%rdi)
        movq    %r9, 24(%rdi)
        movq    %r10, 32(%rdi)
        movq    %r11, 40(%rdi)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_lazyadd)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
