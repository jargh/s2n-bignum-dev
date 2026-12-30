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

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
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
        CFI_CALL(Lp384_jscalarmul_standard)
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

S2N_BN_SIZE_DIRECTIVE(p384_jscalarmul)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_standard)

Lp384_jscalarmul_standard:
        CFI_START
#endif

// Real start of the standard ABI code.

        CFI_PUSH(r15)
        CFI_PUSH(r14)
        CFI_PUSH(r13)
        CFI_PUSH(r12)
        CFI_PUSH(rbp)
        CFI_PUSH(rbx)

        CFI_DEC_RSP(NSPACE)

// Preserve the res and point input arguments

        mov     [rsp+RES], rdi
        mov     [rsp+PTR], rdx

// Load the scalar and reduce it mod n_384 by one conditional subtraction
// (any 384-bit number is below 2 * n_384): k = n - n_384 unless that
// borrows

        mov     r8, [rsi]
        mov     r9, [rsi+8]
        mov     r10, [rsi+16]
        mov     r11, [rsi+24]
        mov     r12, [rsi+32]
        mov     r13, [rsi+40]
        mov     rbx, r8
        mov     rcx, r9
        mov     rdx, r10
        mov     rbp, r11
        mov     rdi, r12
        mov     rax, r13
        mov     r14, 0xecec196accc52973
        sub     rbx, r14
        mov     r14, 0x581a0db248b0a77a
        sbb     rcx, r14
        mov     r14, 0xc7634d81f4372ddf
        sbb     rdx, r14
        sbb     rbp, -1
        sbb     rdi, -1
        sbb     rax, -1
        cmovnc  r8, rbx
        cmovnc  r9, rcx
        cmovnc  r10, rdx
        cmovnc  r11, rbp
        cmovnc  r12, rdi
        cmovnc  r13, rax

// The other candidate n_384 - k; if k is even, swap: then K = k or
// n_384 - k is odd, the other one is even, and NEGM = -1 iff k was even

        mov     rbx, 0xecec196accc52973
        mov     rcx, 0x581a0db248b0a77a
        mov     rdx, 0xc7634d81f4372ddf
        mov     rbp, -1
        mov     rdi, -1
        mov     rax, -1
        sub     rbx, r8
        sbb     rcx, r9
        sbb     rdx, r10
        sbb     rbp, r11
        sbb     rdi, r12
        sbb     rax, r13
        mov     r14d, r8d
        and     r14d, 1
        sub     r14, 1
        mov     [rsp+NEGM], r14
        mov     r15, r8
        cmovc   r8, rbx
        cmovc   rbx, r15
        mov     r15, r9
        cmovc   r9, rcx
        cmovc   rcx, r15
        mov     r15, r10
        cmovc   r10, rdx
        cmovc   rdx, r15
        mov     r15, r11
        cmovc   r11, rbp
        cmovc   rbp, r15
        mov     r15, r12
        cmovc   r12, rdi
        cmovc   rdi, r15
        mov     r15, r13
        cmovc   r13, rax
        cmovc   rax, r15

// If the other one is below 256, K = n_384 + other instead (K is then
// above n_384 and [K]P = -[k]P or [k]P as before, so NEGM is flipped)

        mov     r14, rbx
        shr     r14, 8
        or      r14, rcx
        or      r14, rdx
        or      r14, rbp
        or      r14, rdi
        or      r14, rax
        mov     r15, 0xecec196accc52973
        add     r15, rbx
        cmp     r14, 1
        cmovc   r8, r15
        mov     r15, 0x581a0db248b0a77a
        cmovc   r9, r15
        mov     r15, 0xc7634d81f4372ddf
        cmovc   r10, r15
        mov     r15, -1
        cmovc   r11, r15
        mov     r15, -1
        cmovc   r12, r15
        mov     r15, -1
        cmovc   r13, r15
        sbb     r15, r15
        xor     [rsp+NEGM], r15

// u = K DIV 2 + 2^383 (K is odd)

        shrd    r8, r9, 1
        shrd    r9, r10, 1
        shrd    r10, r11, 1
        shrd    r11, r12, 1
        shrd    r12, r13, 1
        shr     r13, 1
        bts     r13, 63
        mov     [rsp+24], r8
        mov     [rsp+32], r9
        mov     [rsp+40], r10
        mov     [rsp+48], r11
        mov     [rsp+56], r12
        mov     [rsp+64], r13

// The 64 digit bytes

        lea     rdi, [rsp+DIG]
        lea     rsi, [rsp+U]
        CFI_CALL(Lp384_jscalarmul_digits)

// The table, at the scale F, from the input point

        lea     rdi, [rsp+TABA]
        mov     rsi, [rsp+PTR]
        lea     rdx, [rsp+TABB]
        lea     rcx, [rsp+FSCALE]
        CFI_CALL(Lp384_jscalarmul_table)

// The byte planes of the table, then the lookups of digits 32..63

        lea     rdi, [rsp+TABB]
        lea     rsi, [rsp+TABA]
        CFI_CALL(Lp384_jscalarmul_planes)
        lea     rdi, [rsp+TABA]
        lea     rsi, [rsp+TABB]
        lea     rdx, [rsp+104]
        CFI_CALL(Lp384_jscalarmul_select)

// The start: the entry of digit 63 (positive) with Z = 1

        lea     rdi, [rsp+STATE]
        lea     rsi, [rsp+3424]
        lea     rdx, [rsp+FSCALE]
        CFI_CALL(Lp384_jscalarmul_start)

// Windows 62..32

        lea     rdi, [rsp+STATE]
        lea     rsi, [rsp+TABA]
        lea     rdx, [rsp+104]
        mov     ecx, 31
        CFI_CALL(Lp384_jscalarmul_windows)

// The lookups of digits 0..31, then windows 31..0

        lea     rdi, [rsp+TABA]
        lea     rsi, [rsp+TABB]
        lea     rdx, [rsp+DIG]
        CFI_CALL(Lp384_jscalarmul_select)
        lea     rdi, [rsp+STATE]
        lea     rsi, [rsp+TABA]
        lea     rdx, [rsp+DIG]
        mov     ecx, 32
        CFI_CALL(Lp384_jscalarmul_windows)

// The end: the output (X, Y, Z * F) with Y = N / 2, negated unless NEGM

        mov     rdi, [rsp+RES]
        lea     rsi, [rsp+STATE]
        lea     rdx, [rsp+FSCALE]
        mov     rcx, [rsp+NEGM]
        CFI_CALL(Lp384_jscalarmul_end)

// Restore stack and registers and return

        CFI_INC_RSP(NSPACE)
        CFI_POP(rbx)
        CFI_POP(rbp)
        CFI_POP(r12)
        CFI_POP(r13)
        CFI_POP(r14)
        CFI_POP(r15)
        CFI_RET

#if WINDOWS_ABI
S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p384_jscalarmul)
#endif

// ****************************************************************************
// Local routine: the 64 digit bytes. Arguments: rdi = output (64 bytes),
// rsi = u (6 words). Byte i, for h = (u >> 6 i) AND 63, is the table index
// (h AND 31) XOR (h < 32 ? 31 : 0) plus 128 if h < 32 (digit 2 h - 63 < 0).
// The loop keeps u >> 6 i in r8, r9, r10, r11, rbx, rbp.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_digits)

Lp384_jscalarmul_digits:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        mov     r8, [rsi]
        mov     r9, [rsi+8]
        mov     r10, [rsi+16]
        mov     r11, [rsi+24]
        mov     rbx, [rsi+32]
        mov     rbp, [rsi+40]
        xor     esi, esi
Lp384_jscalarmul_digits_loop:
        mov     eax, r8d
        and     eax, 63
        mov     ecx, eax
        shr     ecx, 5
        sub     ecx, 1
        mov     edx, ecx
        and     edx, 31
        xor     eax, edx
        and     eax, 31
        and     ecx, 128
        or      eax, ecx
        mov     [rdi+rsi], al
        shrd    r8, r9, 6
        shrd    r9, r10, 6
        shrd    r10, r11, 6
        shrd    r11, rbx, 6
        shrd    rbx, rbp, 6
        shr     rbp, 6
        add     rsi, 1
        cmp     rsi, 64
        jne     Lp384_jscalarmul_digits_loop
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_digits)

// ****************************************************************************
// Local routine: the table. Arguments: rdi = the table (entry i = (2i+1)P
// at rdi + 96 * i: X at + 0, 2Y at + 48), rsi = the input point (x, y, z),
// rdx = 3072 bytes of temporaries, rcx = the scale F (6 words). With the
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
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_DEC_RSP(8)
        mov     rbx, rsi
        mov     rbp, rdi
        mov     r12, rdx
        mov     r13, rcx
// The constant 2 (for u = 2 * y as a multiplication, whatever y is)
        mov     qword ptr [r12+3024], 2
        mov     qword ptr [r12+3032], 0
        mov     qword ptr [r12+3040], 0
        mov     qword ptr [r12+3048], 0
        mov     qword ptr [r12+3056], 0
        mov     qword ptr [r12+3064], 0
// tz2 = sqr(z)
        lea     rdi, [r12]
        lea     rsi, [rbx+96]
        CFI_CALL(Lp384_jscalarmul_sqr)
// tu = mul(y, two)
        lea     rdi, [r12+48]
        lea     rsi, [rbx+48]
        lea     rdx, [r12+3024]
        CFI_CALL(Lp384_jscalarmul_mul)
// tz4 = sqr(tz2)
        lea     rdi, [r12+96]
        lea     rsi, [r12]
        CFI_CALL(Lp384_jscalarmul_sqr)
// txx = sqr(x)
        lea     rdi, [r12]
        lea     rsi, [rbx]
        CFI_CALL(Lp384_jscalarmul_sqr)
// tg = sqr(tu)
        lea     rdi, [r12+144]
        lea     rsi, [r12+48]
        CFI_CALL(Lp384_jscalarmul_sqr)
// tl0 = sub(txx, tz4)
        lea     rdi, [r12+192]
        lea     rsi, [r12]
        lea     rdx, [r12+96]
        CFI_CALL(Lp384_jscalarmul_sub)
// tl = triple(tl0)
        lea     rdi, [r12]
        lea     rsi, [r12+192]
        CFI_CALL(Lp384_jscalarmul_triple)
// tb = mul(tg, x)
        lea     rdi, [r12+96]
        lea     rsi, [r12+144]
        lea     rdx, [rbx]
        CFI_CALL(Lp384_jscalarmul_mul)
// tll = sqr(tl)
        lea     rdi, [r12+192]
        lea     rsi, [r12]
        CFI_CALL(Lp384_jscalarmul_sqr)
// tX0 = sub(tll, tb)
        lea     rdi, [r12+240]
        lea     rsi, [r12+192]
        lea     rdx, [r12+96]
        CFI_CALL(Lp384_jscalarmul_sub)
// tX = sub(tX0, tb)
        lea     rdi, [r12+192]
        lea     rsi, [r12+240]
        lea     rdx, [r12+96]
        CFI_CALL(Lp384_jscalarmul_sub)
// tm = sub(tb, tX)
        lea     rdi, [r12+240]
        lea     rsi, [r12+96]
        lea     rdx, [r12+192]
        CFI_CALL(Lp384_jscalarmul_sub)
// th = sub(tX, tb)
        lea     rdi, [r12+288]
        lea     rsi, [r12+192]
        lea     rdx, [r12+96]
        CFI_CALL(Lp384_jscalarmul_sub)
// tlm = mul(tl, tm)
        lea     rdi, [r12+192]
        lea     rsi, [r12]
        lea     rdx, [r12+240]
        CFI_CALL(Lp384_jscalarmul_mul)
// th2 = sqr(th)
        lea     rdi, [r12]
        lea     rsi, [r12+288]
        CFI_CALL(Lp384_jscalarmul_sqr)
// tgg = sqr(tg)
        lea     rdi, [r12+240]
        lea     rsi, [r12+144]
        CFI_CALL(Lp384_jscalarmul_sqr)
// tx1a = mul(tb, th2)
        lea     rdi, [r12+144]
        lea     rsi, [r12+96]
        lea     rdx, [r12]
        CFI_CALL(Lp384_jscalarmul_mul)
// ts = sub(tlm, tgg)
        lea     rdi, [r12+96]
        lea     rsi, [r12+192]
        lea     rdx, [r12+240]
        CFI_CALL(Lp384_jscalarmul_sub)
// tss = sqr(ts)
        lea     rdi, [r12+192]
        lea     rsi, [r12+96]
        CFI_CALL(Lp384_jscalarmul_sqr)
// th3 = mul(th, th2)
        lea     rdi, [r12+336]
        lea     rsi, [r12+288]
        lea     rdx, [r12]
        CFI_CALL(Lp384_jscalarmul_mul)
// tA0 = sub(tss, tx1a)
        lea     rdi, [r12]
        lea     rsi, [r12+192]
        lea     rdx, [r12+144]
        CFI_CALL(Lp384_jscalarmul_sub)
// tA1 = sub(tA0, tx1a)
        lea     rdi, [r12+192]
        lea     rsi, [r12]
        lea     rdx, [r12+144]
        CFI_CALL(Lp384_jscalarmul_sub)
// tXa = sub(tA1, th3)
        lea     rdi, [r12]
        lea     rsi, [r12+192]
        lea     rdx, [r12+336]
        CFI_CALL(Lp384_jscalarmul_sub)
// ts2 = add(ts, ts)
        lea     rdi, [r12+192]
        lea     rsi, [r12+96]
        lea     rdx, [r12+96]
        CFI_CALL(Lp384_jscalarmul_add)
// tda = sub(tXa, tx1a)
        lea     rdi, [r12+384]
        lea     rsi, [r12]
        lea     rdx, [r12+144]
        CFI_CALL(Lp384_jscalarmul_sub)
// tn1a = mul(tgg, th3)
        lea     rdi, [r12+432]
        lea     rsi, [r12+240]
        lea     rdx, [r12+336]
        CFI_CALL(Lp384_jscalarmul_mul)
// tsd = mul(ts2, tda)
        lea     rdi, [r12+240]
        lea     rsi, [r12+192]
        lea     rdx, [r12+384]
        CFI_CALL(Lp384_jscalarmul_mul)
// tNa = add(tsd, tn1a)
        lea     rdi, [r12+192]
        lea     rsi, [r12+240]
        lea     rdx, [r12+432]
        CFI_CALL(Lp384_jscalarmul_add)
// tea = sub(tda, th3)
        lea     rdi, [r12+240]
        lea     rsi, [r12+384]
        lea     rdx, [r12+336]
        CFI_CALL(Lp384_jscalarmul_sub)
// tLa = dot(tda, tea, ts, tNa)
        lea     rdi, [r12+336]
        lea     rsi, [r12+384]
        lea     rdx, [r12+240]
        lea     rcx, [r12+96]
        lea     r8, [r12+192]
        CFI_CALL(Lp384_jscalarmul_dot)
// tg0 = sqr(tNa)
        lea     rdi, [r12+96]
        lea     rsi, [r12+192]
        CFI_CALL(Lp384_jscalarmul_sqr)
// tb0 = mul(tXa, tg0)
        lea     rdi, [r12+240]
        lea     rsi, [r12]
        lea     rdx, [r12+96]
        CFI_CALL(Lp384_jscalarmul_mul)
// tq0 = sqr(tLa)
        lea     rdi, [r12+384]
        lea     rsi, [r12+336]
        CFI_CALL(Lp384_jscalarmul_sqr)
// tXb0 = sub(tq0, tb0)
        lea     rdi, [r12+480]
        lea     rsi, [r12+384]
        lea     rdx, [r12+240]
        CFI_CALL(Lp384_jscalarmul_sub)
// tX1 = sub(tXb0, tb0)
        lea     rdi, [r12+384]
        lea     rsi, [r12+480]
        lea     rdx, [r12+240]
        CFI_CALL(Lp384_jscalarmul_sub)
// tD0 = sub(tX1, tb0)
        lea     rdi, [r12+480]
        lea     rsi, [r12+384]
        lea     rdx, [r12+240]
        CFI_CALL(Lp384_jscalarmul_sub)
// tN1 = sqr2dot(tg0, tLa, tD0)
        lea     rdi, [r12+240]
        lea     rsi, [r12+96]
        lea     rdx, [r12+336]
        lea     rcx, [r12+480]
        CFI_CALL(Lp384_jscalarmul_sqr2dot)
// tL1 = dotsq(tLa, tN1, tD0)
        lea     rdi, [r12+96]
        lea     rsi, [r12+336]
        lea     rdx, [r12+240]
        lea     rcx, [r12+480]
        CFI_CALL(Lp384_jscalarmul_dotsq)
// tg1 = sqr(tN1)
        lea     rdi, [r12+336]
        lea     rsi, [r12+240]
        CFI_CALL(Lp384_jscalarmul_sqr)
// tb1 = mul(tX1, tg1)
        lea     rdi, [r12+480]
        lea     rsi, [r12+384]
        lea     rdx, [r12+336]
        CFI_CALL(Lp384_jscalarmul_mul)
// tq1 = sqr(tL1)
        lea     rdi, [r12+384]
        lea     rsi, [r12+96]
        CFI_CALL(Lp384_jscalarmul_sqr)
// tXb1 = sub(tq1, tb1)
        lea     rdi, [r12+528]
        lea     rsi, [r12+384]
        lea     rdx, [r12+480]
        CFI_CALL(Lp384_jscalarmul_sub)
// tX2 = sub(tXb1, tb1)
        lea     rdi, [r12+384]
        lea     rsi, [r12+528]
        lea     rdx, [r12+480]
        CFI_CALL(Lp384_jscalarmul_sub)
// tLL1 = add(tL1, tL1)
        lea     rdi, [r12+528]
        lea     rsi, [r12+96]
        lea     rdx, [r12+96]
        CFI_CALL(Lp384_jscalarmul_add)
// tD1 = sub(tX2, tb1)
        lea     rdi, [r12+576]
        lea     rsi, [r12+384]
        lea     rdx, [r12+480]
        CFI_CALL(Lp384_jscalarmul_sub)
// tLD1 = mul(tLL1, tD1)
        lea     rdi, [r12+624]
        lea     rsi, [r12+528]
        lea     rdx, [r12+576]
        CFI_CALL(Lp384_jscalarmul_mul)
// tgg1 = sqr(tg1)
        lea     rdi, [r12+528]
        lea     rsi, [r12+336]
        CFI_CALL(Lp384_jscalarmul_sqr)
// tN2 = add(tLD1, tgg1)
        lea     rdi, [r12+336]
        lea     rsi, [r12+624]
        lea     rdx, [r12+528]
        CFI_CALL(Lp384_jscalarmul_add)
// tL2 = dotsq(tL1, tN2, tD1)
        lea     rdi, [r12+624]
        lea     rsi, [r12+96]
        lea     rdx, [r12+336]
        lea     rcx, [r12+576]
        CFI_CALL(Lp384_jscalarmul_dotsq)
// tg2 = sqr(tN2)
        lea     rdi, [r12+96]
        lea     rsi, [r12+336]
        CFI_CALL(Lp384_jscalarmul_sqr)
// tb2 = mul(tX2, tg2)
        lea     rdi, [r12+576]
        lea     rsi, [r12+384]
        lea     rdx, [r12+96]
        CFI_CALL(Lp384_jscalarmul_mul)
// tq2 = sqr(tL2)
        lea     rdi, [r12+672]
        lea     rsi, [r12+624]
        CFI_CALL(Lp384_jscalarmul_sqr)
// tq = mul(tNa, tN1)
        lea     rdi, [r12+720]
        lea     rsi, [r12+192]
        lea     rdx, [r12+240]
        CFI_CALL(Lp384_jscalarmul_mul)
// tXb2 = sub(tq2, tb2)
        lea     rdi, [r12+240]
        lea     rsi, [r12+672]
        lea     rdx, [r12+576]
        CFI_CALL(Lp384_jscalarmul_sub)
// tX3 = sub(tXb2, tb2)
        lea     rdi, [r12+672]
        lea     rsi, [r12+240]
        lea     rdx, [r12+576]
        CFI_CALL(Lp384_jscalarmul_sub)
// tD2 = sub(tX3, tb2)
        lea     rdi, [r12+240]
        lea     rsi, [r12+672]
        lea     rdx, [r12+576]
        CFI_CALL(Lp384_jscalarmul_sub)
// tN3 = sqr2dot(tg2, tL2, tD2)
        lea     rdi, [r12+576]
        lea     rsi, [r12+96]
        lea     rdx, [r12+624]
        lea     rcx, [r12+240]
        CFI_CALL(Lp384_jscalarmul_sqr2dot)
// tqq = sqr(tq)
        lea     rdi, [r12+96]
        lea     rsi, [r12+720]
        CFI_CALL(Lp384_jscalarmul_sqr)
// te1 = mul(tx1a, tqq)
        lea     rdi, [r12+768]
        lea     rsi, [r12+144]
        lea     rdx, [r12+96]
        CFI_CALL(Lp384_jscalarmul_mul)
// te3 = mul(tXa, tqq)
        lea     rdi, [r12+144]
        lea     rsi, [r12]
        lea     rdx, [r12+96]
        CFI_CALL(Lp384_jscalarmul_mul)
// tmm = mul(tN2, tN3)
        lea     rdi, [r12]
        lea     rsi, [r12+336]
        lea     rdx, [r12+576]
        CFI_CALL(Lp384_jscalarmul_mul)
// tH1 = sub(tb1, te1)
        lea     rdi, [r12+816]
        lea     rsi, [r12+480]
        lea     rdx, [r12+768]
        CFI_CALL(Lp384_jscalarmul_sub)
// tH2 = sub(tX2, te1)
        lea     rdi, [r12+864]
        lea     rsi, [r12+384]
        lea     rdx, [r12+768]
        CFI_CALL(Lp384_jscalarmul_sub)
// tH3 = sub(tX2, te3)
        lea     rdi, [r12+912]
        lea     rsi, [r12+384]
        lea     rdx, [r12+144]
        CFI_CALL(Lp384_jscalarmul_sub)
// taa = mul(tH1, tH3)
        lea     rdi, [r12+960]
        lea     rsi, [r12+816]
        lea     rdx, [r12+912]
        CFI_CALL(Lp384_jscalarmul_mul)
// tvv = mul(tH2, tmm)
        lea     rdi, [r12+1008]
        lea     rsi, [r12+864]
        lea     rdx, [r12]
        CFI_CALL(Lp384_jscalarmul_mul)
// tf0 = mul(taa, tvv)
        lea     rdi, [r12+1056]
        lea     rsi, [r12+960]
        lea     rdx, [r12+1008]
        CFI_CALL(Lp384_jscalarmul_mul)
// tqqq = mul(tq, tqq)
        lea     rdi, [r12+1104]
        lea     rsi, [r12+720]
        lea     rdx, [r12+96]
        CFI_CALL(Lp384_jscalarmul_mul)
// tf = add(tf0, tf0)
        lea     rdi, [r12+96]
        lea     rsi, [r12+1056]
        lea     rdx, [r12+1056]
        CFI_CALL(Lp384_jscalarmul_add)
// tff = sqr(tf)
        lea     rdi, [r12+1056]
        lea     rsi, [r12+96]
        CFI_CALL(Lp384_jscalarmul_sqr)
// tu1 = mul(tn1a, tqqq)
        lea     rdi, [r12+1152]
        lea     rsi, [r12+432]
        lea     rdx, [r12+1104]
        CFI_CALL(Lp384_jscalarmul_mul)
// tfff = mul(tf, tff)
        lea     rdi, [r12+432]
        lea     rsi, [r12+96]
        lea     rdx, [r12+1056]
        CFI_CALL(Lp384_jscalarmul_mul)
// tx1b = mul(te1, tff)
        lea     rdi, [r12+1200]
        lea     rsi, [r12+768]
        lea     rdx, [r12+1056]
        CFI_CALL(Lp384_jscalarmul_mul)
// tn1b = mul(tu1, tfff)
        lea     rdi, [r12+768]
        lea     rsi, [r12+1152]
        lea     rdx, [r12+432]
        CFI_CALL(Lp384_jscalarmul_mul)
// tc6 = mul(tb1, tff)
        lea     rdi, [r12+1248]
        lea     rsi, [r12+480]
        lea     rdx, [r12+1056]
        CFI_CALL(Lp384_jscalarmul_mul)
// tl1 = mul(tH3, tvv)
        lea     rdi, [r12+480]
        lea     rsi, [r12+912]
        lea     rdx, [r12+1008]
        CFI_CALL(Lp384_jscalarmul_mul)
// (tx7b, tn7b, tx5b, tn5b) = conj(tgg1, tu1, tl1, tc6, tx1b, tn1b)
        lea     rdi, [r12+1296]
        lea     rsi, [r12+1392]
        lea     rdx, [r12+528]
        lea     rcx, [r12+1152]
        lea     r8, [r12+480]
        lea     r9, [r12+1248]
        lea     r10, [r12+1200]
        lea     r11, [r12+768]
        CFI_CALL(Lp384_jscalarmul_conj)
// tu3a = mul(tNa, tqqq)
        lea     rdi, [r12+480]
        lea     rsi, [r12+192]
        lea     rdx, [r12+1104]
        CFI_CALL(Lp384_jscalarmul_mul)
// tu3 = neg(tu3a)
        lea     rdi, [r12+192]
        lea     rsi, [r12+480]
        CFI_CALL(Lp384_jscalarmul_neg)
// tx3b = mul(te3, tff)
        lea     rdi, [r12+480]
        lea     rsi, [r12+144]
        lea     rdx, [r12+1056]
        CFI_CALL(Lp384_jscalarmul_mul)
// tn3b = mul(tu3, tfff)
        lea     rdi, [r12+144]
        lea     rsi, [r12+192]
        lea     rdx, [r12+432]
        CFI_CALL(Lp384_jscalarmul_mul)
// tc12 = mul(tX2, tff)
        lea     rdi, [r12+432]
        lea     rsi, [r12+384]
        lea     rdx, [r12+1056]
        CFI_CALL(Lp384_jscalarmul_mul)
// tl2 = mul(tmm, taa)
        lea     rdi, [r12+384]
        lea     rsi, [r12]
        lea     rdx, [r12+960]
        CFI_CALL(Lp384_jscalarmul_mul)
// tl3 = mul(tH1, tvv)
        lea     rdi, [r12]
        lea     rsi, [r12+816]
        lea     rdx, [r12+1008]
        CFI_CALL(Lp384_jscalarmul_mul)
// tu12 = neg(tN2)
        lea     rdi, [r12+528]
        lea     rsi, [r12+336]
        CFI_CALL(Lp384_jscalarmul_neg)
// (tx13b, tn13b, tx11b, tn11b) = conj(tu12, tu1, tl2, tc12, tx1b, tn1b)
        lea     rdi, [r12+1008]
        lea     rsi, [r12+1488]
        lea     rdx, [r12+528]
        lea     rcx, [r12+1152]
        lea     r8, [r12+384]
        lea     r9, [r12+432]
        lea     r10, [r12+1200]
        lea     r11, [r12+768]
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx15b, tn15b, tx9b, tn9b) = conj(tu12, tu3, tl3, tc12, tx3b, tn3b)
        lea     rdi, [r12+336]
        lea     rsi, [r12+1104]
        lea     rdx, [r12+528]
        lea     rcx, [r12+192]
        lea     r8, [r12]
        lea     r9, [r12+432]
        lea     r10, [r12+480]
        lea     r11, [r12+144]
        CFI_CALL(Lp384_jscalarmul_conj)
// tr0 = mul(tH2, taa)
        lea     rdi, [r12]
        lea     rsi, [r12+864]
        lea     rdx, [r12+960]
        CFI_CALL(Lp384_jscalarmul_mul)
// tg3 = sqr(tN3)
        lea     rdi, [r12+192]
        lea     rsi, [r12+576]
        CFI_CALL(Lp384_jscalarmul_sqr)
// tb3 = mul(tX3, tg3)
        lea     rdi, [r12+432]
        lea     rsi, [r12+672]
        lea     rdx, [r12+192]
        CFI_CALL(Lp384_jscalarmul_mul)
// tr = add(tr0, tr0)
        lea     rdi, [r12+528]
        lea     rsi, [r12]
        lea     rdx, [r12]
        CFI_CALL(Lp384_jscalarmul_add)
// trr = sqr(tr)
        lea     rdi, [r12]
        lea     rsi, [r12+528]
        CFI_CALL(Lp384_jscalarmul_sqr)
// te24 = mul(tb3, trr)
        lea     rdi, [r12+672]
        lea     rsi, [r12+432]
        lea     rdx, [r12]
        CFI_CALL(Lp384_jscalarmul_mul)
// tL3 = dotsq(tL2, tN3, tD2)
        lea     rdi, [r12+816]
        lea     rsi, [r12+624]
        lea     rdx, [r12+576]
        lea     rcx, [r12+240]
        CFI_CALL(Lp384_jscalarmul_dotsq)
// td0 = sub(te24, tx1b)
        lea     rdi, [r12+240]
        lea     rsi, [r12+672]
        lea     rdx, [r12+1200]
        CFI_CALL(Lp384_jscalarmul_sub)
// td1 = sub(te24, tx3b)
        lea     rdi, [r12+576]
        lea     rsi, [r12+672]
        lea     rdx, [r12+480]
        CFI_CALL(Lp384_jscalarmul_sub)
// ta1 = mul(td0, td1)
        lea     rdi, [r12+624]
        lea     rsi, [r12+240]
        lea     rdx, [r12+576]
        CFI_CALL(Lp384_jscalarmul_mul)
// tq3 = sqr(tL3)
        lea     rdi, [r12+864]
        lea     rsi, [r12+816]
        CFI_CALL(Lp384_jscalarmul_sqr)
// td2 = sub(te24, tx5b)
        lea     rdi, [r12+912]
        lea     rsi, [r12+672]
        lea     rdx, [r12+1392]
        CFI_CALL(Lp384_jscalarmul_sub)
// ta2 = mul(ta1, td2)
        lea     rdi, [r12+960]
        lea     rsi, [r12+624]
        lea     rdx, [r12+912]
        CFI_CALL(Lp384_jscalarmul_mul)
// tXb3 = sub(tq3, tb3)
        lea     rdi, [r12+1248]
        lea     rsi, [r12+864]
        lea     rdx, [r12+432]
        CFI_CALL(Lp384_jscalarmul_sub)
// tX4 = sub(tXb3, tb3)
        lea     rdi, [r12+864]
        lea     rsi, [r12+1248]
        lea     rdx, [r12+432]
        CFI_CALL(Lp384_jscalarmul_sub)
// te48 = mul(tX4, trr)
        lea     rdi, [r12+1248]
        lea     rsi, [r12+864]
        lea     rdx, [r12]
        CFI_CALL(Lp384_jscalarmul_mul)
// td3 = sub(te24, tx7b)
        lea     rdi, [r12+1584]
        lea     rsi, [r12+672]
        lea     rdx, [r12+1296]
        CFI_CALL(Lp384_jscalarmul_sub)
// ta3 = mul(ta2, td3)
        lea     rdi, [r12+1632]
        lea     rsi, [r12+960]
        lea     rdx, [r12+1584]
        CFI_CALL(Lp384_jscalarmul_mul)
// td4 = sub(te48, tx1b)
        lea     rdi, [r12+1680]
        lea     rsi, [r12+1248]
        lea     rdx, [r12+1200]
        CFI_CALL(Lp384_jscalarmul_sub)
// ta4 = mul(ta3, td4)
        lea     rdi, [r12+1728]
        lea     rsi, [r12+1632]
        lea     rdx, [r12+1680]
        CFI_CALL(Lp384_jscalarmul_mul)
// td5 = sub(te48, tx3b)
        lea     rdi, [r12+1776]
        lea     rsi, [r12+1248]
        lea     rdx, [r12+480]
        CFI_CALL(Lp384_jscalarmul_sub)
// td10 = sub(te48, tx13b)
        lea     rdi, [r12+1824]
        lea     rsi, [r12+1248]
        lea     rdx, [r12+1008]
        CFI_CALL(Lp384_jscalarmul_sub)
// td11 = sub(te48, tx15b)
        lea     rdi, [r12+1872]
        lea     rsi, [r12+1248]
        lea     rdx, [r12+336]
        CFI_CALL(Lp384_jscalarmul_sub)
// ta5 = mul(ta4, td5)
        lea     rdi, [r12+1920]
        lea     rsi, [r12+1728]
        lea     rdx, [r12+1776]
        CFI_CALL(Lp384_jscalarmul_mul)
// tbs10 = mul(td11, td10)
        lea     rdi, [r12+1968]
        lea     rsi, [r12+1872]
        lea     rdx, [r12+1824]
        CFI_CALL(Lp384_jscalarmul_mul)
// td6 = sub(te48, tx5b)
        lea     rdi, [r12+2016]
        lea     rsi, [r12+1248]
        lea     rdx, [r12+1392]
        CFI_CALL(Lp384_jscalarmul_sub)
// td9 = sub(te48, tx11b)
        lea     rdi, [r12+2064]
        lea     rsi, [r12+1248]
        lea     rdx, [r12+1488]
        CFI_CALL(Lp384_jscalarmul_sub)
// ta6 = mul(ta5, td6)
        lea     rdi, [r12+2112]
        lea     rsi, [r12+1920]
        lea     rdx, [r12+2016]
        CFI_CALL(Lp384_jscalarmul_mul)
// tbs9 = mul(tbs10, td9)
        lea     rdi, [r12+2160]
        lea     rsi, [r12+1968]
        lea     rdx, [r12+2064]
        CFI_CALL(Lp384_jscalarmul_mul)
// td7 = sub(te48, tx7b)
        lea     rdi, [r12+2208]
        lea     rsi, [r12+1248]
        lea     rdx, [r12+1296]
        CFI_CALL(Lp384_jscalarmul_sub)
// td8 = sub(te48, tx9b)
        lea     rdi, [r12+2256]
        lea     rsi, [r12+1248]
        lea     rdx, [r12+1104]
        CFI_CALL(Lp384_jscalarmul_sub)
// ta7 = mul(ta6, td7)
        lea     rdi, [r12+2304]
        lea     rsi, [r12+2112]
        lea     rdx, [r12+2208]
        CFI_CALL(Lp384_jscalarmul_mul)
// tbs8 = mul(tbs9, td8)
        lea     rdi, [r12+2352]
        lea     rsi, [r12+2160]
        lea     rdx, [r12+2256]
        CFI_CALL(Lp384_jscalarmul_mul)
// ta8 = mul(ta7, td8)
        lea     rdi, [r12+2400]
        lea     rsi, [r12+2304]
        lea     rdx, [r12+2256]
        CFI_CALL(Lp384_jscalarmul_mul)
// tbs7 = mul(tbs8, td7)
        lea     rdi, [r12+2256]
        lea     rsi, [r12+2352]
        lea     rdx, [r12+2208]
        CFI_CALL(Lp384_jscalarmul_mul)
// ta9 = mul(ta8, td9)
        lea     rdi, [r12+2208]
        lea     rsi, [r12+2400]
        lea     rdx, [r12+2064]
        CFI_CALL(Lp384_jscalarmul_mul)
// tbs6 = mul(tbs7, td6)
        lea     rdi, [r12+2064]
        lea     rsi, [r12+2256]
        lea     rdx, [r12+2016]
        CFI_CALL(Lp384_jscalarmul_mul)
// ta10 = mul(ta9, td10)
        lea     rdi, [r12+2016]
        lea     rsi, [r12+2208]
        lea     rdx, [r12+1824]
        CFI_CALL(Lp384_jscalarmul_mul)
// tbs5 = mul(tbs6, td5)
        lea     rdi, [r12+1824]
        lea     rsi, [r12+2064]
        lea     rdx, [r12+1776]
        CFI_CALL(Lp384_jscalarmul_mul)
// ta11 = mul(ta10, td11)
        lea     rdi, [r12+1776]
        lea     rsi, [r12+2016]
        lea     rdx, [r12+1872]
        CFI_CALL(Lp384_jscalarmul_mul)
// tbs4 = mul(tbs5, td4)
        lea     rdi, [r12+2448]
        lea     rsi, [r12+1824]
        lea     rdx, [r12+1680]
        CFI_CALL(Lp384_jscalarmul_mul)
// tg3f = add(ta11, ta11)
        lea     rdi, [r12+1680]
        lea     rsi, [r12+1776]
        lea     rdx, [r12+1776]
        CFI_CALL(Lp384_jscalarmul_add)
// tbs3 = mul(tbs4, td3)
        lea     rdi, [r12+1776]
        lea     rsi, [r12+2448]
        lea     rdx, [r12+1584]
        CFI_CALL(Lp384_jscalarmul_mul)
// tg3ff = sqr(tg3f)
        lea     rdi, [r12+1584]
        lea     rsi, [r12+1680]
        CFI_CALL(Lp384_jscalarmul_sqr)
// tLL3 = add(tL3, tL3)
        lea     rdi, [r12+2496]
        lea     rsi, [r12+816]
        lea     rdx, [r12+816]
        CFI_CALL(Lp384_jscalarmul_add)
// tD3 = sub(tX4, tb3)
        lea     rdi, [r12+816]
        lea     rsi, [r12+864]
        lea     rdx, [r12+432]
        CFI_CALL(Lp384_jscalarmul_sub)
// tLD3 = mul(tLL3, tD3)
        lea     rdi, [r12+432]
        lea     rsi, [r12+2496]
        lea     rdx, [r12+816]
        CFI_CALL(Lp384_jscalarmul_mul)
// tgg3 = sqr(tg3)
        lea     rdi, [r12+816]
        lea     rsi, [r12+192]
        CFI_CALL(Lp384_jscalarmul_sqr)
// trrr = mul(tr, trr)
        lea     rdi, [r12+192]
        lea     rsi, [r12+528]
        lea     rdx, [r12]
        CFI_CALL(Lp384_jscalarmul_mul)
// tg3fff = mul(tg3f, tg3ff)
        lea     rdi, [r12]
        lea     rsi, [r12+1680]
        lea     rdx, [r12+1584]
        CFI_CALL(Lp384_jscalarmul_mul)
// tbs2 = mul(tbs3, td2)
        lea     rdi, [r12+528]
        lea     rsi, [r12+1776]
        lea     rdx, [r12+912]
        CFI_CALL(Lp384_jscalarmul_mul)
// tN4 = add(tLD3, tgg3)
        lea     rdi, [r12+864]
        lea     rsi, [r12+432]
        lea     rdx, [r12+816]
        CFI_CALL(Lp384_jscalarmul_add)
// tu48a = mul(tN4, trrr)
        lea     rdi, [r12+432]
        lea     rsi, [r12+864]
        lea     rdx, [r12+192]
        CFI_CALL(Lp384_jscalarmul_mul)
// tu24 = mul(tgg3, trrr)
        lea     rdi, [r12+864]
        lea     rsi, [r12+816]
        lea     rdx, [r12+192]
        CFI_CALL(Lp384_jscalarmul_mul)
// tc24 = mul(te24, tg3ff)
        lea     rdi, [r12+192]
        lea     rsi, [r12+672]
        lea     rdx, [r12+1584]
        CFI_CALL(Lp384_jscalarmul_mul)
// tc48 = mul(te48, tg3ff)
        lea     rdi, [r12+672]
        lea     rsi, [r12+1248]
        lea     rdx, [r12+1584]
        CFI_CALL(Lp384_jscalarmul_mul)
// tx1 = mul(tx1b, tg3ff)
        lea     rdi, [rbp]
        lea     rsi, [r12+1200]
        lea     rdx, [r12+1584]
        CFI_CALL(Lp384_jscalarmul_mul)
// tn1 = mul(tn1b, tg3fff)
        lea     rdi, [rbp+48]
        lea     rsi, [r12+768]
        lea     rdx, [r12]
        CFI_CALL(Lp384_jscalarmul_mul)
// tx3 = mul(tx3b, tg3ff)
        lea     rdi, [rbp+96]
        lea     rsi, [r12+480]
        lea     rdx, [r12+1584]
        CFI_CALL(Lp384_jscalarmul_mul)
// tn3 = mul(tn3b, tg3fff)
        lea     rdi, [rbp+144]
        lea     rsi, [r12+144]
        lea     rdx, [r12]
        CFI_CALL(Lp384_jscalarmul_mul)
// tx5 = mul(tx5b, tg3ff)
        lea     rdi, [rbp+192]
        lea     rsi, [r12+1392]
        lea     rdx, [r12+1584]
        CFI_CALL(Lp384_jscalarmul_mul)
// tn5 = mul(tn5b, tg3fff)
        lea     rdi, [rbp+240]
        lea     rsi, [r12+1440]
        lea     rdx, [r12]
        CFI_CALL(Lp384_jscalarmul_mul)
// tx7 = mul(tx7b, tg3ff)
        lea     rdi, [rbp+288]
        lea     rsi, [r12+1296]
        lea     rdx, [r12+1584]
        CFI_CALL(Lp384_jscalarmul_mul)
// tn7 = mul(tn7b, tg3fff)
        lea     rdi, [rbp+336]
        lea     rsi, [r12+1344]
        lea     rdx, [r12]
        CFI_CALL(Lp384_jscalarmul_mul)
// tx9 = mul(tx9b, tg3ff)
        lea     rdi, [rbp+384]
        lea     rsi, [r12+1104]
        lea     rdx, [r12+1584]
        CFI_CALL(Lp384_jscalarmul_mul)
// tn9 = mul(tn9b, tg3fff)
        lea     rdi, [rbp+432]
        lea     rsi, [r12+1152]
        lea     rdx, [r12]
        CFI_CALL(Lp384_jscalarmul_mul)
// tx11 = mul(tx11b, tg3ff)
        lea     rdi, [rbp+480]
        lea     rsi, [r12+1488]
        lea     rdx, [r12+1584]
        CFI_CALL(Lp384_jscalarmul_mul)
// tn11 = mul(tn11b, tg3fff)
        lea     rdi, [rbp+528]
        lea     rsi, [r12+1536]
        lea     rdx, [r12]
        CFI_CALL(Lp384_jscalarmul_mul)
// tx13 = mul(tx13b, tg3ff)
        lea     rdi, [rbp+576]
        lea     rsi, [r12+1008]
        lea     rdx, [r12+1584]
        CFI_CALL(Lp384_jscalarmul_mul)
// tn13 = mul(tn13b, tg3fff)
        lea     rdi, [rbp+624]
        lea     rsi, [r12+1056]
        lea     rdx, [r12]
        CFI_CALL(Lp384_jscalarmul_mul)
// tx15 = mul(tx15b, tg3ff)
        lea     rdi, [rbp+672]
        lea     rsi, [r12+336]
        lea     rdx, [r12+1584]
        CFI_CALL(Lp384_jscalarmul_mul)
// tn15 = mul(tn15b, tg3fff)
        lea     rdi, [rbp+720]
        lea     rsi, [r12+384]
        lea     rdx, [r12]
        CFI_CALL(Lp384_jscalarmul_mul)
// tk10 = mul(ta9, td11)
        lea     rdi, [r12]
        lea     rsi, [r12+2208]
        lea     rdx, [r12+1872]
        CFI_CALL(Lp384_jscalarmul_mul)
// tk9 = mul(ta8, tbs10)
        lea     rdi, [r12+336]
        lea     rsi, [r12+2400]
        lea     rdx, [r12+1968]
        CFI_CALL(Lp384_jscalarmul_mul)
// tk8 = mul(ta7, tbs9)
        lea     rdi, [r12+480]
        lea     rsi, [r12+2304]
        lea     rdx, [r12+2160]
        CFI_CALL(Lp384_jscalarmul_mul)
// tk7 = mul(ta6, tbs8)
        lea     rdi, [r12+816]
        lea     rsi, [r12+2112]
        lea     rdx, [r12+2352]
        CFI_CALL(Lp384_jscalarmul_mul)
// tk6 = mul(ta5, tbs7)
        lea     rdi, [r12+912]
        lea     rsi, [r12+1920]
        lea     rdx, [r12+2256]
        CFI_CALL(Lp384_jscalarmul_mul)
// tk5 = mul(ta4, tbs6)
        lea     rdi, [r12+1008]
        lea     rsi, [r12+1728]
        lea     rdx, [r12+2064]
        CFI_CALL(Lp384_jscalarmul_mul)
// tk4 = mul(ta3, tbs5)
        lea     rdi, [r12+1104]
        lea     rsi, [r12+1632]
        lea     rdx, [r12+1824]
        CFI_CALL(Lp384_jscalarmul_mul)
// tk3 = mul(ta2, tbs4)
        lea     rdi, [r12+1200]
        lea     rsi, [r12+960]
        lea     rdx, [r12+2448]
        CFI_CALL(Lp384_jscalarmul_mul)
// tk2 = mul(ta1, tbs3)
        lea     rdi, [r12+960]
        lea     rsi, [r12+624]
        lea     rdx, [r12+1776]
        CFI_CALL(Lp384_jscalarmul_mul)
// tk1 = mul(td0, tbs2)
        lea     rdi, [r12+624]
        lea     rsi, [r12+240]
        lea     rdx, [r12+528]
        CFI_CALL(Lp384_jscalarmul_mul)
// tbs1 = mul(tbs2, td1)
        lea     rdi, [r12+240]
        lea     rsi, [r12+528]
        lea     rdx, [r12+576]
        CFI_CALL(Lp384_jscalarmul_mul)
// tu48 = neg(tu48a)
        lea     rdi, [r12+528]
        lea     rsi, [r12+432]
        CFI_CALL(Lp384_jscalarmul_neg)
// (tx63, tn63, tx33, tn33) = conj(tu48, tn15b, ta10, tc48, tx15, tn15)
        lea     rdi, [rbp+2976]
        lea     rsi, [rbp+1536]
        lea     rdx, [r12+528]
        lea     rcx, [r12+384]
        lea     r8, [r12+2016]
        lea     r9, [r12+672]
        lea     r10, [rbp+672]
        lea     r11, [rbp+720]
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx61, tn61, tx35, tn35) = conj(tu48, tn13b, tk10, tc48, tx13, tn13)
        lea     rdi, [rbp+2880]
        lea     rsi, [rbp+1632]
        lea     rdx, [r12+528]
        lea     rcx, [r12+1056]
        lea     r8, [r12]
        lea     r9, [r12+672]
        lea     r10, [rbp+576]
        lea     r11, [rbp+624]
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx59, tn59, tx37, tn37) = conj(tu48, tn11b, tk9, tc48, tx11, tn11)
        lea     rdi, [rbp+2784]
        lea     rsi, [rbp+1728]
        lea     rdx, [r12+528]
        lea     rcx, [r12+1536]
        lea     r8, [r12+336]
        lea     r9, [r12+672]
        lea     r10, [rbp+480]
        lea     r11, [rbp+528]
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx57, tn57, tx39, tn39) = conj(tu48, tn9b, tk8, tc48, tx9, tn9)
        lea     rdi, [rbp+2688]
        lea     rsi, [rbp+1824]
        lea     rdx, [r12+528]
        lea     rcx, [r12+1152]
        lea     r8, [r12+480]
        lea     r9, [r12+672]
        lea     r10, [rbp+384]
        lea     r11, [rbp+432]
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx55, tn55, tx41, tn41) = conj(tu48, tn7b, tk7, tc48, tx7, tn7)
        lea     rdi, [rbp+2592]
        lea     rsi, [rbp+1920]
        lea     rdx, [r12+528]
        lea     rcx, [r12+1344]
        lea     r8, [r12+816]
        lea     r9, [r12+672]
        lea     r10, [rbp+288]
        lea     r11, [rbp+336]
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx53, tn53, tx43, tn43) = conj(tu48, tn5b, tk6, tc48, tx5, tn5)
        lea     rdi, [rbp+2496]
        lea     rsi, [rbp+2016]
        lea     rdx, [r12+528]
        lea     rcx, [r12+1440]
        lea     r8, [r12+912]
        lea     r9, [r12+672]
        lea     r10, [rbp+192]
        lea     r11, [rbp+240]
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx51, tn51, tx45, tn45) = conj(tu48, tn3b, tk5, tc48, tx3, tn3)
        lea     rdi, [rbp+2400]
        lea     rsi, [rbp+2112]
        lea     rdx, [r12+528]
        lea     rcx, [r12+144]
        lea     r8, [r12+1008]
        lea     r9, [r12+672]
        lea     r10, [rbp+96]
        lea     r11, [rbp+144]
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx49, tn49, tx47, tn47) = conj(tu48, tn1b, tk4, tc48, tx1, tn1)
        lea     rdi, [rbp+2304]
        lea     rsi, [rbp+2208]
        lea     rdx, [r12+528]
        lea     rcx, [r12+768]
        lea     r8, [r12+1104]
        lea     r9, [r12+672]
        lea     r10, [rbp]
        lea     r11, [rbp+48]
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx31, tn31, tx17, tn17) = conj(tu24, tn7b, tk3, tc24, tx7, tn7)
        lea     rdi, [rbp+1440]
        lea     rsi, [rbp+768]
        lea     rdx, [r12+864]
        lea     rcx, [r12+1344]
        lea     r8, [r12+1200]
        lea     r9, [r12+192]
        lea     r10, [rbp+288]
        lea     r11, [rbp+336]
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx29, tn29, tx19, tn19) = conj(tu24, tn5b, tk2, tc24, tx5, tn5)
        lea     rdi, [rbp+1344]
        lea     rsi, [rbp+864]
        lea     rdx, [r12+864]
        lea     rcx, [r12+1440]
        lea     r8, [r12+960]
        lea     r9, [r12+192]
        lea     r10, [rbp+192]
        lea     r11, [rbp+240]
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx27, tn27, tx21, tn21) = conj(tu24, tn3b, tk1, tc24, tx3, tn3)
        lea     rdi, [rbp+1248]
        lea     rsi, [rbp+960]
        lea     rdx, [r12+864]
        lea     rcx, [r12+144]
        lea     r8, [r12+624]
        lea     r9, [r12+192]
        lea     r10, [rbp+96]
        lea     r11, [rbp+144]
        CFI_CALL(Lp384_jscalarmul_conj)
// (tx25, tn25, tx23, tn23) = conj(tu24, tn1b, tbs1, tc24, tx1, tn1)
        lea     rdi, [rbp+1152]
        lea     rsi, [rbp+1056]
        lea     rdx, [r12+864]
        lea     rcx, [r12+768]
        lea     r8, [r12+240]
        lea     r9, [r12+192]
        lea     r10, [rbp]
        lea     r11, [rbp+48]
        CFI_CALL(Lp384_jscalarmul_conj)
// tF1 = mul(tu, th)
        lea     rdi, [r12]
        lea     rsi, [r12+48]
        lea     rdx, [r12+288]
        CFI_CALL(Lp384_jscalarmul_mul)
// tF2 = mul(tF1, tq)
        lea     rdi, [r12+48]
        lea     rsi, [r12]
        lea     rdx, [r12+720]
        CFI_CALL(Lp384_jscalarmul_mul)
// tF3 = mul(tF2, tf)
        lea     rdi, [r12]
        lea     rsi, [r12+48]
        lea     rdx, [r12+96]
        CFI_CALL(Lp384_jscalarmul_mul)
// tF4 = mul(tF3, tg3f)
        lea     rdi, [r12+48]
        lea     rsi, [r12]
        lea     rdx, [r12+1680]
        CFI_CALL(Lp384_jscalarmul_mul)
// tF = mul(tF4, z)
        lea     rdi, [r13]
        lea     rsi, [r12+48]
        lea     rdx, [rbx+96]
        CFI_CALL(Lp384_jscalarmul_mul)
        CFI_INC_RSP(8)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_table)

// ****************************************************************************
// Local routine: a conjugate pair C + Q, C - Q over one denominator.
// Arguments: rdi = output C + Q (x, then 2y at + 48), rsi = output C - Q,
// rdx = u, rcx = v (2y of C and of Q at the old scale), r8 = l (the factor
// of the new scale over the old one divided by twice the difference of the
// x coordinates at the old scale), r9 = xc, r10 = xq (x of C and of Q at
// the new scale), r11 = nq (2y of Q at the new scale). With t = xc + xq:
// s = (u -+ v) l, X = s^2 - t, N = 2 s (xq - X) -+ nq.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_conj)

Lp384_jscalarmul_conj:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(216)
        mov     rbx, rdi
        mov     rbp, rsi
        mov     r12, rdx
        mov     r13, rcx
        mov     r14, r8
        mov     r15, r9
        mov     [rsp], r10
        mov     [rsp+8], r11
// ct = add(cxc, cxq)
        lea     rdi, [rsp+16]
        lea     rsi, [r15]
        mov     rdx, [rsp]
        CFI_CALL(Lp384_jscalarmul_add)
// cs0 = sub(cu, cv)
        lea     rdi, [rsp+64]
        lea     rsi, [r12]
        lea     rdx, [r13]
        CFI_CALL(Lp384_jscalarmul_sub)
// cs1 = mul(cs0, ck)
        lea     rdi, [rsp+112]
        lea     rsi, [rsp+64]
        lea     rdx, [r14]
        CFI_CALL(Lp384_jscalarmul_mul)
// cq1 = sqr(cs1)
        lea     rdi, [rsp+64]
        lea     rsi, [rsp+112]
        CFI_CALL(Lp384_jscalarmul_sqr)
// cx1 = sub(cq1, ct)
        lea     rdi, [rbx]
        lea     rsi, [rsp+64]
        lea     rdx, [rsp+16]
        CFI_CALL(Lp384_jscalarmul_sub)
// cd1 = sub(cxq, cx1)
        lea     rdi, [rsp+64]
        mov     rsi, [rsp]
        lea     rdx, [rbx]
        CFI_CALL(Lp384_jscalarmul_sub)
// ce1 = add(cs1, cs1)
        lea     rdi, [rsp+160]
        lea     rsi, [rsp+112]
        lea     rdx, [rsp+112]
        CFI_CALL(Lp384_jscalarmul_add)
// cm1 = mul(ce1, cd1)
        lea     rdi, [rsp+112]
        lea     rsi, [rsp+160]
        lea     rdx, [rsp+64]
        CFI_CALL(Lp384_jscalarmul_mul)
// cn1 = sub(cm1, cnq)
        lea     rdi, [rbx+48]
        lea     rsi, [rsp+112]
        mov     rdx, [rsp+8]
        CFI_CALL(Lp384_jscalarmul_sub)
// cw0 = add(cu, cv)
        lea     rdi, [rsp+64]
        lea     rsi, [r12]
        lea     rdx, [r13]
        CFI_CALL(Lp384_jscalarmul_add)
// cs2 = mul(cw0, ck)
        lea     rdi, [rsp+112]
        lea     rsi, [rsp+64]
        lea     rdx, [r14]
        CFI_CALL(Lp384_jscalarmul_mul)
// cq2 = sqr(cs2)
        lea     rdi, [rsp+64]
        lea     rsi, [rsp+112]
        CFI_CALL(Lp384_jscalarmul_sqr)
// cx2 = sub(cq2, ct)
        lea     rdi, [rbp]
        lea     rsi, [rsp+64]
        lea     rdx, [rsp+16]
        CFI_CALL(Lp384_jscalarmul_sub)
// cd2 = sub(cxq, cx2)
        lea     rdi, [rsp+16]
        mov     rsi, [rsp]
        lea     rdx, [rbp]
        CFI_CALL(Lp384_jscalarmul_sub)
// ce2 = add(cs2, cs2)
        lea     rdi, [rsp+64]
        lea     rsi, [rsp+112]
        lea     rdx, [rsp+112]
        CFI_CALL(Lp384_jscalarmul_add)
// cm2 = mul(ce2, cd2)
        lea     rdi, [rsp+112]
        lea     rsi, [rsp+64]
        lea     rdx, [rsp+16]
        CFI_CALL(Lp384_jscalarmul_mul)
// cn2 = add(cm2, cnq)
        lea     rdi, [rbp+48]
        lea     rsi, [rsp+112]
        mov     rdx, [rsp+8]
        CFI_CALL(Lp384_jscalarmul_add)
        CFI_INC_RSP(216)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_conj)

// ****************************************************************************
// Local routine: the byte planes of the table. Arguments: rdi = output
// (plane b, byte b of the 32 entries, at rdi + 32 * b, b = 0..95), rsi =
// the table (32 entries of 96 bytes). Six transpositions of blocks of 16
// bytes of the 32 entries (entries 0..15 in the low halves, 16..31 in the
// high halves).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_planes)

Lp384_jscalarmul_planes:
        CFI_START
        CFI_DEC_RSP(8)
        CFI_CALL(Lp384_jscalarmul_transposeP)
        add     rsi, 16
        add     rdi, 512
        CFI_CALL(Lp384_jscalarmul_transposeP)
        add     rsi, 16
        add     rdi, 512
        CFI_CALL(Lp384_jscalarmul_transposeP)
        add     rsi, 16
        add     rdi, 512
        CFI_CALL(Lp384_jscalarmul_transposeP)
        add     rsi, 16
        add     rdi, 512
        CFI_CALL(Lp384_jscalarmul_transposeP)
        add     rsi, 16
        add     rdi, 512
        CFI_CALL(Lp384_jscalarmul_transposeP)
        vzeroupper
        CFI_INC_RSP(8)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_planes)

// ****************************************************************************
// Local routine: byte transposition for the planes. Arguments: rsi = 16
// rows of two 16-byte halves (row r at rsi + 96 * r and rsi + 96 * r +
// 1536), rdi = output (column w, 32 bytes, at rdi + 32 * w). In each
// half: 4 x 4 dword transposes of each group of four rows, a fixed byte
// shuffle within each dword quadruple, and 4 x 4 dword transposes again
// (C4A's transposition). Modifies rax, ymm0-ymm5, ymm15 and its frame.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_transposeP)

Lp384_jscalarmul_transposeP:
        CFI_START
        CFI_DEC_RSP(520)
        mov     rax, 0x0d0905010c080400
        vmovq   xmm15, rax
        mov     rax, 0x0f0b07030e0a0602
        vpinsrq xmm15, xmm15, rax, 1
        vinserti128 ymm15, ymm15, xmm15, 1
        vmovdqu xmm0, [rsi]
        vinserti128 ymm0, ymm0, [rsi+1536], 1
        vmovdqu xmm1, [rsi+96]
        vinserti128 ymm1, ymm1, [rsi+1632], 1
        vmovdqu xmm2, [rsi+192]
        vinserti128 ymm2, ymm2, [rsi+1728], 1
        vmovdqu xmm3, [rsi+288]
        vinserti128 ymm3, ymm3, [rsi+1824], 1
        vpshufd ymm4, ymm1, 0xb1
        vpshufd ymm5, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm4, 0xaa
        vpblendd ymm1, ymm5, ymm1, 0xaa
        vpshufd ymm4, ymm3, 0xb1
        vpshufd ymm5, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm4, 0xaa
        vpblendd ymm3, ymm5, ymm3, 0xaa
        vpunpcklqdq ymm4, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm5, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm4
        vmovdqa ymm1, ymm5
        vpshufb ymm0, ymm0, ymm15
        vmovdqu [rsp], ymm0
        vpshufb ymm1, ymm1, ymm15
        vmovdqu [rsp+32], ymm1
        vpshufb ymm2, ymm2, ymm15
        vmovdqu [rsp+64], ymm2
        vpshufb ymm3, ymm3, ymm15
        vmovdqu [rsp+96], ymm3
        vmovdqu xmm0, [rsi+384]
        vinserti128 ymm0, ymm0, [rsi+1920], 1
        vmovdqu xmm1, [rsi+480]
        vinserti128 ymm1, ymm1, [rsi+2016], 1
        vmovdqu xmm2, [rsi+576]
        vinserti128 ymm2, ymm2, [rsi+2112], 1
        vmovdqu xmm3, [rsi+672]
        vinserti128 ymm3, ymm3, [rsi+2208], 1
        vpshufd ymm4, ymm1, 0xb1
        vpshufd ymm5, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm4, 0xaa
        vpblendd ymm1, ymm5, ymm1, 0xaa
        vpshufd ymm4, ymm3, 0xb1
        vpshufd ymm5, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm4, 0xaa
        vpblendd ymm3, ymm5, ymm3, 0xaa
        vpunpcklqdq ymm4, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm5, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm4
        vmovdqa ymm1, ymm5
        vpshufb ymm0, ymm0, ymm15
        vmovdqu [rsp+128], ymm0
        vpshufb ymm1, ymm1, ymm15
        vmovdqu [rsp+160], ymm1
        vpshufb ymm2, ymm2, ymm15
        vmovdqu [rsp+192], ymm2
        vpshufb ymm3, ymm3, ymm15
        vmovdqu [rsp+224], ymm3
        vmovdqu xmm0, [rsi+768]
        vinserti128 ymm0, ymm0, [rsi+2304], 1
        vmovdqu xmm1, [rsi+864]
        vinserti128 ymm1, ymm1, [rsi+2400], 1
        vmovdqu xmm2, [rsi+960]
        vinserti128 ymm2, ymm2, [rsi+2496], 1
        vmovdqu xmm3, [rsi+1056]
        vinserti128 ymm3, ymm3, [rsi+2592], 1
        vpshufd ymm4, ymm1, 0xb1
        vpshufd ymm5, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm4, 0xaa
        vpblendd ymm1, ymm5, ymm1, 0xaa
        vpshufd ymm4, ymm3, 0xb1
        vpshufd ymm5, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm4, 0xaa
        vpblendd ymm3, ymm5, ymm3, 0xaa
        vpunpcklqdq ymm4, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm5, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm4
        vmovdqa ymm1, ymm5
        vpshufb ymm0, ymm0, ymm15
        vmovdqu [rsp+256], ymm0
        vpshufb ymm1, ymm1, ymm15
        vmovdqu [rsp+288], ymm1
        vpshufb ymm2, ymm2, ymm15
        vmovdqu [rsp+320], ymm2
        vpshufb ymm3, ymm3, ymm15
        vmovdqu [rsp+352], ymm3
        vmovdqu xmm0, [rsi+1152]
        vinserti128 ymm0, ymm0, [rsi+2688], 1
        vmovdqu xmm1, [rsi+1248]
        vinserti128 ymm1, ymm1, [rsi+2784], 1
        vmovdqu xmm2, [rsi+1344]
        vinserti128 ymm2, ymm2, [rsi+2880], 1
        vmovdqu xmm3, [rsi+1440]
        vinserti128 ymm3, ymm3, [rsi+2976], 1
        vpshufd ymm4, ymm1, 0xb1
        vpshufd ymm5, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm4, 0xaa
        vpblendd ymm1, ymm5, ymm1, 0xaa
        vpshufd ymm4, ymm3, 0xb1
        vpshufd ymm5, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm4, 0xaa
        vpblendd ymm3, ymm5, ymm3, 0xaa
        vpunpcklqdq ymm4, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm5, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm4
        vmovdqa ymm1, ymm5
        vpshufb ymm0, ymm0, ymm15
        vmovdqu [rsp+384], ymm0
        vpshufb ymm1, ymm1, ymm15
        vmovdqu [rsp+416], ymm1
        vpshufb ymm2, ymm2, ymm15
        vmovdqu [rsp+448], ymm2
        vpshufb ymm3, ymm3, ymm15
        vmovdqu [rsp+480], ymm3
        vmovdqu ymm0, [rsp]
        vmovdqu ymm1, [rsp+128]
        vmovdqu ymm2, [rsp+256]
        vmovdqu ymm3, [rsp+384]
        vpshufd ymm4, ymm1, 0xb1
        vpshufd ymm5, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm4, 0xaa
        vpblendd ymm1, ymm5, ymm1, 0xaa
        vpshufd ymm4, ymm3, 0xb1
        vpshufd ymm5, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm4, 0xaa
        vpblendd ymm3, ymm5, ymm3, 0xaa
        vpunpcklqdq ymm4, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm5, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm4
        vmovdqa ymm1, ymm5
        vmovdqu [rdi], ymm0
        vmovdqu [rdi+32], ymm1
        vmovdqu [rdi+64], ymm2
        vmovdqu [rdi+96], ymm3
        vmovdqu ymm0, [rsp+32]
        vmovdqu ymm1, [rsp+160]
        vmovdqu ymm2, [rsp+288]
        vmovdqu ymm3, [rsp+416]
        vpshufd ymm4, ymm1, 0xb1
        vpshufd ymm5, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm4, 0xaa
        vpblendd ymm1, ymm5, ymm1, 0xaa
        vpshufd ymm4, ymm3, 0xb1
        vpshufd ymm5, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm4, 0xaa
        vpblendd ymm3, ymm5, ymm3, 0xaa
        vpunpcklqdq ymm4, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm5, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm4
        vmovdqa ymm1, ymm5
        vmovdqu [rdi+128], ymm0
        vmovdqu [rdi+160], ymm1
        vmovdqu [rdi+192], ymm2
        vmovdqu [rdi+224], ymm3
        vmovdqu ymm0, [rsp+64]
        vmovdqu ymm1, [rsp+192]
        vmovdqu ymm2, [rsp+320]
        vmovdqu ymm3, [rsp+448]
        vpshufd ymm4, ymm1, 0xb1
        vpshufd ymm5, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm4, 0xaa
        vpblendd ymm1, ymm5, ymm1, 0xaa
        vpshufd ymm4, ymm3, 0xb1
        vpshufd ymm5, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm4, 0xaa
        vpblendd ymm3, ymm5, ymm3, 0xaa
        vpunpcklqdq ymm4, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm5, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm4
        vmovdqa ymm1, ymm5
        vmovdqu [rdi+256], ymm0
        vmovdqu [rdi+288], ymm1
        vmovdqu [rdi+320], ymm2
        vmovdqu [rdi+352], ymm3
        vmovdqu ymm0, [rsp+96]
        vmovdqu ymm1, [rsp+224]
        vmovdqu ymm2, [rsp+352]
        vmovdqu ymm3, [rsp+480]
        vpshufd ymm4, ymm1, 0xb1
        vpshufd ymm5, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm4, 0xaa
        vpblendd ymm1, ymm5, ymm1, 0xaa
        vpshufd ymm4, ymm3, 0xb1
        vpshufd ymm5, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm4, 0xaa
        vpblendd ymm3, ymm5, ymm3, 0xaa
        vpunpcklqdq ymm4, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm5, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm4
        vmovdqa ymm1, ymm5
        vmovdqu [rdi+384], ymm0
        vmovdqu [rdi+416], ymm1
        vmovdqu [rdi+448], ymm2
        vmovdqu [rdi+480], ymm3
        CFI_INC_RSP(520)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_transposeP)

// ****************************************************************************
// Local routine: 32 lookups. Arguments: rdi = output (the entry of digit j
// at rdi + 96 * j), rsi = the byte planes, rdx = the 32 digit bytes (index
// in bits 0..4). Six blocks of 16 planes (unrolled): the selected bytes
// (selrows), then a transposition (transposeS) to bytes 16 k .. 16 k + 15 of
// the entries.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_select)

Lp384_jscalarmul_select:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_DEC_RSP(520)
        mov     rbx, rdi
        mov     rbp, rsi
// The controls: ymm8 for digits 0..15, ymm9 for digits 16..31
        mov     eax, 0x1f1f1f1f
        vmovd   xmm10, eax
        vpbroadcastd ymm10, xmm10
        mov     eax, 0x10101010
        vmovd   xmm11, eax
        vpbroadcastd xmm11, xmm11
        vpxor   xmm12, xmm12, xmm12
        vinserti128 ymm11, ymm12, xmm11, 1
        mov     eax, 0x70707070
        vmovd   xmm12, eax
        vpbroadcastd ymm12, xmm12
        vmovdqu xmm8, [rdx]
        vinserti128 ymm8, ymm8, xmm8, 1
        vpand   ymm8, ymm8, ymm10
        vpxor   ymm8, ymm8, ymm11
        vpaddb  ymm8, ymm8, ymm12
        vmovdqu xmm9, [rdx+16]
        vinserti128 ymm9, ymm9, xmm9, 1
        vpand   ymm9, ymm9, ymm10
        vpxor   ymm9, ymm9, ymm11
        vpaddb  ymm9, ymm9, ymm12
// Block 0: planes 0..15, bytes 0..15 of the entries
        mov     rdi, rsp
        lea     rsi, [rbp]
        CFI_CALL(Lp384_jscalarmul_selrows)
        mov     rsi, rsp
        lea     rdi, [rbx]
        CFI_CALL(Lp384_jscalarmul_transposeS)
// Block 1: planes 16..31, bytes 16..31 of the entries
        mov     rdi, rsp
        lea     rsi, [rbp+512]
        CFI_CALL(Lp384_jscalarmul_selrows)
        mov     rsi, rsp
        lea     rdi, [rbx+16]
        CFI_CALL(Lp384_jscalarmul_transposeS)
// Block 2: planes 32..47, bytes 32..47 of the entries
        mov     rdi, rsp
        lea     rsi, [rbp+1024]
        CFI_CALL(Lp384_jscalarmul_selrows)
        mov     rsi, rsp
        lea     rdi, [rbx+32]
        CFI_CALL(Lp384_jscalarmul_transposeS)
// Block 3: planes 48..63, bytes 48..63 of the entries
        mov     rdi, rsp
        lea     rsi, [rbp+1536]
        CFI_CALL(Lp384_jscalarmul_selrows)
        mov     rsi, rsp
        lea     rdi, [rbx+48]
        CFI_CALL(Lp384_jscalarmul_transposeS)
// Block 4: planes 64..79, bytes 64..79 of the entries
        mov     rdi, rsp
        lea     rsi, [rbp+2048]
        CFI_CALL(Lp384_jscalarmul_selrows)
        mov     rsi, rsp
        lea     rdi, [rbx+64]
        CFI_CALL(Lp384_jscalarmul_transposeS)
// Block 5: planes 80..95, bytes 80..95 of the entries
        mov     rdi, rsp
        lea     rsi, [rbp+2560]
        CFI_CALL(Lp384_jscalarmul_selrows)
        mov     rsi, rsp
        lea     rdi, [rbx+80]
        CFI_CALL(Lp384_jscalarmul_transposeS)
        vzeroupper
        CFI_INC_RSP(520)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_select)

// ****************************************************************************
// Local routine: the selected bytes of 16 planes. Arguments: rdi = output
// (16 rows of 32 bytes), rsi = the 16 planes (32 bytes each), ymm8 and ymm9
// = the controls of digits 0..15 and 16..31: for a digit with index t,
// byte j of the low lane is (t XOR 0) + 0x70 and of the high lane (t XOR
// 16) + 0x70, so vpshufb gives byte t of the low group (entries 0..15) in
// the low lane if t < 16 and byte t - 16 of the high group in the high lane
// if t >= 16, and zero otherwise. The two lanes are combined by XOR: row
// r = [the bytes of digits 0..15 | of digits 16..31] of plane r.
// Modifies ymm0-ymm3.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_selrows)

Lp384_jscalarmul_selrows:
        CFI_START
        vmovdqu ymm0, [rsi]
        vpshufb ymm1, ymm0, ymm8
        vpshufb ymm0, ymm0, ymm9
        vperm2i128 ymm2, ymm1, ymm0, 0x20
        vperm2i128 ymm3, ymm1, ymm0, 0x31
        vpxor   ymm2, ymm2, ymm3
        vmovdqu [rdi], ymm2
        vmovdqu ymm0, [rsi+32]
        vpshufb ymm1, ymm0, ymm8
        vpshufb ymm0, ymm0, ymm9
        vperm2i128 ymm2, ymm1, ymm0, 0x20
        vperm2i128 ymm3, ymm1, ymm0, 0x31
        vpxor   ymm2, ymm2, ymm3
        vmovdqu [rdi+32], ymm2
        vmovdqu ymm0, [rsi+64]
        vpshufb ymm1, ymm0, ymm8
        vpshufb ymm0, ymm0, ymm9
        vperm2i128 ymm2, ymm1, ymm0, 0x20
        vperm2i128 ymm3, ymm1, ymm0, 0x31
        vpxor   ymm2, ymm2, ymm3
        vmovdqu [rdi+64], ymm2
        vmovdqu ymm0, [rsi+96]
        vpshufb ymm1, ymm0, ymm8
        vpshufb ymm0, ymm0, ymm9
        vperm2i128 ymm2, ymm1, ymm0, 0x20
        vperm2i128 ymm3, ymm1, ymm0, 0x31
        vpxor   ymm2, ymm2, ymm3
        vmovdqu [rdi+96], ymm2
        vmovdqu ymm0, [rsi+128]
        vpshufb ymm1, ymm0, ymm8
        vpshufb ymm0, ymm0, ymm9
        vperm2i128 ymm2, ymm1, ymm0, 0x20
        vperm2i128 ymm3, ymm1, ymm0, 0x31
        vpxor   ymm2, ymm2, ymm3
        vmovdqu [rdi+128], ymm2
        vmovdqu ymm0, [rsi+160]
        vpshufb ymm1, ymm0, ymm8
        vpshufb ymm0, ymm0, ymm9
        vperm2i128 ymm2, ymm1, ymm0, 0x20
        vperm2i128 ymm3, ymm1, ymm0, 0x31
        vpxor   ymm2, ymm2, ymm3
        vmovdqu [rdi+160], ymm2
        vmovdqu ymm0, [rsi+192]
        vpshufb ymm1, ymm0, ymm8
        vpshufb ymm0, ymm0, ymm9
        vperm2i128 ymm2, ymm1, ymm0, 0x20
        vperm2i128 ymm3, ymm1, ymm0, 0x31
        vpxor   ymm2, ymm2, ymm3
        vmovdqu [rdi+192], ymm2
        vmovdqu ymm0, [rsi+224]
        vpshufb ymm1, ymm0, ymm8
        vpshufb ymm0, ymm0, ymm9
        vperm2i128 ymm2, ymm1, ymm0, 0x20
        vperm2i128 ymm3, ymm1, ymm0, 0x31
        vpxor   ymm2, ymm2, ymm3
        vmovdqu [rdi+224], ymm2
        vmovdqu ymm0, [rsi+256]
        vpshufb ymm1, ymm0, ymm8
        vpshufb ymm0, ymm0, ymm9
        vperm2i128 ymm2, ymm1, ymm0, 0x20
        vperm2i128 ymm3, ymm1, ymm0, 0x31
        vpxor   ymm2, ymm2, ymm3
        vmovdqu [rdi+256], ymm2
        vmovdqu ymm0, [rsi+288]
        vpshufb ymm1, ymm0, ymm8
        vpshufb ymm0, ymm0, ymm9
        vperm2i128 ymm2, ymm1, ymm0, 0x20
        vperm2i128 ymm3, ymm1, ymm0, 0x31
        vpxor   ymm2, ymm2, ymm3
        vmovdqu [rdi+288], ymm2
        vmovdqu ymm0, [rsi+320]
        vpshufb ymm1, ymm0, ymm8
        vpshufb ymm0, ymm0, ymm9
        vperm2i128 ymm2, ymm1, ymm0, 0x20
        vperm2i128 ymm3, ymm1, ymm0, 0x31
        vpxor   ymm2, ymm2, ymm3
        vmovdqu [rdi+320], ymm2
        vmovdqu ymm0, [rsi+352]
        vpshufb ymm1, ymm0, ymm8
        vpshufb ymm0, ymm0, ymm9
        vperm2i128 ymm2, ymm1, ymm0, 0x20
        vperm2i128 ymm3, ymm1, ymm0, 0x31
        vpxor   ymm2, ymm2, ymm3
        vmovdqu [rdi+352], ymm2
        vmovdqu ymm0, [rsi+384]
        vpshufb ymm1, ymm0, ymm8
        vpshufb ymm0, ymm0, ymm9
        vperm2i128 ymm2, ymm1, ymm0, 0x20
        vperm2i128 ymm3, ymm1, ymm0, 0x31
        vpxor   ymm2, ymm2, ymm3
        vmovdqu [rdi+384], ymm2
        vmovdqu ymm0, [rsi+416]
        vpshufb ymm1, ymm0, ymm8
        vpshufb ymm0, ymm0, ymm9
        vperm2i128 ymm2, ymm1, ymm0, 0x20
        vperm2i128 ymm3, ymm1, ymm0, 0x31
        vpxor   ymm2, ymm2, ymm3
        vmovdqu [rdi+416], ymm2
        vmovdqu ymm0, [rsi+448]
        vpshufb ymm1, ymm0, ymm8
        vpshufb ymm0, ymm0, ymm9
        vperm2i128 ymm2, ymm1, ymm0, 0x20
        vperm2i128 ymm3, ymm1, ymm0, 0x31
        vpxor   ymm2, ymm2, ymm3
        vmovdqu [rdi+448], ymm2
        vmovdqu ymm0, [rsi+480]
        vpshufb ymm1, ymm0, ymm8
        vpshufb ymm0, ymm0, ymm9
        vperm2i128 ymm2, ymm1, ymm0, 0x20
        vperm2i128 ymm3, ymm1, ymm0, 0x31
        vpxor   ymm2, ymm2, ymm3
        vmovdqu [rdi+480], ymm2
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_selrows)

// ****************************************************************************
// Local routine: byte transposition for the lookups. Arguments: rsi = 16
// rows of 32 bytes (row r at rsi + 32 * r), rdi = output: the low half of
// column w at rdi + 96 * w and the high half at rdi + 96 * w + 1536. As
// for transposeP. Modifies rax, ymm0-ymm5, ymm15 and its frame.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_transposeS)

Lp384_jscalarmul_transposeS:
        CFI_START
        CFI_DEC_RSP(520)
        mov     rax, 0x0d0905010c080400
        vmovq   xmm15, rax
        mov     rax, 0x0f0b07030e0a0602
        vpinsrq xmm15, xmm15, rax, 1
        vinserti128 ymm15, ymm15, xmm15, 1
        vmovdqu ymm0, [rsi]
        vmovdqu ymm1, [rsi+32]
        vmovdqu ymm2, [rsi+64]
        vmovdqu ymm3, [rsi+96]
        vpshufd ymm4, ymm1, 0xb1
        vpshufd ymm5, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm4, 0xaa
        vpblendd ymm1, ymm5, ymm1, 0xaa
        vpshufd ymm4, ymm3, 0xb1
        vpshufd ymm5, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm4, 0xaa
        vpblendd ymm3, ymm5, ymm3, 0xaa
        vpunpcklqdq ymm4, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm5, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm4
        vmovdqa ymm1, ymm5
        vpshufb ymm0, ymm0, ymm15
        vmovdqu [rsp], ymm0
        vpshufb ymm1, ymm1, ymm15
        vmovdqu [rsp+32], ymm1
        vpshufb ymm2, ymm2, ymm15
        vmovdqu [rsp+64], ymm2
        vpshufb ymm3, ymm3, ymm15
        vmovdqu [rsp+96], ymm3
        vmovdqu ymm0, [rsi+128]
        vmovdqu ymm1, [rsi+160]
        vmovdqu ymm2, [rsi+192]
        vmovdqu ymm3, [rsi+224]
        vpshufd ymm4, ymm1, 0xb1
        vpshufd ymm5, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm4, 0xaa
        vpblendd ymm1, ymm5, ymm1, 0xaa
        vpshufd ymm4, ymm3, 0xb1
        vpshufd ymm5, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm4, 0xaa
        vpblendd ymm3, ymm5, ymm3, 0xaa
        vpunpcklqdq ymm4, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm5, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm4
        vmovdqa ymm1, ymm5
        vpshufb ymm0, ymm0, ymm15
        vmovdqu [rsp+128], ymm0
        vpshufb ymm1, ymm1, ymm15
        vmovdqu [rsp+160], ymm1
        vpshufb ymm2, ymm2, ymm15
        vmovdqu [rsp+192], ymm2
        vpshufb ymm3, ymm3, ymm15
        vmovdqu [rsp+224], ymm3
        vmovdqu ymm0, [rsi+256]
        vmovdqu ymm1, [rsi+288]
        vmovdqu ymm2, [rsi+320]
        vmovdqu ymm3, [rsi+352]
        vpshufd ymm4, ymm1, 0xb1
        vpshufd ymm5, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm4, 0xaa
        vpblendd ymm1, ymm5, ymm1, 0xaa
        vpshufd ymm4, ymm3, 0xb1
        vpshufd ymm5, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm4, 0xaa
        vpblendd ymm3, ymm5, ymm3, 0xaa
        vpunpcklqdq ymm4, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm5, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm4
        vmovdqa ymm1, ymm5
        vpshufb ymm0, ymm0, ymm15
        vmovdqu [rsp+256], ymm0
        vpshufb ymm1, ymm1, ymm15
        vmovdqu [rsp+288], ymm1
        vpshufb ymm2, ymm2, ymm15
        vmovdqu [rsp+320], ymm2
        vpshufb ymm3, ymm3, ymm15
        vmovdqu [rsp+352], ymm3
        vmovdqu ymm0, [rsi+384]
        vmovdqu ymm1, [rsi+416]
        vmovdqu ymm2, [rsi+448]
        vmovdqu ymm3, [rsi+480]
        vpshufd ymm4, ymm1, 0xb1
        vpshufd ymm5, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm4, 0xaa
        vpblendd ymm1, ymm5, ymm1, 0xaa
        vpshufd ymm4, ymm3, 0xb1
        vpshufd ymm5, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm4, 0xaa
        vpblendd ymm3, ymm5, ymm3, 0xaa
        vpunpcklqdq ymm4, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm5, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm4
        vmovdqa ymm1, ymm5
        vpshufb ymm0, ymm0, ymm15
        vmovdqu [rsp+384], ymm0
        vpshufb ymm1, ymm1, ymm15
        vmovdqu [rsp+416], ymm1
        vpshufb ymm2, ymm2, ymm15
        vmovdqu [rsp+448], ymm2
        vpshufb ymm3, ymm3, ymm15
        vmovdqu [rsp+480], ymm3
        vmovdqu ymm0, [rsp]
        vmovdqu ymm1, [rsp+128]
        vmovdqu ymm2, [rsp+256]
        vmovdqu ymm3, [rsp+384]
        vpshufd ymm4, ymm1, 0xb1
        vpshufd ymm5, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm4, 0xaa
        vpblendd ymm1, ymm5, ymm1, 0xaa
        vpshufd ymm4, ymm3, 0xb1
        vpshufd ymm5, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm4, 0xaa
        vpblendd ymm3, ymm5, ymm3, 0xaa
        vpunpcklqdq ymm4, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm5, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm4
        vmovdqa ymm1, ymm5
        vmovdqu [rdi], xmm0
        vextracti128 [rdi+1536], ymm0, 1
        vmovdqu [rdi+96], xmm1
        vextracti128 [rdi+1632], ymm1, 1
        vmovdqu [rdi+192], xmm2
        vextracti128 [rdi+1728], ymm2, 1
        vmovdqu [rdi+288], xmm3
        vextracti128 [rdi+1824], ymm3, 1
        vmovdqu ymm0, [rsp+32]
        vmovdqu ymm1, [rsp+160]
        vmovdqu ymm2, [rsp+288]
        vmovdqu ymm3, [rsp+416]
        vpshufd ymm4, ymm1, 0xb1
        vpshufd ymm5, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm4, 0xaa
        vpblendd ymm1, ymm5, ymm1, 0xaa
        vpshufd ymm4, ymm3, 0xb1
        vpshufd ymm5, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm4, 0xaa
        vpblendd ymm3, ymm5, ymm3, 0xaa
        vpunpcklqdq ymm4, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm5, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm4
        vmovdqa ymm1, ymm5
        vmovdqu [rdi+384], xmm0
        vextracti128 [rdi+1920], ymm0, 1
        vmovdqu [rdi+480], xmm1
        vextracti128 [rdi+2016], ymm1, 1
        vmovdqu [rdi+576], xmm2
        vextracti128 [rdi+2112], ymm2, 1
        vmovdqu [rdi+672], xmm3
        vextracti128 [rdi+2208], ymm3, 1
        vmovdqu ymm0, [rsp+64]
        vmovdqu ymm1, [rsp+192]
        vmovdqu ymm2, [rsp+320]
        vmovdqu ymm3, [rsp+448]
        vpshufd ymm4, ymm1, 0xb1
        vpshufd ymm5, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm4, 0xaa
        vpblendd ymm1, ymm5, ymm1, 0xaa
        vpshufd ymm4, ymm3, 0xb1
        vpshufd ymm5, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm4, 0xaa
        vpblendd ymm3, ymm5, ymm3, 0xaa
        vpunpcklqdq ymm4, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm5, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm4
        vmovdqa ymm1, ymm5
        vmovdqu [rdi+768], xmm0
        vextracti128 [rdi+2304], ymm0, 1
        vmovdqu [rdi+864], xmm1
        vextracti128 [rdi+2400], ymm1, 1
        vmovdqu [rdi+960], xmm2
        vextracti128 [rdi+2496], ymm2, 1
        vmovdqu [rdi+1056], xmm3
        vextracti128 [rdi+2592], ymm3, 1
        vmovdqu ymm0, [rsp+96]
        vmovdqu ymm1, [rsp+224]
        vmovdqu ymm2, [rsp+352]
        vmovdqu ymm3, [rsp+480]
        vpshufd ymm4, ymm1, 0xb1
        vpshufd ymm5, ymm0, 0xb1
        vpblendd ymm0, ymm0, ymm4, 0xaa
        vpblendd ymm1, ymm5, ymm1, 0xaa
        vpshufd ymm4, ymm3, 0xb1
        vpshufd ymm5, ymm2, 0xb1
        vpblendd ymm2, ymm2, ymm4, 0xaa
        vpblendd ymm3, ymm5, ymm3, 0xaa
        vpunpcklqdq ymm4, ymm0, ymm2
        vpunpckhqdq ymm2, ymm0, ymm2
        vpunpcklqdq ymm5, ymm1, ymm3
        vpunpckhqdq ymm3, ymm1, ymm3
        vmovdqa ymm0, ymm4
        vmovdqa ymm1, ymm5
        vmovdqu [rdi+1152], xmm0
        vextracti128 [rdi+2688], ymm0, 1
        vmovdqu [rdi+1248], xmm1
        vextracti128 [rdi+2784], ymm1, 1
        vmovdqu [rdi+1344], xmm2
        vextracti128 [rdi+2880], ymm2, 1
        vmovdqu [rdi+1440], xmm3
        vextracti128 [rdi+2976], ymm3, 1
        CFI_INC_RSP(520)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_transposeS)

// ****************************************************************************
// Local routine: the start of the chain. Arguments: rdi = the state
// (X, N, Z, L, G), rsi = the entry (X, 2Y), rdx = the scale F. X, N := the
// entry, Z := 1, L := 3 (X - F^2) (X + F^2), G := -N^2.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_start)

Lp384_jscalarmul_start:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_DEC_RSP(192)
        mov     rbx, rdi
        mov     rbp, rsi
        mov     r12, rdx
        mov     rax, [rbp]
        mov     [rbx], rax
        mov     rax, [rbp+8]
        mov     [rbx+8], rax
        mov     rax, [rbp+16]
        mov     [rbx+16], rax
        mov     rax, [rbp+24]
        mov     [rbx+24], rax
        mov     rax, [rbp+32]
        mov     [rbx+32], rax
        mov     rax, [rbp+40]
        mov     [rbx+40], rax
        mov     rax, [rbp+48]
        mov     [rbx+48], rax
        mov     rax, [rbp+56]
        mov     [rbx+56], rax
        mov     rax, [rbp+64]
        mov     [rbx+64], rax
        mov     rax, [rbp+72]
        mov     [rbx+72], rax
        mov     rax, [rbp+80]
        mov     [rbx+80], rax
        mov     rax, [rbp+88]
        mov     [rbx+88], rax
        mov     qword ptr [rbx+96], 1
        mov     qword ptr [rbx+104], 0
        mov     qword ptr [rbx+112], 0
        mov     qword ptr [rbx+120], 0
        mov     qword ptr [rbx+128], 0
        mov     qword ptr [rbx+136], 0
// ssf = sqr(Fs)
        lea     rdi, [rsp]
        lea     rsi, [r12]
        CFI_CALL(Lp384_jscalarmul_sqr)
// ssa = sub(xe, ssf)
        lea     rdi, [rsp+48]
        lea     rsi, [rbx]
        lea     rdx, [rsp]
        CFI_CALL(Lp384_jscalarmul_sub)
// ssb = add(xe, ssf)
        lea     rdi, [rsp+96]
        lea     rsi, [rbx]
        lea     rdx, [rsp]
        CFI_CALL(Lp384_jscalarmul_add)
// sst = mul(ssa, ssb)
        lea     rdi, [rsp]
        lea     rsi, [rsp+48]
        lea     rdx, [rsp+96]
        CFI_CALL(Lp384_jscalarmul_mul)
// ssL = triple(sst)
        lea     rdi, [rbx+144]
        lea     rsi, [rsp]
        CFI_CALL(Lp384_jscalarmul_triple)
// ssG = negsqr(ne)
        lea     rdi, [rbx+192]
        lea     rsi, [rbx+48]
        CFI_CALL(Lp384_jscalarmul_negsqr)
        CFI_INC_RSP(192)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_start)

// ****************************************************************************
// Local routine: the windows of one batch. Arguments: rdi = the state, rsi =
// the 32 entries looked up (entry j at rsi + 96 * j), rdx = their 32 digit
// bytes, rcx = the number of windows c (31 or 32). For j = c - 1 down to 0:
// window j, with the entry negated iff (digit byte j >= 128) XOR (j odd)
// (each doubling and addition negates the accumulator, and the windows of a
// batch have the parity of their position in the scalar).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_windows)

Lp384_jscalarmul_windows:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_DEC_RSP(8)
        mov     rbx, rdi
        mov     rbp, rsi
        mov     r12, rdx
        mov     r13, rcx
Lp384_jscalarmul_windows_loop:
        sub     r13, 1
        movzx   eax, byte ptr [r12+r13]
        shr     eax, 7
        mov     edx, r13d
        and     edx, 1
        xor     edx, eax
        neg     rdx
        lea     rsi, [r13+2*r13]
        shl     rsi, 5
        add     rsi, rbp
        mov     rdi, rbx
        CFI_CALL(Lp384_jscalarmul_window)
        test    r13, r13
        jnz     Lp384_jscalarmul_windows_loop
        CFI_INC_RSP(8)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_windows)

// ****************************************************************************
// Local routine: one window. Arguments: rdi = the state, rsi = the entry
// looked up (X, 2Y), rdx = 0 or -1 (negate the entry). Five doublings with
// the tangent, a doubling, the entry's 2Y negated mod p_384 (optneg) if
// rdx = -1, and the mixed addition.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_window)

Lp384_jscalarmul_window:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_DEC_RSP(48)
        mov     rbx, rdi
        mov     rbp, rsi
        mov     r12, rdx
        mov     rdi, rbx
        CFI_CALL(Lp384_jscalarmul_dbltan)
        mov     rdi, rbx
        CFI_CALL(Lp384_jscalarmul_dbltan)
        mov     rdi, rbx
        CFI_CALL(Lp384_jscalarmul_dbltan)
        mov     rdi, rbx
        CFI_CALL(Lp384_jscalarmul_dbltan)
        mov     rdi, rbx
        CFI_CALL(Lp384_jscalarmul_dbltan)
        mov     rdi, rbx
        CFI_CALL(Lp384_jscalarmul_dbl)
// ne = optneg(rdx, 2Y): the entry's 2Y, negated if rdx is nonzero
        lea     rdi, [rsp]
        mov     rsi, r12
        lea     rdx, [rbp+48]
        CFI_CALL(Lp384_jscalarmul_optneg)
        mov     rdi, rbx
        mov     rsi, rbp
        mov     rdx, rsp
        CFI_CALL(Lp384_jscalarmul_madd)
        CFI_INC_RSP(48)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_window)

// ****************************************************************************
// Local routine: a doubling with the tangent. Argument: rdi = the state
// (X, N, Z, L, G), updated to the state of -2 times the point: v = X G,
// X := L^2 + 2 v, D = X + v (not reduced), Z := Z N, N := G^2 + 2 L D,
// L := L N + D^2, G := -N^2.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_dbltan)

Lp384_jscalarmul_dbltan:
        CFI_START
        CFI_PUSH(rbx)
        CFI_DEC_RSP(96)
        mov     rbx, rdi
// dv = mul(X, G)
        lea     rdi, [rsp]
        lea     rsi, [rbx]
        lea     rdx, [rbx+192]
        CFI_CALL(Lp384_jscalarmul_mul)
// dX = sqrplus(L, dv)
        lea     rdi, [rbx]
        lea     rsi, [rbx+144]
        lea     rdx, [rsp]
        CFI_CALL(Lp384_jscalarmul_sqrplus)
// dD = lazyadd(dX, dv)
        lea     rdi, [rsp+48]
        lea     rsi, [rbx]
        lea     rdx, [rsp]
        CFI_CALL(Lp384_jscalarmul_lazyadd)
// dZ = mul(Z, N)
        lea     rdi, [rbx+96]
        lea     rsi, [rbx+96]
        lea     rdx, [rbx+48]
        CFI_CALL(Lp384_jscalarmul_mul)
// dN = sqr2dot(G, L, dD)
        lea     rdi, [rbx+48]
        lea     rsi, [rbx+192]
        lea     rdx, [rbx+144]
        lea     rcx, [rsp+48]
        CFI_CALL(Lp384_jscalarmul_sqr2dot)
// dL = dotsq(L, dN, dD)
        lea     rdi, [rbx+144]
        lea     rsi, [rbx+144]
        lea     rdx, [rbx+48]
        lea     rcx, [rsp+48]
        CFI_CALL(Lp384_jscalarmul_dotsq)
// dG = negsqr(dN)
        lea     rdi, [rbx+192]
        lea     rsi, [rbx+48]
        CFI_CALL(Lp384_jscalarmul_negsqr)
        CFI_INC_RSP(96)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_dbltan)

// ****************************************************************************
// Local routine: a doubling without the tangent (before an addition).
// Argument: rdi = the state; X, N, Z updated as in dbltan, L and G not.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_dbl)

Lp384_jscalarmul_dbl:
        CFI_START
        CFI_PUSH(rbx)
        CFI_DEC_RSP(96)
        mov     rbx, rdi
// dv = mul(X, G)
        lea     rdi, [rsp]
        lea     rsi, [rbx]
        lea     rdx, [rbx+192]
        CFI_CALL(Lp384_jscalarmul_mul)
// dX = sqrplus(L, dv)
        lea     rdi, [rbx]
        lea     rsi, [rbx+144]
        lea     rdx, [rsp]
        CFI_CALL(Lp384_jscalarmul_sqrplus)
// dD = lazyadd(dX, dv)
        lea     rdi, [rsp+48]
        lea     rsi, [rbx]
        lea     rdx, [rsp]
        CFI_CALL(Lp384_jscalarmul_lazyadd)
// dZ = mul(Z, N)
        lea     rdi, [rbx+96]
        lea     rsi, [rbx+96]
        lea     rdx, [rbx+48]
        CFI_CALL(Lp384_jscalarmul_mul)
// dN = sqr2dot(G, L, dD)
        lea     rdi, [rbx+48]
        lea     rsi, [rbx+192]
        lea     rdx, [rbx+144]
        lea     rcx, [rsp+48]
        CFI_CALL(Lp384_jscalarmul_sqr2dot)
        CFI_INC_RSP(96)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_dbl)

// ****************************************************************************
// Local routine: the mixed addition with the tangent. Arguments: rdi = the
// state (X, N, Z) (L, G are outputs only), rsi = the X of the entry, rdx =
// its 2Y. The state becomes that of -(R + T) for R the state point and T
// the entry point, with L and G: zz = Z^2, h = x zz - X, zzz = Z zz, r =
// n zzz - N, R = r / 2, hh = h^2, V = X hh, J = h hh, X := R^2 - 2 V - J,
// w = X - V, vv = w - J, Z := Z h, N := r w + N J, L := w vv + R N,
// G := -N^2.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_madd)

Lp384_jscalarmul_madd:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_DEC_RSP(336)
        mov     rbx, rdi
        mov     rbp, rsi
        mov     r12, rdx
// mzz = sqr(Z)
        lea     rdi, [rsp]
        lea     rsi, [rbx+96]
        CFI_CALL(Lp384_jscalarmul_sqr)
// mt1 = mul(xe, mzz)
        lea     rdi, [rsp+48]
        lea     rsi, [rbp]
        lea     rdx, [rsp]
        CFI_CALL(Lp384_jscalarmul_mul)
// mh = sub(mt1, X)
        lea     rdi, [rsp+96]
        lea     rsi, [rsp+48]
        lea     rdx, [rbx]
        CFI_CALL(Lp384_jscalarmul_sub)
// mzzz = mul(Z, mzz)
        lea     rdi, [rsp+48]
        lea     rsi, [rbx+96]
        lea     rdx, [rsp]
        CFI_CALL(Lp384_jscalarmul_mul)
// mhh = sqr(mh)
        lea     rdi, [rsp]
        lea     rsi, [rsp+96]
        CFI_CALL(Lp384_jscalarmul_sqr)
// mt2 = mul(ne, mzzz)
        lea     rdi, [rsp+144]
        lea     rsi, [r12]
        lea     rdx, [rsp+48]
        CFI_CALL(Lp384_jscalarmul_mul)
// mr = sub(mt2, N)
        lea     rdi, [rsp+48]
        lea     rsi, [rsp+144]
        lea     rdx, [rbx+48]
        CFI_CALL(Lp384_jscalarmul_sub)
// mR = half(mr)
        lea     rdi, [rsp+144]
        lea     rsi, [rsp+48]
        CFI_CALL(Lp384_jscalarmul_half)
// mV = mul(X, mhh)
        lea     rdi, [rsp+192]
        lea     rsi, [rbx]
        lea     rdx, [rsp]
        CFI_CALL(Lp384_jscalarmul_mul)
// mJ = mul(mh, mhh)
        lea     rdi, [rsp+240]
        lea     rsi, [rsp+96]
        lea     rdx, [rsp]
        CFI_CALL(Lp384_jscalarmul_mul)
// mt3 = sqr(mR)
        lea     rdi, [rsp]
        lea     rsi, [rsp+144]
        CFI_CALL(Lp384_jscalarmul_sqr)
// mX1 = sub(mt3, mV)
        lea     rdi, [rsp+288]
        lea     rsi, [rsp]
        lea     rdx, [rsp+192]
        CFI_CALL(Lp384_jscalarmul_sub)
// mX2 = sub(mX1, mV)
        lea     rdi, [rsp]
        lea     rsi, [rsp+288]
        lea     rdx, [rsp+192]
        CFI_CALL(Lp384_jscalarmul_sub)
// mX = sub(mX2, mJ)
        lea     rdi, [rbx]
        lea     rsi, [rsp]
        lea     rdx, [rsp+240]
        CFI_CALL(Lp384_jscalarmul_sub)
// mw = sub(mX, mV)
        lea     rdi, [rsp]
        lea     rsi, [rbx]
        lea     rdx, [rsp+192]
        CFI_CALL(Lp384_jscalarmul_sub)
// mvv = sub(mw, mJ)
        lea     rdi, [rsp+192]
        lea     rsi, [rsp]
        lea     rdx, [rsp+240]
        CFI_CALL(Lp384_jscalarmul_sub)
// mZ = mul(Z, mh)
        lea     rdi, [rbx+96]
        lea     rsi, [rbx+96]
        lea     rdx, [rsp+96]
        CFI_CALL(Lp384_jscalarmul_mul)
// mN = dot(mr, mw, N, mJ)
        lea     rdi, [rbx+48]
        lea     rsi, [rsp+48]
        lea     rdx, [rsp]
        lea     rcx, [rbx+48]
        lea     r8, [rsp+240]
        CFI_CALL(Lp384_jscalarmul_dot)
// mL = dot(mw, mvv, mR, mN)
        lea     rdi, [rbx+144]
        lea     rsi, [rsp]
        lea     rdx, [rsp+192]
        lea     rcx, [rsp+144]
        lea     r8, [rbx+48]
        CFI_CALL(Lp384_jscalarmul_dot)
// mG = negsqr(mN)
        lea     rdi, [rbx+192]
        lea     rsi, [rbx+48]
        CFI_CALL(Lp384_jscalarmul_negsqr)
        CFI_INC_RSP(336)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_madd)

// ****************************************************************************
// Local routine: the end. Arguments: rdi = res, rsi = the state, rdx = F,
// rcx = NEGM. res := (X, Y, Z F) with Y = N / 2, negated if NEGM = 0.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_end)

Lp384_jscalarmul_end:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_DEC_RSP(56)
        mov     rbx, rdi
        mov     rbp, rsi
        mov     r12, rdx
        mov     r13, rcx
// zo = mul(Z, F): res.z
        lea     rdi, [rbx+96]
        lea     rsi, [rbp+96]
        lea     rdx, [r12]
        CFI_CALL(Lp384_jscalarmul_mul)
// t = half(N)
        lea     rdi, [rsp]
        lea     rsi, [rbp+48]
        CFI_CALL(Lp384_jscalarmul_half)
// yo = optneg(t): res.y = -t if NEGM = 0, else t
        lea     rdi, [rbx+48]
        mov     rsi, r13
        not     rsi
        mov     rdx, rsp
        CFI_CALL(Lp384_jscalarmul_optneg)
// res.x = X
        mov     rax, [rbp]
        mov     [rbx], rax
        mov     rax, [rbp+8]
        mov     [rbx+8], rax
        mov     rax, [rbp+16]
        mov     [rbx+16], rax
        mov     rax, [rbp+24]
        mov     [rbx+24], rax
        mov     rax, [rbp+32]
        mov     [rbx+32], rax
        mov     rax, [rbp+40]
        mov     [rbx+40], rax
        CFI_INC_RSP(56)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_end)

// ****************************************************************************
// Local copy of bignum_mul_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_mul)

Lp384_jscalarmul_mul:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(48)
        mov     rcx, rdx
        mov     rdx, [rcx]
        xor     ebp, ebp
        mulx    r9, r8, [rsi]
        mov     [rsp], r8
        mulx    r10, rbx, [rsi+8]
        adcx    r9, rbx
        mulx    r11, rbx, [rsi+16]
        adcx    r10, rbx
        mulx    r12, rbx, [rsi+24]
        adcx    r11, rbx
        mulx    r13, rbx, [rsi+32]
        adcx    r12, rbx
        mulx    r8, rbx, [rsi+40]
        adcx    r13, rbx
        adcx    r8, rbp
        mov     rdx, [rcx+8]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r9, rax
        adox    r10, rbx
        mov     [rsp+8], r9
        mulx    rbx, rax, [rsi+8]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r13, rax
        adox    r8, rbx
        mulx    r9, rax, [rsi+40]
        adcx    r8, rax
        adox    r9, rbp
        adcx    r9, rbp
        mov     rdx, [rcx+16]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mov     [rsp+16], r10
        mulx    rbx, rax, [rsi+8]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r8, rax
        adox    r9, rbx
        mulx    r10, rax, [rsi+40]
        adcx    r9, rax
        adox    r10, rbp
        adcx    r10, rbp
        mov     rdx, [rcx+24]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r11, rax
        adox    r12, rbx
        mov     [rsp+24], r11
        mulx    rbx, rax, [rsi+8]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r9, rax
        adox    r10, rbx
        mulx    r11, rax, [rsi+40]
        adcx    r10, rax
        adox    r11, rbp
        adcx    r11, rbp
        mov     rdx, [rcx+32]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r12, rax
        adox    r13, rbx
        mov     [rsp+32], r12
        mulx    rbx, rax, [rsi+8]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r10, rax
        adox    r11, rbx
        mulx    r12, rax, [rsi+40]
        adcx    r11, rax
        adox    r12, rbp
        adcx    r12, rbp
        mov     rdx, [rcx+40]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r13, rax
        adox    r8, rbx
        mov     [rsp+40], r13
        mulx    rbx, rax, [rsi+8]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r11, rax
        adox    r12, rbx
        mulx    r13, rax, [rsi+40]
        adcx    r12, rax
        adox    r13, rbp
        adcx    r13, rbp
        mov     rbx, [rsp+24]
        mov     rcx, [rsp+32]
        mov     rdx, [rsp+40]
        xor     ebp, ebp
        mov     esi, 1
        mov     r14, rbp
        add     rbx, r11
        adc     rcx, r12
        adc     rdx, r13
        adc     r8, r12
        adc     r9, r13
        adc     r14, 0
        mov     rax, r11
        shld    rbp, r13, 32
        shld    r13, r12, 32
        shld    r12, r11, 32
        shl     rax, 32
        sub     rbx, rax
        sbb     rax, r12
        sbb     r12, r13
        sbb     r13, rbp
        sbb     rbp, 0
        add     r12, r11
        adc     r13, rsi
        adc     rbp, 0
        add     rcx, rax
        adc     rdx, r12
        adc     r8, r13
        adc     r9, rbp
        adc     r10, r14
        mov     ebp, 0
        adc     rbp, 0
        mov     rsi, rbp
        mov     r11, [rsp]
        mov     r12, [rsp+8]
        mov     r13, [rsp+16]
        mov     r14, rbp
        add     r11, r8
        adc     r12, r9
        adc     r13, r10
        adc     rbx, r9
        adc     rcx, r10
        adc     r14, 0
        mov     rax, r8
        shld    rbp, r10, 32
        shld    r10, r9, 32
        shld    r9, r8, 32
        shl     rax, 32
        sub     r11, rax
        sbb     rax, r9
        sbb     r9, r10
        sbb     r10, rbp
        sbb     rbp, 0
        add     r9, r8
        adc     r10, rsi
        adc     rbp, 0
        add     r12, rax
        adc     r13, r9
        adc     rbx, r10
        adc     rcx, rbp
        adc     rdx, r14
        mov     rax, -1
        adc     rax, 0
        mov     r8d, eax
        mov     r9, rax
        xor     r9, r8
        lea     r10, [rax+rax]
        add     r11, r8
        adc     r12, r9
        adc     r13, r10
        adc     rbx, rax
        adc     rcx, rax
        adc     rdx, rax
        mov     [rdi], r11
        mov     [rdi+8], r12
        mov     [rdi+16], r13
        mov     [rdi+24], rbx
        mov     [rdi+32], rcx
        mov     [rdi+40], rdx
        CFI_INC_RSP(48)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_mul)

// ****************************************************************************
// Local copy of bignum_sqr_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_sqr)

Lp384_jscalarmul_sqr:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(48)
        mov     rdx, [rsi]
        mulx    rbp, rbx, [rsi+8]
        mulx    r15, r14, [rsi+24]
        mulx    r8, r13, [rsi+40]
        mov     rdx, [rsi+24]
        mulx    r10, r9, [rsi+32]
        xor     r12d, r12d
        mov     rdx, [rsi+16]
        mulx    rcx, rax, [rsi]
        adcx    rbp, rax
        adox    r14, rcx
        mulx    rcx, rax, [rsi+8]
        adcx    r14, rax
        adox    r15, rcx
        mov     rdx, [rsi+8]
        mulx    rcx, rax, [rsi+24]
        adcx    r15, rax
        adox    r13, rcx
        mulx    rcx, rax, [rsi+32]
        adcx    r13, rax
        adox    r8, rcx
        mulx    rcx, rax, [rsi+40]
        adcx    r8, rax
        adox    r9, rcx
        adcx    r9, r12
        adox    r10, r12
        adcx    r10, r12
        xor     r12d, r12d
        mov     rdx, [rsi+32]
        mulx    rcx, rax, [rsi]
        adcx    r15, rax
        adox    r13, rcx
        mov     rdx, [rsi+16]
        mulx    rcx, rax, [rsi+24]
        adcx    r13, rax
        adox    r8, rcx
        mulx    rcx, rax, [rsi+32]
        adcx    r8, rax
        adox    r9, rcx
        mulx    rcx, rax, [rsi+40]
        adcx    r9, rax
        adox    r10, rcx
        mov     rdx, [rsi+24]
        mulx    r11, rax, [rsi+40]
        adcx    r10, rax
        adox    r11, r12
        mov     rdx, [rsi+32]
        mulx    r12, rax, [rsi+40]
        adcx    r11, rax
        mov     eax, 0
        adox    r12, rax
        adcx    r12, rax
        xor     eax, eax
        mov     rdx, [rsi]
        mulx    rdx, rax, rdx
        mov     [rsp], rax
        adcx    rbx, rbx
        adox    rbx, rdx
        mov     rdx, [rsi+8]
        mov     [rsp+8], rbx
        mulx    rdx, rax, rdx
        adcx    rbp, rbp
        adox    rbp, rax
        adcx    r14, r14
        adox    r14, rdx
        mov     rdx, [rsi+16]
        mov     [rsp+16], rbp
        mulx    rdx, rax, rdx
        adcx    r15, r15
        adox    r15, rax
        adcx    r13, r13
        adox    r13, rdx
        mov     rdx, [rsi+24]
        mov     [rsp+24], r14
        mulx    rdx, rax, rdx
        adcx    r8, r8
        adox    r8, rax
        adcx    r9, r9
        adox    r9, rdx
        mov     rdx, [rsi+32]
        mov     [rsp+32], r15
        mulx    rdx, rax, rdx
        adcx    r10, r10
        adox    r10, rax
        adcx    r11, r11
        adox    r11, rdx
        mov     rdx, [rsi+40]
        mov     [rsp+40], r13
        mulx    r13, rax, rdx
        adcx    r12, r12
        adox    r12, rax
        mov     eax, 0
        adcx    r13, rax
        adox    r13, rax
        mov     rbx, [rsp+24]
        mov     rcx, [rsp+32]
        mov     rdx, [rsp+40]
        xor     ebp, ebp
        mov     esi, 1
        mov     r14, rbp
        add     rbx, r11
        adc     rcx, r12
        adc     rdx, r13
        adc     r8, r12
        adc     r9, r13
        adc     r14, 0
        mov     rax, r11
        shld    rbp, r13, 32
        shld    r13, r12, 32
        shld    r12, r11, 32
        shl     rax, 32
        sub     rbx, rax
        sbb     rax, r12
        sbb     r12, r13
        sbb     r13, rbp
        sbb     rbp, 0
        add     r12, r11
        adc     r13, rsi
        adc     rbp, 0
        add     rcx, rax
        adc     rdx, r12
        adc     r8, r13
        adc     r9, rbp
        adc     r10, r14
        mov     ebp, 0
        adc     rbp, 0
        mov     rsi, rbp
        mov     r11, [rsp]
        mov     r12, [rsp+8]
        mov     r13, [rsp+16]
        mov     r14, rbp
        add     r11, r8
        adc     r12, r9
        adc     r13, r10
        adc     rbx, r9
        adc     rcx, r10
        adc     r14, 0
        mov     rax, r8
        shld    rbp, r10, 32
        shld    r10, r9, 32
        shld    r9, r8, 32
        shl     rax, 32
        sub     r11, rax
        sbb     rax, r9
        sbb     r9, r10
        sbb     r10, rbp
        sbb     rbp, 0
        add     r9, r8
        adc     r10, rsi
        adc     rbp, 0
        add     r12, rax
        adc     r13, r9
        adc     rbx, r10
        adc     rcx, rbp
        adc     rdx, r14
        mov     rax, -1
        adc     rax, 0
        mov     r8d, eax
        mov     r9, rax
        xor     r9, r8
        lea     r10, [rax+rax]
        add     r11, r8
        adc     r12, r9
        adc     r13, r10
        adc     rbx, rax
        adc     rcx, rax
        adc     rdx, rax
        mov     [rdi], r11
        mov     [rdi+8], r12
        mov     [rdi+16], r13
        mov     [rdi+24], rbx
        mov     [rdi+32], rcx
        mov     [rdi+40], rdx
        CFI_INC_RSP(48)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_sqr)

// ****************************************************************************
// Local copy of bignum_add_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_add)

Lp384_jscalarmul_add:
        CFI_START
        mov     rax, [rsi]
        add     rax, [rdx]
        mov     rcx, [rsi+8]
        adc     rcx, [rdx+8]
        mov     r8, [rsi+16]
        adc     r8, [rdx+16]
        mov     r9, [rsi+24]
        adc     r9, [rdx+24]
        mov     r10, [rsi+32]
        adc     r10, [rdx+32]
        mov     r11, [rsi+40]
        adc     r11, [rdx+40]
        mov     edx, 0
        adc     rdx, rdx
        mov     rsi, 0xffffffff00000001
        add     rax, rsi
        mov     esi, 0x00000000ffffffff
        adc     rcx, rsi
        adc     r8, 1
        adc     r9, 0
        adc     r10, 0
        adc     r11, 0
        adc     rdx, -1
        and     rdx, rsi
        xor     rsi, rsi
        sub     rsi, rdx
        sub     rax, rsi
        mov     [rdi], rax
        sbb     rcx, rdx
        mov     [rdi+8], rcx
        sbb     rax, rax
        and     rdx, rsi
        neg     rax
        sbb     r8, rdx
        mov     [rdi+16], r8
        sbb     r9, 0
        mov     [rdi+24], r9
        sbb     r10, 0
        mov     [rdi+32], r10
        sbb     r11, 0
        mov     [rdi+40], r11
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_add)

// ****************************************************************************
// Local copy of bignum_sub_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_sub)

Lp384_jscalarmul_sub:
        CFI_START
        mov     rax, [rsi]
        sub     rax, [rdx]
        mov     rcx, [rsi+8]
        sbb     rcx, [rdx+8]
        mov     r8, [rsi+16]
        sbb     r8, [rdx+16]
        mov     r9, [rsi+24]
        sbb     r9, [rdx+24]
        mov     r10, [rsi+32]
        sbb     r10, [rdx+32]
        mov     r11, [rsi+40]
        sbb     r11, [rdx+40]
        sbb     rdx, rdx
        mov     esi, 0x00000000ffffffff
        and     rdx, rsi
        xor     rsi, rsi
        sub     rsi, rdx
        sub     rax, rsi
        mov     [rdi], rax
        sbb     rcx, rdx
        mov     [rdi+8], rcx
        sbb     rax, rax
        and     rdx, rsi
        neg     rax
        sbb     r8, rdx
        mov     [rdi+16], r8
        sbb     r9, 0
        mov     [rdi+24], r9
        sbb     r10, 0
        mov     [rdi+32], r10
        sbb     r11, 0
        mov     [rdi+40], r11
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_sub)

// ****************************************************************************
// Local copy of bignum_neg_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_neg)

Lp384_jscalarmul_neg:
        CFI_START
        mov     rax, [rsi]
        or      rax, [rsi+8]
        mov     rcx, [rsi+16]
        or      rcx, [rsi+24]
        mov     rdx, [rsi+32]
        or      rdx, [rsi+40]
        or      rax, rcx
        or      rax, rdx
        neg     rax
        sbb     r10, r10
        mov     eax, 0x00000000ffffffff
        and     rax, r10
        mov     rcx, 0xffffffff00000000
        and     rcx, r10
        mov     rdx, 0xfffffffffffffffe
        and     rdx, r10
        mov     r8, r10
        mov     r9, r10
        sub     rax, [rsi]
        sbb     rcx, [rsi+8]
        sbb     rdx, [rsi+16]
        sbb     r8, [rsi+24]
        sbb     r9, [rsi+32]
        sbb     r10, [rsi+40]
        mov     [rdi], rax
        mov     [rdi+8], rcx
        mov     [rdi+16], rdx
        mov     [rdi+24], r8
        mov     [rdi+32], r9
        mov     [rdi+40], r10
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_neg)

// ****************************************************************************
// Local copy of bignum_half_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_half)

Lp384_jscalarmul_half:
        CFI_START
        mov     rax, [rsi]
        mov     r9d, 1
        and     r9, rax
        neg     r9
        mov     ecx, 0x00000000ffffffff
        and     rcx, r9
        mov     rdx, rcx
        xor     rdx, r9
        mov     r8, r9
        add     r8, r8
        and     r8, r9
        mov     r10, r9
        mov     r11, r9
        add     rcx, rax
        adc     rdx, [rsi+8]
        adc     r8, [rsi+16]
        adc     r9, [rsi+24]
        adc     r10, [rsi+32]
        adc     r11, [rsi+40]
        sbb     rax, rax
        shrd    rcx, rdx, 1
        mov     [rdi], rcx
        shrd    rdx, r8, 1
        mov     [rdi+8], rdx
        shrd    r8, r9, 1
        mov     [rdi+16], r8
        shrd    r9, r10, 1
        mov     [rdi+24], r9
        shrd    r10, r11, 1
        mov     [rdi+32], r10
        shrd    r11, rax, 1
        mov     [rdi+40], r11
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_half)

// ****************************************************************************
// Local copy of bignum_triple_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_triple)

Lp384_jscalarmul_triple:
        CFI_START
        CFI_PUSH(rbx)
        xor     eax, eax
        mov     rdx, [rsi]
        mov     r8, rdx
        adcx    rdx, rdx
        adox    r8, rdx
        mov     rdx, [rsi+8]
        mov     r9, rdx
        adcx    rdx, rdx
        adox    r9, rdx
        mov     rdx, [rsi+16]
        mov     r10, rdx
        adcx    rdx, rdx
        adox    r10, rdx
        mov     rdx, [rsi+24]
        mov     r11, rdx
        adcx    rdx, rdx
        adox    r11, rdx
        mov     rdx, [rsi+32]
        mov     rbx, rdx
        adcx    rdx, rdx
        adox    rbx, rdx
        mov     rdx, [rsi+40]
        mov     rsi, rdx
        adcx    rdx, rdx
        adox    rsi, rdx
        mov     edx, 1
        adcx    rdx, rax
        adox    rdx, rax
        mov     rcx, rdx
        shl     rcx, 32
        mov     rax, rdx
        sub     rax, rcx
        sbb     rcx, 0
        add     r8, rax
        adc     r9, rcx
        adc     r10, rdx
        adc     r11, 0
        adc     rbx, 0
        adc     rsi, 0
        sbb     rcx, rcx
        not     rcx
        mov     edx, 0x00000000ffffffff
        xor     eax, eax
        and     rdx, rcx
        sub     rax, rdx
        neg     rcx
        sub     r8, rax
        mov     [rdi], r8
        sbb     r9, rdx
        mov     [rdi+8], r9
        sbb     r10, rcx
        mov     [rdi+16], r10
        sbb     r11, 0
        mov     [rdi+24], r11
        sbb     rbx, 0
        mov     [rdi+32], rbx
        sbb     rsi, 0
        mov     [rdi+40], rsi
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_triple)

// ****************************************************************************
// Local copy of bignum_optneg_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_optneg)

Lp384_jscalarmul_optneg:
        CFI_START
        mov     rax, [rdx]
        or      rax, [rdx+8]
        mov     rcx, [rdx+16]
        or      rcx, [rdx+24]
        mov     r8, [rdx+32]
        or      r8, [rdx+40]
        or      rax, rcx
        or      rax, r8
        neg     rax
        sbb     rax, rax
        and     rsi, rax
        neg     rsi
        sbb     rsi, rsi
        not     rsi
        mov     eax, 0x00000000ffffffff
        or      rax, rsi
        mov     rcx, 0xffffffff00000000
        or      rcx, rsi
        mov     r8, 0xfffffffffffffffe
        or      r8, rsi
        mov     r9, 0xffffffffffffffff
        mov     r10, r9
        mov     r11, r9
        sub     rax, [rdx]
        sbb     rcx, [rdx+8]
        sbb     r8, [rdx+16]
        sbb     r9, [rdx+24]
        sbb     r10, [rdx+32]
        sbb     r11, [rdx+40]
        xor     rax, rsi
        mov     [rdi], rax
        xor     rcx, rsi
        mov     [rdi+8], rcx
        xor     r8, rsi
        mov     [rdi+16], r8
        xor     r9, rsi
        mov     [rdi+24], r9
        xor     r10, rsi
        mov     [rdi+32], r10
        xor     r11, rsi
        mov     [rdi+40], r11
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_optneg)

// ****************************************************************************
// Local routine dot:
// z = (a * b + c * d) mod p_384 (rdi = z, rsi = a, rdx = b, rcx = c,
// r8 = d; inputs < 2^384): c * d, then the rows of a * b with it added,
// and one reduction of the 13-word sum (top word <= 1).
// The reduction: two 3-word folds of the words above 2^384 (2^384 ==
// 2^128 + 2^96 - 2^32 + 1 mod p_384), the first with a bias of 2^384,
// then p_384 added unless the second carries out (removing the bias).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_dot)

Lp384_jscalarmul_dot:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(176)
        mov     [rsp+64], rsi
        mov     [rsp+72], rdx
        mov     rsi, rcx
        mov     rcx, r8
        mov     rdx, [rcx]
        xor     ebp, ebp
        mulx    r9, r8, [rsi]
        mov     [rsp+80], r8
        mulx    r10, rbx, [rsi+8]
        adcx    r9, rbx
        mulx    r11, rbx, [rsi+16]
        adcx    r10, rbx
        mulx    r12, rbx, [rsi+24]
        adcx    r11, rbx
        mulx    r13, rbx, [rsi+32]
        adcx    r12, rbx
        mulx    r8, rbx, [rsi+40]
        adcx    r13, rbx
        adcx    r8, rbp
        mov     rdx, [rcx+8]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r9, rax
        adox    r10, rbx
        mov     [rsp+88], r9
        mulx    rbx, rax, [rsi+8]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r13, rax
        adox    r8, rbx
        mulx    r9, rax, [rsi+40]
        adcx    r8, rax
        adox    r9, rbp
        adcx    r9, rbp
        mov     rdx, [rcx+16]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mov     [rsp+96], r10
        mulx    rbx, rax, [rsi+8]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r8, rax
        adox    r9, rbx
        mulx    r10, rax, [rsi+40]
        adcx    r9, rax
        adox    r10, rbp
        adcx    r10, rbp
        mov     rdx, [rcx+24]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r11, rax
        adox    r12, rbx
        mov     [rsp+104], r11
        mulx    rbx, rax, [rsi+8]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r9, rax
        adox    r10, rbx
        mulx    r11, rax, [rsi+40]
        adcx    r10, rax
        adox    r11, rbp
        adcx    r11, rbp
        mov     rdx, [rcx+32]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r12, rax
        adox    r13, rbx
        mov     [rsp+112], r12
        mulx    rbx, rax, [rsi+8]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r10, rax
        adox    r11, rbx
        mulx    r12, rax, [rsi+40]
        adcx    r11, rax
        adox    r12, rbp
        adcx    r12, rbp
        mov     rdx, [rcx+40]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r13, rax
        adox    r8, rbx
        mov     [rsp+120], r13
        mulx    rbx, rax, [rsi+8]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r11, rax
        adox    r12, rbx
        mulx    r13, rax, [rsi+40]
        adcx    r12, rax
        adox    r13, rbp
        adcx    r13, rbp
        mov     [rsp+128], r8
        mov     [rsp+136], r9
        mov     [rsp+144], r10
        mov     [rsp+152], r11
        mov     [rsp+160], r12
        mov     [rsp+168], r13
        mov     rsi, [rsp+64]
        mov     rcx, [rsp+72]
        mov     rdx, [rcx]
        xor     ebp, ebp
        mulx    r9, r8, [rsi]
        adox    r8, [rsp+80]
        mov     [rsp], r8
        mulx    r10, rbx, [rsi+8]
        adcx    r9, rbx
        adox    r9, [rsp+88]
        mulx    r11, rbx, [rsi+16]
        adcx    r10, rbx
        adox    r10, [rsp+96]
        mulx    r12, rbx, [rsi+24]
        adcx    r11, rbx
        adox    r11, [rsp+104]
        mulx    r13, rbx, [rsi+32]
        adcx    r12, rbx
        adox    r12, [rsp+112]
        mulx    r8, rbx, [rsi+40]
        adcx    r13, rbx
        adox    r13, [rsp+120]
        adcx    r8, rbp
        adox    r8, rbp
        mov     rdx, [rcx+8]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r9, rax
        adox    r10, rbx
        mov     [rsp+8], r9
        mulx    rbx, rax, [rsi+8]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r13, rax
        adox    r8, rbx
        mulx    r9, rax, [rsi+40]
        adcx    r8, rax
        adox    r9, rbp
        adcx    r9, rbp
        mov     rdx, [rcx+16]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mov     [rsp+16], r10
        mulx    rbx, rax, [rsi+8]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r8, rax
        adox    r9, rbx
        mulx    r10, rax, [rsi+40]
        adcx    r9, rax
        adox    r10, rbp
        adcx    r10, rbp
        mov     rdx, [rcx+24]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r11, rax
        adox    r12, rbx
        mov     [rsp+24], r11
        mulx    rbx, rax, [rsi+8]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r9, rax
        adox    r10, rbx
        mulx    r11, rax, [rsi+40]
        adcx    r10, rax
        adox    r11, rbp
        adcx    r11, rbp
        mov     rdx, [rcx+32]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r12, rax
        adox    r13, rbx
        mov     [rsp+32], r12
        mulx    rbx, rax, [rsi+8]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r10, rax
        adox    r11, rbx
        mulx    r12, rax, [rsi+40]
        adcx    r11, rax
        adox    r12, rbp
        adcx    r12, rbp
        mov     rdx, [rcx+40]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r13, rax
        adox    r8, rbx
        mov     [rsp+40], r13
        mulx    rbx, rax, [rsi+8]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r11, rax
        adox    r12, rbx
        mulx    r13, rax, [rsi+40]
        adcx    r12, rax
        adox    r13, rbp
        adcx    r13, rbp
        add     r8, [rsp+128]
        adc     r9, [rsp+136]
        adc     r10, [rsp+144]
        adc     r11, [rsp+152]
        adc     r12, [rsp+160]
        adc     r13, [rsp+168]
        mov     eax, 0
        adc     rax, 0
        mov     [rsp+48], rax
        mov     rbx, [rsp+24]
        mov     rcx, [rsp+32]
        mov     rdx, [rsp+40]
        mov     rbp, [rsp+48]
        lea     rsi, [rbp+1]
        mov     r14, rbp
        add     rbx, r11
        adc     rcx, r12
        adc     rdx, r13
        adc     r8, r12
        adc     r9, r13
        adc     r14, 0
        mov     rax, r11
        shld    rbp, r13, 32
        shld    r13, r12, 32
        shld    r12, r11, 32
        shl     rax, 32
        sub     rbx, rax
        sbb     rax, r12
        sbb     r12, r13
        sbb     r13, rbp
        sbb     rbp, 0
        add     r12, r11
        adc     r13, rsi
        adc     rbp, 0
        add     rcx, rax
        adc     rdx, r12
        adc     r8, r13
        adc     r9, rbp
        adc     r10, r14
        mov     ebp, 0
        adc     rbp, 0
        mov     rsi, rbp
        mov     r11, [rsp]
        mov     r12, [rsp+8]
        mov     r13, [rsp+16]
        mov     r14, rbp
        add     r11, r8
        adc     r12, r9
        adc     r13, r10
        adc     rbx, r9
        adc     rcx, r10
        adc     r14, 0
        mov     rax, r8
        shld    rbp, r10, 32
        shld    r10, r9, 32
        shld    r9, r8, 32
        shl     rax, 32
        sub     r11, rax
        sbb     rax, r9
        sbb     r9, r10
        sbb     r10, rbp
        sbb     rbp, 0
        add     r9, r8
        adc     r10, rsi
        adc     rbp, 0
        add     r12, rax
        adc     r13, r9
        adc     rbx, r10
        adc     rcx, rbp
        adc     rdx, r14
        mov     rax, -1
        adc     rax, 0
        mov     r8d, eax
        mov     r9, rax
        xor     r9, r8
        lea     r10, [rax+rax]
        add     r11, r8
        adc     r12, r9
        adc     r13, r10
        adc     rbx, rax
        adc     rcx, rax
        adc     rdx, rax
        mov     [rdi], r11
        mov     [rdi+8], r12
        mov     [rdi+16], r13
        mov     [rdi+24], rbx
        mov     [rdi+32], rcx
        mov     [rdi+40], rdx
        CFI_INC_RSP(176)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_dot)

// ****************************************************************************
// Local routine dotsq:
// z = (a * b + c^2) mod p_384 (rdi = z, rsi = a, rdx = b, rcx = c; inputs
// < 2^384): c^2 (the code of bignum_sqr_p384), then the rows of a * b with
// it added, and one reduction.
// The reduction: two 3-word folds of the words above 2^384 (2^384 ==
// 2^128 + 2^96 - 2^32 + 1 mod p_384), the first with a bias of 2^384,
// then p_384 added unless the second carries out (removing the bias).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_dotsq)

Lp384_jscalarmul_dotsq:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(176)
        mov     [rsp+64], rsi
        mov     [rsp+72], rdx
        mov     rsi, rcx
        mov     rdx, [rsi]
        mulx    rbp, rbx, [rsi+8]
        mulx    r15, r14, [rsi+24]
        mulx    r8, r13, [rsi+40]
        mov     rdx, [rsi+24]
        mulx    r10, r9, [rsi+32]
        xor     r12d, r12d
        mov     rdx, [rsi+16]
        mulx    rcx, rax, [rsi]
        adcx    rbp, rax
        adox    r14, rcx
        mulx    rcx, rax, [rsi+8]
        adcx    r14, rax
        adox    r15, rcx
        mov     rdx, [rsi+8]
        mulx    rcx, rax, [rsi+24]
        adcx    r15, rax
        adox    r13, rcx
        mulx    rcx, rax, [rsi+32]
        adcx    r13, rax
        adox    r8, rcx
        mulx    rcx, rax, [rsi+40]
        adcx    r8, rax
        adox    r9, rcx
        adcx    r9, r12
        adox    r10, r12
        adcx    r10, r12
        xor     r12d, r12d
        mov     rdx, [rsi+32]
        mulx    rcx, rax, [rsi]
        adcx    r15, rax
        adox    r13, rcx
        mov     rdx, [rsi+16]
        mulx    rcx, rax, [rsi+24]
        adcx    r13, rax
        adox    r8, rcx
        mulx    rcx, rax, [rsi+32]
        adcx    r8, rax
        adox    r9, rcx
        mulx    rcx, rax, [rsi+40]
        adcx    r9, rax
        adox    r10, rcx
        mov     rdx, [rsi+24]
        mulx    r11, rax, [rsi+40]
        adcx    r10, rax
        adox    r11, r12
        mov     rdx, [rsi+32]
        mulx    r12, rax, [rsi+40]
        adcx    r11, rax
        mov     eax, 0
        adox    r12, rax
        adcx    r12, rax
        xor     eax, eax
        mov     rdx, [rsi]
        mulx    rdx, rax, rdx
        mov     [rsp+80], rax
        adcx    rbx, rbx
        adox    rbx, rdx
        mov     rdx, [rsi+8]
        mov     [rsp+88], rbx
        mulx    rdx, rax, rdx
        adcx    rbp, rbp
        adox    rbp, rax
        adcx    r14, r14
        adox    r14, rdx
        mov     rdx, [rsi+16]
        mov     [rsp+96], rbp
        mulx    rdx, rax, rdx
        adcx    r15, r15
        adox    r15, rax
        adcx    r13, r13
        adox    r13, rdx
        mov     rdx, [rsi+24]
        mov     [rsp+104], r14
        mulx    rdx, rax, rdx
        adcx    r8, r8
        adox    r8, rax
        adcx    r9, r9
        adox    r9, rdx
        mov     rdx, [rsi+32]
        mov     [rsp+112], r15
        mulx    rdx, rax, rdx
        adcx    r10, r10
        adox    r10, rax
        adcx    r11, r11
        adox    r11, rdx
        mov     rdx, [rsi+40]
        mov     [rsp+120], r13
        mulx    r13, rax, rdx
        adcx    r12, r12
        adox    r12, rax
        mov     eax, 0
        adcx    r13, rax
        adox    r13, rax
        mov     [rsp+128], r8
        mov     [rsp+136], r9
        mov     [rsp+144], r10
        mov     [rsp+152], r11
        mov     [rsp+160], r12
        mov     [rsp+168], r13
        mov     rsi, [rsp+64]
        mov     rcx, [rsp+72]
        mov     rdx, [rcx]
        xor     ebp, ebp
        mulx    r9, r8, [rsi]
        adox    r8, [rsp+80]
        mov     [rsp], r8
        mulx    r10, rbx, [rsi+8]
        adcx    r9, rbx
        adox    r9, [rsp+88]
        mulx    r11, rbx, [rsi+16]
        adcx    r10, rbx
        adox    r10, [rsp+96]
        mulx    r12, rbx, [rsi+24]
        adcx    r11, rbx
        adox    r11, [rsp+104]
        mulx    r13, rbx, [rsi+32]
        adcx    r12, rbx
        adox    r12, [rsp+112]
        mulx    r8, rbx, [rsi+40]
        adcx    r13, rbx
        adox    r13, [rsp+120]
        adcx    r8, rbp
        adox    r8, rbp
        mov     rdx, [rcx+8]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r9, rax
        adox    r10, rbx
        mov     [rsp+8], r9
        mulx    rbx, rax, [rsi+8]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r13, rax
        adox    r8, rbx
        mulx    r9, rax, [rsi+40]
        adcx    r8, rax
        adox    r9, rbp
        adcx    r9, rbp
        mov     rdx, [rcx+16]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mov     [rsp+16], r10
        mulx    rbx, rax, [rsi+8]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r8, rax
        adox    r9, rbx
        mulx    r10, rax, [rsi+40]
        adcx    r9, rax
        adox    r10, rbp
        adcx    r10, rbp
        mov     rdx, [rcx+24]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r11, rax
        adox    r12, rbx
        mov     [rsp+24], r11
        mulx    rbx, rax, [rsi+8]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r9, rax
        adox    r10, rbx
        mulx    r11, rax, [rsi+40]
        adcx    r10, rax
        adox    r11, rbp
        adcx    r11, rbp
        mov     rdx, [rcx+32]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r12, rax
        adox    r13, rbx
        mov     [rsp+32], r12
        mulx    rbx, rax, [rsi+8]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r10, rax
        adox    r11, rbx
        mulx    r12, rax, [rsi+40]
        adcx    r11, rax
        adox    r12, rbp
        adcx    r12, rbp
        mov     rdx, [rcx+40]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r13, rax
        adox    r8, rbx
        mov     [rsp+40], r13
        mulx    rbx, rax, [rsi+8]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r11, rax
        adox    r12, rbx
        mulx    r13, rax, [rsi+40]
        adcx    r12, rax
        adox    r13, rbp
        adcx    r13, rbp
        add     r8, [rsp+128]
        adc     r9, [rsp+136]
        adc     r10, [rsp+144]
        adc     r11, [rsp+152]
        adc     r12, [rsp+160]
        adc     r13, [rsp+168]
        mov     eax, 0
        adc     rax, 0
        mov     [rsp+48], rax
        mov     rbx, [rsp+24]
        mov     rcx, [rsp+32]
        mov     rdx, [rsp+40]
        mov     rbp, [rsp+48]
        lea     rsi, [rbp+1]
        mov     r14, rbp
        add     rbx, r11
        adc     rcx, r12
        adc     rdx, r13
        adc     r8, r12
        adc     r9, r13
        adc     r14, 0
        mov     rax, r11
        shld    rbp, r13, 32
        shld    r13, r12, 32
        shld    r12, r11, 32
        shl     rax, 32
        sub     rbx, rax
        sbb     rax, r12
        sbb     r12, r13
        sbb     r13, rbp
        sbb     rbp, 0
        add     r12, r11
        adc     r13, rsi
        adc     rbp, 0
        add     rcx, rax
        adc     rdx, r12
        adc     r8, r13
        adc     r9, rbp
        adc     r10, r14
        mov     ebp, 0
        adc     rbp, 0
        mov     rsi, rbp
        mov     r11, [rsp]
        mov     r12, [rsp+8]
        mov     r13, [rsp+16]
        mov     r14, rbp
        add     r11, r8
        adc     r12, r9
        adc     r13, r10
        adc     rbx, r9
        adc     rcx, r10
        adc     r14, 0
        mov     rax, r8
        shld    rbp, r10, 32
        shld    r10, r9, 32
        shld    r9, r8, 32
        shl     rax, 32
        sub     r11, rax
        sbb     rax, r9
        sbb     r9, r10
        sbb     r10, rbp
        sbb     rbp, 0
        add     r9, r8
        adc     r10, rsi
        adc     rbp, 0
        add     r12, rax
        adc     r13, r9
        adc     rbx, r10
        adc     rcx, rbp
        adc     rdx, r14
        mov     rax, -1
        adc     rax, 0
        mov     r8d, eax
        mov     r9, rax
        xor     r9, r8
        lea     r10, [rax+rax]
        add     r11, r8
        adc     r12, r9
        adc     r13, r10
        adc     rbx, rax
        adc     rcx, rax
        adc     rdx, rax
        mov     [rdi], r11
        mov     [rdi+8], r12
        mov     [rdi+16], r13
        mov     [rdi+24], rbx
        mov     [rdi+32], rcx
        mov     [rdi+40], rdx
        CFI_INC_RSP(176)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_dotsq)

// ****************************************************************************
// Local routine sqr2dot:
// z = (a^2 + 2 * b * c) mod p_384 (rdi = z, rsi = a, rdx = b, rcx = c;
// inputs < 2^384): b * c, then the off-diagonal products of a^2 with it
// added before the doubling, the diagonal, and one reduction.
// The reduction: two 3-word folds of the words above 2^384 (2^384 ==
// 2^128 + 2^96 - 2^32 + 1 mod p_384), the first with a bias of 2^384,
// then p_384 added unless the second carries out (removing the bias).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_sqr2dot)

Lp384_jscalarmul_sqr2dot:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(176)
        mov     [rsp+56], rdi
        mov     [rsp+64], rsi
        mov     rsi, rdx
        mov     rdx, [rcx]
        xor     ebp, ebp
        mulx    r9, r8, [rsi]
        mov     [rsp+80], r8
        mulx    r10, rbx, [rsi+8]
        adcx    r9, rbx
        mulx    r11, rbx, [rsi+16]
        adcx    r10, rbx
        mulx    r12, rbx, [rsi+24]
        adcx    r11, rbx
        mulx    r13, rbx, [rsi+32]
        adcx    r12, rbx
        mulx    r8, rbx, [rsi+40]
        adcx    r13, rbx
        adcx    r8, rbp
        mov     rdx, [rcx+8]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r9, rax
        adox    r10, rbx
        mov     [rsp+88], r9
        mulx    rbx, rax, [rsi+8]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r13, rax
        adox    r8, rbx
        mulx    r9, rax, [rsi+40]
        adcx    r8, rax
        adox    r9, rbp
        adcx    r9, rbp
        mov     rdx, [rcx+16]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mov     [rsp+96], r10
        mulx    rbx, rax, [rsi+8]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r8, rax
        adox    r9, rbx
        mulx    r10, rax, [rsi+40]
        adcx    r9, rax
        adox    r10, rbp
        adcx    r10, rbp
        mov     rdx, [rcx+24]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r11, rax
        adox    r12, rbx
        mov     [rsp+104], r11
        mulx    rbx, rax, [rsi+8]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r9, rax
        adox    r10, rbx
        mulx    r11, rax, [rsi+40]
        adcx    r10, rax
        adox    r11, rbp
        adcx    r11, rbp
        mov     rdx, [rcx+32]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r12, rax
        adox    r13, rbx
        mov     [rsp+112], r12
        mulx    rbx, rax, [rsi+8]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r10, rax
        adox    r11, rbx
        mulx    r12, rax, [rsi+40]
        adcx    r11, rax
        adox    r12, rbp
        adcx    r12, rbp
        mov     rdx, [rcx+40]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r13, rax
        adox    r8, rbx
        mov     [rsp+120], r13
        mulx    rbx, rax, [rsi+8]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r11, rax
        adox    r12, rbx
        mulx    r13, rax, [rsi+40]
        adcx    r12, rax
        adox    r13, rbp
        adcx    r13, rbp
        mov     [rsp+128], r8
        mov     [rsp+136], r9
        mov     [rsp+144], r10
        mov     [rsp+152], r11
        mov     [rsp+160], r12
        mov     [rsp+168], r13
        mov     rsi, [rsp+64]
        mov     rdx, [rsi]
        mulx    rbp, rbx, [rsi+8]
        mulx    r15, r14, [rsi+24]
        mulx    r8, r13, [rsi+40]
        mov     rdx, [rsi+24]
        mulx    r10, r9, [rsi+32]
        xor     r12d, r12d
        mov     rdx, [rsi+16]
        mulx    rcx, rax, [rsi]
        adcx    rbp, rax
        adox    r14, rcx
        mulx    rcx, rax, [rsi+8]
        adcx    r14, rax
        adox    r15, rcx
        mov     rdx, [rsi+8]
        mulx    rcx, rax, [rsi+24]
        adcx    r15, rax
        adox    r13, rcx
        mulx    rcx, rax, [rsi+32]
        adcx    r13, rax
        adox    r8, rcx
        mulx    rcx, rax, [rsi+40]
        adcx    r8, rax
        adox    r9, rcx
        adcx    r9, r12
        adox    r10, r12
        adcx    r10, r12
        xor     r12d, r12d
        mov     rdx, [rsi+32]
        mulx    rcx, rax, [rsi]
        adcx    r15, rax
        adox    r13, rcx
        mov     rdx, [rsi+16]
        mulx    rcx, rax, [rsi+24]
        adcx    r13, rax
        adox    r8, rcx
        mulx    rcx, rax, [rsi+32]
        adcx    r8, rax
        adox    r9, rcx
        mulx    rcx, rax, [rsi+40]
        adcx    r9, rax
        adox    r10, rcx
        mov     rdx, [rsi+24]
        mulx    r11, rax, [rsi+40]
        adcx    r10, rax
        adox    r11, r12
        mov     rdx, [rsi+32]
        mulx    r12, rax, [rsi+40]
        adcx    r11, rax
        mov     eax, 0
        adox    r12, rax
        adcx    r12, rax
        mov     rcx, [rsp+80]
        add     rbx, [rsp+88]
        adc     rbp, [rsp+96]
        adc     r14, [rsp+104]
        adc     r15, [rsp+112]
        adc     r13, [rsp+120]
        adc     r8, [rsp+128]
        adc     r9, [rsp+136]
        adc     r10, [rsp+144]
        adc     r11, [rsp+152]
        adc     r12, [rsp+160]
        mov     rdi, [rsp+168]
        adc     rdi, 0
        mov     eax, 0
        adc     rax, 0
        mov     [rsp+48], rax
        xor     eax, eax
        mov     rdx, [rsi]
        mulx    rdx, rax, rdx
        adcx    rcx, rcx
        adox    rcx, rax
        mov     [rsp], rcx
        adcx    rbx, rbx
        adox    rbx, rdx
        mov     rdx, [rsi+8]
        mov     [rsp+8], rbx
        mulx    rdx, rax, rdx
        adcx    rbp, rbp
        adox    rbp, rax
        adcx    r14, r14
        adox    r14, rdx
        mov     rdx, [rsi+16]
        mov     [rsp+16], rbp
        mulx    rdx, rax, rdx
        adcx    r15, r15
        adox    r15, rax
        adcx    r13, r13
        adox    r13, rdx
        mov     rdx, [rsi+24]
        mov     [rsp+24], r14
        mulx    rdx, rax, rdx
        adcx    r8, r8
        adox    r8, rax
        adcx    r9, r9
        adox    r9, rdx
        mov     rdx, [rsi+32]
        mov     [rsp+32], r15
        mulx    rdx, rax, rdx
        adcx    r10, r10
        adox    r10, rax
        adcx    r11, r11
        adox    r11, rdx
        mov     rdx, [rsi+40]
        mov     [rsp+40], r13
        mulx    r13, rax, rdx
        adcx    r12, r12
        adox    r12, rax
        adcx    rdi, rdi
        adox    rdi, r13
        mov     r13, rdi
        mov     rax, [rsp+48]
        mov     ecx, 0
        adcx    rax, rax
        adox    rax, rcx
        mov     [rsp+48], rax
        mov     rdi, [rsp+56]
        mov     rbx, [rsp+24]
        mov     rcx, [rsp+32]
        mov     rdx, [rsp+40]
        mov     rbp, [rsp+48]
        lea     rsi, [rbp+1]
        mov     r14, rbp
        add     rbx, r11
        adc     rcx, r12
        adc     rdx, r13
        adc     r8, r12
        adc     r9, r13
        adc     r14, 0
        mov     rax, r11
        shld    rbp, r13, 32
        shld    r13, r12, 32
        shld    r12, r11, 32
        shl     rax, 32
        sub     rbx, rax
        sbb     rax, r12
        sbb     r12, r13
        sbb     r13, rbp
        sbb     rbp, 0
        add     r12, r11
        adc     r13, rsi
        adc     rbp, 0
        add     rcx, rax
        adc     rdx, r12
        adc     r8, r13
        adc     r9, rbp
        adc     r10, r14
        mov     ebp, 0
        adc     rbp, 0
        mov     rsi, rbp
        mov     r11, [rsp]
        mov     r12, [rsp+8]
        mov     r13, [rsp+16]
        mov     r14, rbp
        add     r11, r8
        adc     r12, r9
        adc     r13, r10
        adc     rbx, r9
        adc     rcx, r10
        adc     r14, 0
        mov     rax, r8
        shld    rbp, r10, 32
        shld    r10, r9, 32
        shld    r9, r8, 32
        shl     rax, 32
        sub     r11, rax
        sbb     rax, r9
        sbb     r9, r10
        sbb     r10, rbp
        sbb     rbp, 0
        add     r9, r8
        adc     r10, rsi
        adc     rbp, 0
        add     r12, rax
        adc     r13, r9
        adc     rbx, r10
        adc     rcx, rbp
        adc     rdx, r14
        mov     rax, -1
        adc     rax, 0
        mov     r8d, eax
        mov     r9, rax
        xor     r9, r8
        lea     r10, [rax+rax]
        add     r11, r8
        adc     r12, r9
        adc     r13, r10
        adc     rbx, rax
        adc     rcx, rax
        adc     rdx, rax
        mov     [rdi], r11
        mov     [rdi+8], r12
        mov     [rdi+16], r13
        mov     [rdi+24], rbx
        mov     [rdi+32], rcx
        mov     [rdi+40], rdx
        CFI_INC_RSP(176)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_sqr2dot)

// ****************************************************************************
// Local routine sqrplus:
// z = (a^2 + 2 * s) mod p_384 (rdi = z, rsi = a, rdx = s; inputs
// < 2^384): s added to the off-diagonal products of a^2 before the
// doubling, the diagonal, and one reduction.
// The reduction: two 3-word folds of the words above 2^384 (2^384 ==
// 2^128 + 2^96 - 2^32 + 1 mod p_384), the first with a bias of 2^384,
// then p_384 added unless the second carries out (removing the bias).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_sqrplus)

Lp384_jscalarmul_sqrplus:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(176)
        mov     [rsp+56], rdi
        mov     [rsp+72], rdx
        mov     rdx, [rsi]
        mulx    rbp, rbx, [rsi+8]
        mulx    r15, r14, [rsi+24]
        mulx    r8, r13, [rsi+40]
        mov     rdx, [rsi+24]
        mulx    r10, r9, [rsi+32]
        xor     r12d, r12d
        mov     rdx, [rsi+16]
        mulx    rcx, rax, [rsi]
        adcx    rbp, rax
        adox    r14, rcx
        mulx    rcx, rax, [rsi+8]
        adcx    r14, rax
        adox    r15, rcx
        mov     rdx, [rsi+8]
        mulx    rcx, rax, [rsi+24]
        adcx    r15, rax
        adox    r13, rcx
        mulx    rcx, rax, [rsi+32]
        adcx    r13, rax
        adox    r8, rcx
        mulx    rcx, rax, [rsi+40]
        adcx    r8, rax
        adox    r9, rcx
        adcx    r9, r12
        adox    r10, r12
        adcx    r10, r12
        xor     r12d, r12d
        mov     rdx, [rsi+32]
        mulx    rcx, rax, [rsi]
        adcx    r15, rax
        adox    r13, rcx
        mov     rdx, [rsi+16]
        mulx    rcx, rax, [rsi+24]
        adcx    r13, rax
        adox    r8, rcx
        mulx    rcx, rax, [rsi+32]
        adcx    r8, rax
        adox    r9, rcx
        mulx    rcx, rax, [rsi+40]
        adcx    r9, rax
        adox    r10, rcx
        mov     rdx, [rsi+24]
        mulx    r11, rax, [rsi+40]
        adcx    r10, rax
        adox    r11, r12
        mov     rdx, [rsi+32]
        mulx    r12, rax, [rsi+40]
        adcx    r11, rax
        mov     eax, 0
        adox    r12, rax
        adcx    r12, rax
        mov     rdi, [rsp+72]
        mov     rcx, [rdi]
        add     rbx, [rdi+8]
        adc     rbp, [rdi+16]
        adc     r14, [rdi+24]
        adc     r15, [rdi+32]
        adc     r13, [rdi+40]
        adc     r8, 0
        adc     r9, 0
        adc     r10, 0
        adc     r11, 0
        adc     r12, 0
        mov     edi, 0
        adc     rdi, 0
        mov     eax, 0
        adc     rax, 0
        mov     [rsp+48], rax
        xor     eax, eax
        mov     rdx, [rsi]
        mulx    rdx, rax, rdx
        adcx    rcx, rcx
        adox    rcx, rax
        mov     [rsp], rcx
        adcx    rbx, rbx
        adox    rbx, rdx
        mov     rdx, [rsi+8]
        mov     [rsp+8], rbx
        mulx    rdx, rax, rdx
        adcx    rbp, rbp
        adox    rbp, rax
        adcx    r14, r14
        adox    r14, rdx
        mov     rdx, [rsi+16]
        mov     [rsp+16], rbp
        mulx    rdx, rax, rdx
        adcx    r15, r15
        adox    r15, rax
        adcx    r13, r13
        adox    r13, rdx
        mov     rdx, [rsi+24]
        mov     [rsp+24], r14
        mulx    rdx, rax, rdx
        adcx    r8, r8
        adox    r8, rax
        adcx    r9, r9
        adox    r9, rdx
        mov     rdx, [rsi+32]
        mov     [rsp+32], r15
        mulx    rdx, rax, rdx
        adcx    r10, r10
        adox    r10, rax
        adcx    r11, r11
        adox    r11, rdx
        mov     rdx, [rsi+40]
        mov     [rsp+40], r13
        mulx    r13, rax, rdx
        adcx    r12, r12
        adox    r12, rax
        adcx    rdi, rdi
        adox    rdi, r13
        mov     r13, rdi
        mov     rax, [rsp+48]
        mov     ecx, 0
        adcx    rax, rax
        adox    rax, rcx
        mov     [rsp+48], rax
        mov     rdi, [rsp+56]
        mov     rbx, [rsp+24]
        mov     rcx, [rsp+32]
        mov     rdx, [rsp+40]
        mov     rbp, [rsp+48]
        lea     rsi, [rbp+1]
        mov     r14, rbp
        add     rbx, r11
        adc     rcx, r12
        adc     rdx, r13
        adc     r8, r12
        adc     r9, r13
        adc     r14, 0
        mov     rax, r11
        shld    rbp, r13, 32
        shld    r13, r12, 32
        shld    r12, r11, 32
        shl     rax, 32
        sub     rbx, rax
        sbb     rax, r12
        sbb     r12, r13
        sbb     r13, rbp
        sbb     rbp, 0
        add     r12, r11
        adc     r13, rsi
        adc     rbp, 0
        add     rcx, rax
        adc     rdx, r12
        adc     r8, r13
        adc     r9, rbp
        adc     r10, r14
        mov     ebp, 0
        adc     rbp, 0
        mov     rsi, rbp
        mov     r11, [rsp]
        mov     r12, [rsp+8]
        mov     r13, [rsp+16]
        mov     r14, rbp
        add     r11, r8
        adc     r12, r9
        adc     r13, r10
        adc     rbx, r9
        adc     rcx, r10
        adc     r14, 0
        mov     rax, r8
        shld    rbp, r10, 32
        shld    r10, r9, 32
        shld    r9, r8, 32
        shl     rax, 32
        sub     r11, rax
        sbb     rax, r9
        sbb     r9, r10
        sbb     r10, rbp
        sbb     rbp, 0
        add     r9, r8
        adc     r10, rsi
        adc     rbp, 0
        add     r12, rax
        adc     r13, r9
        adc     rbx, r10
        adc     rcx, rbp
        adc     rdx, r14
        mov     rax, -1
        adc     rax, 0
        mov     r8d, eax
        mov     r9, rax
        xor     r9, r8
        lea     r10, [rax+rax]
        add     r11, r8
        adc     r12, r9
        adc     r13, r10
        adc     rbx, rax
        adc     rcx, rax
        adc     rdx, rax
        mov     [rdi], r11
        mov     [rdi+8], r12
        mov     [rdi+16], r13
        mov     [rdi+24], rbx
        mov     [rdi+32], rcx
        mov     [rdi+40], rdx
        CFI_INC_RSP(176)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_sqrplus)

// ****************************************************************************
// Local routine negsqr:
// z = p_384 - (a^2 mod p_384), in (0, p_384] (rdi = z, rsi = a; a < 2^384):
// the square of bignum_sqr_p384 and the reduction with a negated end.
// The reduction: two 3-word folds of the words above 2^384 (2^384 ==
// 2^128 + 2^96 - 2^32 + 1 mod p_384), the first with a bias of 2^384,
// then p_384 added unless the second carries out (removing the bias).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_negsqr)

Lp384_jscalarmul_negsqr:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(56)
        mov     rdx, [rsi]
        mulx    rbp, rbx, [rsi+8]
        mulx    r15, r14, [rsi+24]
        mulx    r8, r13, [rsi+40]
        mov     rdx, [rsi+24]
        mulx    r10, r9, [rsi+32]
        xor     r12d, r12d
        mov     rdx, [rsi+16]
        mulx    rcx, rax, [rsi]
        adcx    rbp, rax
        adox    r14, rcx
        mulx    rcx, rax, [rsi+8]
        adcx    r14, rax
        adox    r15, rcx
        mov     rdx, [rsi+8]
        mulx    rcx, rax, [rsi+24]
        adcx    r15, rax
        adox    r13, rcx
        mulx    rcx, rax, [rsi+32]
        adcx    r13, rax
        adox    r8, rcx
        mulx    rcx, rax, [rsi+40]
        adcx    r8, rax
        adox    r9, rcx
        adcx    r9, r12
        adox    r10, r12
        adcx    r10, r12
        xor     r12d, r12d
        mov     rdx, [rsi+32]
        mulx    rcx, rax, [rsi]
        adcx    r15, rax
        adox    r13, rcx
        mov     rdx, [rsi+16]
        mulx    rcx, rax, [rsi+24]
        adcx    r13, rax
        adox    r8, rcx
        mulx    rcx, rax, [rsi+32]
        adcx    r8, rax
        adox    r9, rcx
        mulx    rcx, rax, [rsi+40]
        adcx    r9, rax
        adox    r10, rcx
        mov     rdx, [rsi+24]
        mulx    r11, rax, [rsi+40]
        adcx    r10, rax
        adox    r11, r12
        mov     rdx, [rsi+32]
        mulx    r12, rax, [rsi+40]
        adcx    r11, rax
        mov     eax, 0
        adox    r12, rax
        adcx    r12, rax
        xor     eax, eax
        mov     rdx, [rsi]
        mulx    rdx, rax, rdx
        mov     [rsp], rax
        adcx    rbx, rbx
        adox    rbx, rdx
        mov     rdx, [rsi+8]
        mov     [rsp+8], rbx
        mulx    rdx, rax, rdx
        adcx    rbp, rbp
        adox    rbp, rax
        adcx    r14, r14
        adox    r14, rdx
        mov     rdx, [rsi+16]
        mov     [rsp+16], rbp
        mulx    rdx, rax, rdx
        adcx    r15, r15
        adox    r15, rax
        adcx    r13, r13
        adox    r13, rdx
        mov     rdx, [rsi+24]
        mov     [rsp+24], r14
        mulx    rdx, rax, rdx
        adcx    r8, r8
        adox    r8, rax
        adcx    r9, r9
        adox    r9, rdx
        mov     rdx, [rsi+32]
        mov     [rsp+32], r15
        mulx    rdx, rax, rdx
        adcx    r10, r10
        adox    r10, rax
        adcx    r11, r11
        adox    r11, rdx
        mov     rdx, [rsi+40]
        mov     [rsp+40], r13
        mulx    r13, rax, rdx
        adcx    r12, r12
        adox    r12, rax
        mov     eax, 0
        adcx    r13, rax
        adox    r13, rax
        mov     qword ptr [rsp+48], 0
        mov     rbx, [rsp+24]
        mov     rcx, [rsp+32]
        mov     rdx, [rsp+40]
        mov     rbp, [rsp+48]
        lea     rsi, [rbp+1]
        mov     r14, rbp
        add     rbx, r11
        adc     rcx, r12
        adc     rdx, r13
        adc     r8, r12
        adc     r9, r13
        adc     r14, 0
        mov     rax, r11
        shld    rbp, r13, 32
        shld    r13, r12, 32
        shld    r12, r11, 32
        shl     rax, 32
        sub     rbx, rax
        sbb     rax, r12
        sbb     r12, r13
        sbb     r13, rbp
        sbb     rbp, 0
        add     r12, r11
        adc     r13, rsi
        adc     rbp, 0
        add     rcx, rax
        adc     rdx, r12
        adc     r8, r13
        adc     r9, rbp
        adc     r10, r14
        mov     ebp, 0
        adc     rbp, 0
        mov     rsi, rbp
        mov     r11, [rsp]
        mov     r12, [rsp+8]
        mov     r13, [rsp+16]
        mov     r14, rbp
        add     r11, r8
        adc     r12, r9
        adc     r13, r10
        adc     rbx, r9
        adc     rcx, r10
        adc     r14, 0
        mov     rax, r8
        shld    rbp, r10, 32
        shld    r10, r9, 32
        shld    r9, r8, 32
        shl     rax, 32
        sub     r11, rax
        sbb     rax, r9
        sbb     r9, r10
        sbb     r10, rbp
        sbb     rbp, 0
        add     r9, r8
        adc     r10, rsi
        adc     rbp, 0
        add     r12, rax
        adc     r13, r9
        adc     rbx, r10
        adc     rcx, rbp
        adc     rdx, r14
        mov     rax, -1
        adc     rax, 0
        not     rax
        mov     r8d, eax
        mov     r9, rax
        xor     r9, r8
        lea     r10, [rax+rax]
        sub     r8, r11
        sbb     r9, r12
        sbb     r10, r13
        mov     r11, rax
        sbb     r11, rbx
        mov     rbx, rax
        sbb     rbx, rcx
        sbb     rax, rdx
        mov     [rdi], r8
        mov     [rdi+8], r9
        mov     [rdi+16], r10
        mov     [rdi+24], r11
        mov     [rdi+32], rbx
        mov     [rdi+40], rax
        CFI_INC_RSP(56)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_negsqr)

// ****************************************************************************
// Local routine lazyadd:
// z = a + b if that is below 2^384, else a + b - p_384 (rdi = z, rsi = a,
// rdx = b; a <= p_384, b < 2^384), so z < 2^384 and z == a + b.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_lazyadd)

Lp384_jscalarmul_lazyadd:
        CFI_START
        CFI_PUSH(rbx)
        mov     rax, [rsi]
        mov     rcx, [rsi+8]
        mov     r8, [rsi+16]
        mov     r9, [rsi+24]
        mov     r10, [rsi+32]
        mov     r11, [rsi+40]
        add     rax, [rdx]
        adc     rcx, [rdx+8]
        adc     r8, [rdx+16]
        adc     r9, [rdx+24]
        adc     r10, [rdx+32]
        adc     r11, [rdx+40]
        sbb     rdx, rdx
        mov     esi, edx
        mov     rbx, rsi
        neg     rbx
        neg     rdx
        add     rax, rbx
        adc     rcx, rsi
        adc     r8, rdx
        adc     r9, 0
        adc     r10, 0
        adc     r11, 0
        mov     [rdi], rax
        mov     [rdi+8], rcx
        mov     [rdi+16], r8
        mov     [rdi+24], r9
        mov     [rdi+32], r10
        mov     [rdi+40], r11
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_lazyadd)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
