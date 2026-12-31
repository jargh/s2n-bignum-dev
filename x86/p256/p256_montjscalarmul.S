// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Montgomery-Jacobian form scalar multiplication for P-256
// Input scalar[4], point[12]; output res[12]
//
// extern void p256_montjscalarmul
//   (uint64_t res[static 12],
//    const uint64_t scalar[static 4],
//    const uint64_t point[static 12]);
//
// This function is a variant of its affine point version p256_scalarmul.
// Here, input and output points are assumed to be in Jacobian form with
// their coordinates in the Montgomery domain. Thus, if priming indicates
// Montgomery form, x' = (2^256 * x) mod p_256 etc., each point argument
// is a triple (x',y',z') representing the affine point (x/z^2,y/z^3) when
// z' is nonzero or the point at infinity (group identity) if z' = 0.
//
// Given scalar = n and point = P, assumed to be on the NIST elliptic
// curve P-256, returns a representation of n * P. If the result is the
// point at infinity (either because the input point was or because the
// scalar was a multiple of n_256) then the output is guaranteed to
// represent the point at infinity, i.e. to have its z coordinate zero.
//
// The method uses signed odd 6-bit windows and tangent coordinates. All
// field values below are in the Montgomery domain, and a "product" is a
// Montgomery multiplication (a * b / 2^256 mod p_256).
//
//  - The scalar is reduced to k = n MOD n_256. K is the odd one of k and
//    n_256 - k, except that K = n_256 + z when the other one is an even
//    z < 256 (this avoids the one scalar for which the last addition
//    would add two equal points). The result is negated at the end when
//    [k]P = -[K]P. Then K = sum_i d_i * 64^i (i = 0..42) with odd digits
//    d_i = 2 * h_i - 63 in [-63,63], h_i the 6-bit digits of
//    u = (K - 1) / 2 + 2^257; the top digit d_42 is positive.
//
//  - The table holds the 32 points P, 3P, ..., 63P as (X,2Y) at one
//    common scale F: X = x * F^2 and 2Y = 2 * y * F^3 for the affine
//    (x,y) of the point, so they are affine points of a curve isomorphic
//    to P-256. It is computed by doublings and additions over common
//    denominators (217 multiplications and squarings), with F the product
//    of the denominators and z, so no field inversion is needed. The
//    program of the table is read-only data: a loop reads each operation
//    and its operand offsets in the stack frame and calls the routine of
//    the operation (by compare-and-branch, with direct calls only), so
//    that little code runs only once.
//
//  - The accumulator is in tangent coordinates (X,N,Z,L,G): the Jacobian
//    point (X/(F*Z)^2, N/(2*(F*Z)^3)), L = 3 * X^2 - 3 * (F*Z)^4 (the
//    numerator of the tangent slope) and G = -N^2. A doubling costs
//    4M + 4S (3M + 3S before an addition, whose L is not needed) and the
//    mixed addition of a table point, which updates L by the tangent
//    identity, 10M + 3S. Each doubling and each addition negates the
//    point, which the signs of the table entries absorb: after window i
//    the accumulator holds (-1)^(42-i) * sum_{j>=i} d_j * 64^(j-i) * P.
//
//  - Every field operation is a call of a local routine: byte-identical
//    copies of bignum_montmul_p256, bignum_montsqr_p256, bignum_add_p256,
//    bignum_sub_p256, bignum_neg_p256, bignum_half_p256,
//    bignum_triple_p256 and bignum_optneg_p256, and fused routines that
//    compute a*b + c*d, a*b + c^2, a^2 + 2*b*c, a^2 + 2*s*2^256 and -a^2
//    with a single Montgomery reduction, and a + b without the final
//    reduction.
//
//  - The 43 table lookups are done in two batches (digits 11..42 before
//    the main loop, digits 0..31 after window 11, of which 0..10 are
//    used): the table is stored as byte planes (byte b of the 32 entries
//    in 32 consecutive bytes), so one AVX2 pass of shuffles (vpshufb)
//    selects, for each of the 64 byte positions, the bytes of the 32
//    entries needed, and byte transpositions give the entries. All
//    lookups read the whole table, and the code has no data-dependent
//    branches or memory addresses.
//
// No addition is exceptional: before the last one the two multiples of P
// added are an even multiple and an odd digit, too small to be congruent
// mod n_256, and the last one adds equal points only for K = n_256 - 34,
// which the choice of K excludes; it adds opposite points exactly when
// K = n_256 (k = 0), giving z = 0 as it should.
//
// This version uses the BMI2 and ADX instruction set extensions (MULX,
// ADCX and ADOX), like bignum_montmul_p256, and AVX2 for the table
// lookups.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar, RDX = point
// Microsoft x64 ABI:   RCX = res, RDX = scalar, R8 = point
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p256_montjscalarmul)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p256_montjscalarmul)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p256_montjscalarmul)
        .text
        .balign 64

// The stack frame of the main code: the result and point pointers, the
// sign mask, u, the 43 digit bytes, the scale F, the accumulator state
// (X, N, Z, L, G), the table (later the 32 entries looked up for a batch,
// entry i at A + 64 * i, X then 2Y at + 32) and the table temporaries
// (later the byte planes, plane b at B + 32 * b). The offsets are written
// as numerals since the AWS-LC FIPS delocator rejects nested expressions.
#define RES 0
#define PTR 8
#define NEGM 16
#define U 24
#define DIG 64
#define FSCALE 128
#define STATE 160
#define TABA 320
#define TABB 2368

#define NSPACE 4424

S2N_BN_SYMBOL(p256_montjscalarmul):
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
        CFI_CALL(Lp256_montjscalarmul_standard)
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

S2N_BN_SIZE_DIRECTIVE(p256_montjscalarmul)

// The standard ABI code at the same offset mod 64 as in the standard
// object (after its 4-byte ENDBR64), so that the code and the local
// routines have the same layout in both objects.

        .balign 64
        nop
        nop
        nop
        nop

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_standard)

Lp256_montjscalarmul_standard:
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

// Load the scalar and reduce it mod n_256 by one conditional subtraction
// (any 256-bit number is below 2 * n_256): k = n - n_256 unless that
// borrows

        mov     r8, [rsi]
        mov     r9, [rsi+8]
        mov     r10, [rsi+16]
        mov     r11, [rsi+24]
        mov     rbx, r8
        mov     rcx, r9
        mov     rdx, r10
        mov     rbp, r11
        mov     r14, 0xf3b9cac2fc632551
        sub     rbx, r14
        mov     r14, 0xbce6faada7179e84
        sbb     rcx, r14
        sbb     rdx, -1
        mov     r14, 0xffffffff00000000
        sbb     rbp, r14
        cmovnc  r8, rbx
        cmovnc  r9, rcx
        cmovnc  r10, rdx
        cmovnc  r11, rbp

// The other candidate n_256 - k; if k is even, swap: then K = k or
// n_256 - k is odd, the other one is even, and NEGM = -1 iff k was even

        mov     rbx, 0xf3b9cac2fc632551
        mov     rcx, 0xbce6faada7179e84
        mov     rdx, -1
        mov     rbp, 0xffffffff00000000
        sub     rbx, r8
        sbb     rcx, r9
        sbb     rdx, r10
        sbb     rbp, r11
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

// If the other one is below 256, K = n_256 + other instead (K is then
// above n_256 and [K]P = -[k]P or [k]P as before, so NEGM is flipped)

        mov     r14, rbx
        shr     r14, 8
        or      r14, rcx
        or      r14, rdx
        or      r14, rbp
        mov     r15, 0xf3b9cac2fc632551
        add     r15, rbx
        cmp     r14, 1
        cmovc   r8, r15
        mov     r15, 0xbce6faada7179e84
        cmovc   r9, r15
        mov     r15, -1
        cmovc   r10, r15
        mov     r15, 0xffffffff00000000
        cmovc   r11, r15
        sbb     r15, r15
        xor     [rsp+NEGM], r15

// u = K DIV 2 + 2^257 (K is odd)

        shrd    r8, r9, 1
        shrd    r9, r10, 1
        shrd    r10, r11, 1
        shr     r11, 1
        mov     [rsp+24], r8
        mov     [rsp+32], r9
        mov     [rsp+40], r10
        mov     [rsp+48], r11
        mov     qword ptr [rsp+56], 2

// The 43 digit bytes

        lea     rdi, [rsp+DIG]
        lea     rsi, [rsp+U]
        CFI_CALL(Lp256_montjscalarmul_digits)

// The table, at the scale F, from the input point, by the table program

        mov     rdi, rsp
        mov     rsi, [rsp+PTR]
        lea     rdx, [rip+S2N_BN_SYMBOL(p256_montjscalarmul_tabprog)]
        CFI_CALL(Lp256_montjscalarmul_table)

// The byte planes of the table, then the lookups of digits 11..42

        lea     rdi, [rsp+TABB]
        lea     rsi, [rsp+TABA]
        CFI_CALL(Lp256_montjscalarmul_planes)
        lea     rdi, [rsp+TABA]
        lea     rsi, [rsp+TABB]
        lea     rdx, [rsp+75]
        CFI_CALL(Lp256_montjscalarmul_select)

// The start: the entry of digit 42 (positive) with Z = 1

        lea     rdi, [rsp+STATE]
        lea     rsi, [rsp+2304]
        lea     rdx, [rsp+FSCALE]
        CFI_CALL(Lp256_montjscalarmul_start)

// Windows 41..11

        lea     rdi, [rsp+STATE]
        lea     rsi, [rsp+TABA]
        lea     rdx, [rsp+75]
        mov     ecx, 31
        CFI_CALL(Lp256_montjscalarmul_windows)

// The lookups of digits 0..31, then windows 10..0

        lea     rdi, [rsp+TABA]
        lea     rsi, [rsp+TABB]
        lea     rdx, [rsp+DIG]
        CFI_CALL(Lp256_montjscalarmul_select)
        lea     rdi, [rsp+STATE]
        lea     rsi, [rsp+TABA]
        lea     rdx, [rsp+DIG]
        mov     ecx, 11
        CFI_CALL(Lp256_montjscalarmul_windows)

// The end: the output (X, Y, Z * F) with Y = N / 2, negated if NEGM

        mov     rdi, [rsp+RES]
        lea     rsi, [rsp+STATE]
        lea     rdx, [rsp+FSCALE]
        mov     rcx, [rsp+NEGM]
        CFI_CALL(Lp256_montjscalarmul_end)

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
S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p256_montjscalarmul)
#endif

// ****************************************************************************
// Local routine: the 43 digit bytes. Arguments: rdi = output (43 bytes),
// rsi = u (5 words). Byte i, for h = (u >> 6 i) AND 63, is the table index
// (h AND 31) XOR (h < 32 ? 31 : 0) plus 128 if (h < 32) XOR (i even): the
// digit 2 h - 63 is negative iff h < 32, and the accumulator before window
// i is negated iff i is even, so the entry of window i is negated iff bit
// 7 of its byte is set. The loop keeps u >> 6 i in r8, r9, r10, r11, rbx
// and 128 * (i even) in r12.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_digits)

Lp256_montjscalarmul_digits:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(r12)
        mov     r8, [rsi]
        mov     r9, [rsi+8]
        mov     r10, [rsi+16]
        mov     r11, [rsi+24]
        mov     rbx, [rsi+32]
        mov     r12d, 128
        xor     esi, esi
Lp256_montjscalarmul_digits_loop:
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
        xor     ecx, r12d
        or      eax, ecx
        mov     [rdi+rsi], al
        shrd    r8, r9, 6
        shrd    r9, r10, 6
        shrd    r10, r11, 6
        shrd    r11, rbx, 6
        shr     rbx, 6
        xor     r12d, 128
        add     rsi, 1
        cmp     rsi, 43
        jne     Lp256_montjscalarmul_digits_loop
        CFI_POP(r12)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_digits)

// ****************************************************************************
// Local routine: the table, by the table program. Arguments: rdi = the
// main frame base (the table at TABA, entry i = (2i+1)P at TABA + 64 i: X
// at + 0, 2Y at + 32; temporaries at TABB; the scale F at FSCALE), rsi =
// the input point (x, y, z), rdx = the table program: 188 records, each
// a 16-bit operation number and the 16-bit frame offsets of its operands
// (the output first). The point is copied to the temporaries 0, 1, 2. With
// the input read as the affine point (x, y) of the curve with a = -3 z^4,
// the entries are the odd multiples of P at one common scale F: the
// doubling chain P, 2P, 3P (co-Z), 6P, 12P, 24P, 48P, then 5P..15P from
// 6P, 12P +- P, 3P, and 17P..63P from 24P, 48P +- 1P..15P, each level over
// the common denominator of its additions (a product of the differences
// of x coordinates, by prefix and suffix products), F the product of all
// the denominators and z.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_table)

Lp256_montjscalarmul_table:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        mov     rbp, rdi
        mov     rbx, rdx
// Copy the input point to the temporaries 0, 1, 2
        mov     rax, [rsi]
        mov     [rbp+2368], rax
        mov     rax, [rsi+8]
        mov     [rbp+2376], rax
        mov     rax, [rsi+16]
        mov     [rbp+2384], rax
        mov     rax, [rsi+24]
        mov     [rbp+2392], rax
        mov     rax, [rsi+32]
        mov     [rbp+2400], rax
        mov     rax, [rsi+40]
        mov     [rbp+2408], rax
        mov     rax, [rsi+48]
        mov     [rbp+2416], rax
        mov     rax, [rsi+56]
        mov     [rbp+2424], rax
        mov     rax, [rsi+64]
        mov     [rbp+2432], rax
        mov     rax, [rsi+72]
        mov     [rbp+2440], rax
        mov     rax, [rsi+80]
        mov     [rbp+2448], rax
        mov     rax, [rsi+88]
        mov     [rbp+2456], rax
        mov     r12d, 188
Lp256_montjscalarmul_table_loop:
        movzx   eax, word ptr [rbx]
        test    eax, eax
        jz      Lp256_montjscalarmul_table_mul
        cmp     eax, 1
        je      Lp256_montjscalarmul_table_sub
        cmp     eax, 2
        je      Lp256_montjscalarmul_table_sqr
        cmp     eax, 3
        je      Lp256_montjscalarmul_table_conj
        cmp     eax, 4
        je      Lp256_montjscalarmul_table_add
        cmp     eax, 5
        je      Lp256_montjscalarmul_table_dotsq
        cmp     eax, 6
        je      Lp256_montjscalarmul_table_neg
        cmp     eax, 7
        je      Lp256_montjscalarmul_table_sqr2dot
        cmp     eax, 8
        je      Lp256_montjscalarmul_table_dot
Lp256_montjscalarmul_table_triple:
        movzx   edi, word ptr [rbx+2]
        add     rdi, rbp
        movzx   esi, word ptr [rbx+4]
        add     rsi, rbp
        add     rbx, 6
        CFI_CALL(Lp256_montjscalarmul_triple)
        sub     r12d, 1
        jnz     Lp256_montjscalarmul_table_loop
        jmp     Lp256_montjscalarmul_table_end
Lp256_montjscalarmul_table_mul:
        movzx   edi, word ptr [rbx+2]
        add     rdi, rbp
        movzx   esi, word ptr [rbx+4]
        add     rsi, rbp
        movzx   edx, word ptr [rbx+6]
        add     rdx, rbp
        add     rbx, 8
        CFI_CALL(Lp256_montjscalarmul_mul)
        sub     r12d, 1
        jnz     Lp256_montjscalarmul_table_loop
        jmp     Lp256_montjscalarmul_table_end
Lp256_montjscalarmul_table_sub:
        movzx   edi, word ptr [rbx+2]
        add     rdi, rbp
        movzx   esi, word ptr [rbx+4]
        add     rsi, rbp
        movzx   edx, word ptr [rbx+6]
        add     rdx, rbp
        add     rbx, 8
        CFI_CALL(Lp256_montjscalarmul_sub)
        sub     r12d, 1
        jnz     Lp256_montjscalarmul_table_loop
        jmp     Lp256_montjscalarmul_table_end
Lp256_montjscalarmul_table_sqr:
        movzx   edi, word ptr [rbx+2]
        add     rdi, rbp
        movzx   esi, word ptr [rbx+4]
        add     rsi, rbp
        add     rbx, 6
        CFI_CALL(Lp256_montjscalarmul_sqr)
        sub     r12d, 1
        jnz     Lp256_montjscalarmul_table_loop
        jmp     Lp256_montjscalarmul_table_end
Lp256_montjscalarmul_table_conj:
        movzx   edi, word ptr [rbx+2]
        add     rdi, rbp
        movzx   esi, word ptr [rbx+4]
        add     rsi, rbp
        movzx   edx, word ptr [rbx+6]
        add     rdx, rbp
        movzx   ecx, word ptr [rbx+8]
        add     rcx, rbp
        movzx   r8d, word ptr [rbx+10]
        add     r8, rbp
        movzx   r9d, word ptr [rbx+12]
        add     r9, rbp
        movzx   r10d, word ptr [rbx+14]
        add     r10, rbp
        movzx   r11d, word ptr [rbx+16]
        add     r11, rbp
        add     rbx, 18
        CFI_CALL(Lp256_montjscalarmul_conj)
        sub     r12d, 1
        jnz     Lp256_montjscalarmul_table_loop
        jmp     Lp256_montjscalarmul_table_end
Lp256_montjscalarmul_table_add:
        movzx   edi, word ptr [rbx+2]
        add     rdi, rbp
        movzx   esi, word ptr [rbx+4]
        add     rsi, rbp
        movzx   edx, word ptr [rbx+6]
        add     rdx, rbp
        add     rbx, 8
        CFI_CALL(Lp256_montjscalarmul_add)
        sub     r12d, 1
        jnz     Lp256_montjscalarmul_table_loop
        jmp     Lp256_montjscalarmul_table_end
Lp256_montjscalarmul_table_dotsq:
        movzx   edi, word ptr [rbx+2]
        add     rdi, rbp
        movzx   esi, word ptr [rbx+4]
        add     rsi, rbp
        movzx   edx, word ptr [rbx+6]
        add     rdx, rbp
        movzx   ecx, word ptr [rbx+8]
        add     rcx, rbp
        add     rbx, 10
        CFI_CALL(Lp256_montjscalarmul_dotsq)
        sub     r12d, 1
        jnz     Lp256_montjscalarmul_table_loop
        jmp     Lp256_montjscalarmul_table_end
Lp256_montjscalarmul_table_neg:
        movzx   edi, word ptr [rbx+2]
        add     rdi, rbp
        movzx   esi, word ptr [rbx+4]
        add     rsi, rbp
        add     rbx, 6
        CFI_CALL(Lp256_montjscalarmul_neg)
        sub     r12d, 1
        jnz     Lp256_montjscalarmul_table_loop
        jmp     Lp256_montjscalarmul_table_end
Lp256_montjscalarmul_table_sqr2dot:
        movzx   edi, word ptr [rbx+2]
        add     rdi, rbp
        movzx   esi, word ptr [rbx+4]
        add     rsi, rbp
        movzx   edx, word ptr [rbx+6]
        add     rdx, rbp
        movzx   ecx, word ptr [rbx+8]
        add     rcx, rbp
        add     rbx, 10
        CFI_CALL(Lp256_montjscalarmul_sqr2dot)
        sub     r12d, 1
        jnz     Lp256_montjscalarmul_table_loop
        jmp     Lp256_montjscalarmul_table_end
Lp256_montjscalarmul_table_dot:
        movzx   edi, word ptr [rbx+2]
        add     rdi, rbp
        movzx   esi, word ptr [rbx+4]
        add     rsi, rbp
        movzx   edx, word ptr [rbx+6]
        add     rdx, rbp
        movzx   ecx, word ptr [rbx+8]
        add     rcx, rbp
        movzx   r8d, word ptr [rbx+10]
        add     r8, rbp
        add     rbx, 12
        CFI_CALL(Lp256_montjscalarmul_dot)
        sub     r12d, 1
        jnz     Lp256_montjscalarmul_table_loop
Lp256_montjscalarmul_table_end:
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_table)

// ****************************************************************************
// Local routine: a conjugate pair C + Q, C - Q over one denominator.
// Arguments: rdi = output C + Q (x, then 2y at + 32), rsi = output C - Q,
// rdx = u, rcx = v (2y of C and of Q at the old scale), r8 = l (the factor
// of the new scale over the old one divided by twice the difference of the
// x coordinates at the old scale), r9 = xc, r10 = xq (x of C and of Q at
// the new scale), r11 = nq (2y of Q at the new scale). With t = xc + xq:
// s = (u -+ v) l, X = s^2 - t, N = 2 s (xq - X) -+ nq.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_conj)

Lp256_montjscalarmul_conj:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(152)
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
        CFI_CALL(Lp256_montjscalarmul_add)
// cs0 = sub(cu, cv)
        lea     rdi, [rsp+48]
        lea     rsi, [r12]
        lea     rdx, [r13]
        CFI_CALL(Lp256_montjscalarmul_sub)
// cs1 = mul(cs0, ck)
        lea     rdi, [rsp+80]
        lea     rsi, [rsp+48]
        lea     rdx, [r14]
        CFI_CALL(Lp256_montjscalarmul_mul)
// cq1 = sqr(cs1)
        lea     rdi, [rsp+48]
        lea     rsi, [rsp+80]
        CFI_CALL(Lp256_montjscalarmul_sqr)
// cx1 = sub(cq1, ct)
        lea     rdi, [rbx]
        lea     rsi, [rsp+48]
        lea     rdx, [rsp+16]
        CFI_CALL(Lp256_montjscalarmul_sub)
// cd1 = sub(cxq, cx1)
        lea     rdi, [rsp+48]
        mov     rsi, [rsp]
        lea     rdx, [rbx]
        CFI_CALL(Lp256_montjscalarmul_sub)
// ce1 = add(cs1, cs1)
        lea     rdi, [rsp+112]
        lea     rsi, [rsp+80]
        lea     rdx, [rsp+80]
        CFI_CALL(Lp256_montjscalarmul_add)
// cm1 = mul(ce1, cd1)
        lea     rdi, [rsp+80]
        lea     rsi, [rsp+112]
        lea     rdx, [rsp+48]
        CFI_CALL(Lp256_montjscalarmul_mul)
// cn1 = sub(cm1, cnq)
        lea     rdi, [rbx+32]
        lea     rsi, [rsp+80]
        mov     rdx, [rsp+8]
        CFI_CALL(Lp256_montjscalarmul_sub)
// cw0 = add(cu, cv)
        lea     rdi, [rsp+48]
        lea     rsi, [r12]
        lea     rdx, [r13]
        CFI_CALL(Lp256_montjscalarmul_add)
// cs2 = mul(cw0, ck)
        lea     rdi, [rsp+80]
        lea     rsi, [rsp+48]
        lea     rdx, [r14]
        CFI_CALL(Lp256_montjscalarmul_mul)
// cq2 = sqr(cs2)
        lea     rdi, [rsp+48]
        lea     rsi, [rsp+80]
        CFI_CALL(Lp256_montjscalarmul_sqr)
// cx2 = sub(cq2, ct)
        lea     rdi, [rbp]
        lea     rsi, [rsp+48]
        lea     rdx, [rsp+16]
        CFI_CALL(Lp256_montjscalarmul_sub)
// cd2 = sub(cxq, cx2)
        lea     rdi, [rsp+16]
        mov     rsi, [rsp]
        lea     rdx, [rbp]
        CFI_CALL(Lp256_montjscalarmul_sub)
// ce2 = add(cs2, cs2)
        lea     rdi, [rsp+48]
        lea     rsi, [rsp+80]
        lea     rdx, [rsp+80]
        CFI_CALL(Lp256_montjscalarmul_add)
// cm2 = mul(ce2, cd2)
        lea     rdi, [rsp+80]
        lea     rsi, [rsp+48]
        lea     rdx, [rsp+16]
        CFI_CALL(Lp256_montjscalarmul_mul)
// cn2 = add(cm2, cnq)
        lea     rdi, [rbp+32]
        lea     rsi, [rsp+80]
        mov     rdx, [rsp+8]
        CFI_CALL(Lp256_montjscalarmul_add)
        CFI_INC_RSP(152)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_conj)

// ****************************************************************************
// Local routine: the byte planes of the table. Arguments: rdi = output
// (plane b, byte b of the 32 entries, at rdi + 32 * b, b = 0..63), rsi =
// the table (32 entries of 64 bytes). Four transpositions of blocks of 16
// bytes of the 32 entries (entries 0..15 in the low halves, 16..31 in the
// high halves).
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_planes)

Lp256_montjscalarmul_planes:
        CFI_START
        CFI_DEC_RSP(8)
        CFI_CALL(Lp256_montjscalarmul_transposeP)
        add     rsi, 16
        add     rdi, 512
        CFI_CALL(Lp256_montjscalarmul_transposeP)
        add     rsi, 16
        add     rdi, 512
        CFI_CALL(Lp256_montjscalarmul_transposeP)
        add     rsi, 16
        add     rdi, 512
        CFI_CALL(Lp256_montjscalarmul_transposeP)
        vzeroupper
        CFI_INC_RSP(8)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_planes)

// ****************************************************************************
// Local routine: byte transposition for the planes. Arguments: rsi = 16
// rows of two 16-byte halves (row r at rsi + 64 * r and rsi + 64 * r +
// 1024), rdi = output (column w, 32 bytes, at rdi + 32 * w). In each
// half: 4 x 4 dword transposes of each group of four rows, a fixed byte
// shuffle within each dword quadruple, and 4 x 4 dword transposes again
// (C4A's transposition). Modifies rax, ymm0-ymm5, ymm15 and its frame.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_transposeP)

Lp256_montjscalarmul_transposeP:
        CFI_START
        CFI_DEC_RSP(520)
        mov     rax, 0x0d0905010c080400
        vmovq   xmm15, rax
        mov     rax, 0x0f0b07030e0a0602
        vpinsrq xmm15, xmm15, rax, 1
        vinserti128 ymm15, ymm15, xmm15, 1
        vmovdqu xmm0, [rsi]
        vinserti128 ymm0, ymm0, [rsi+1024], 1
        vmovdqu xmm1, [rsi+64]
        vinserti128 ymm1, ymm1, [rsi+1088], 1
        vmovdqu xmm2, [rsi+128]
        vinserti128 ymm2, ymm2, [rsi+1152], 1
        vmovdqu xmm3, [rsi+192]
        vinserti128 ymm3, ymm3, [rsi+1216], 1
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
        vmovdqu xmm0, [rsi+256]
        vinserti128 ymm0, ymm0, [rsi+1280], 1
        vmovdqu xmm1, [rsi+320]
        vinserti128 ymm1, ymm1, [rsi+1344], 1
        vmovdqu xmm2, [rsi+384]
        vinserti128 ymm2, ymm2, [rsi+1408], 1
        vmovdqu xmm3, [rsi+448]
        vinserti128 ymm3, ymm3, [rsi+1472], 1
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
        vmovdqu xmm0, [rsi+512]
        vinserti128 ymm0, ymm0, [rsi+1536], 1
        vmovdqu xmm1, [rsi+576]
        vinserti128 ymm1, ymm1, [rsi+1600], 1
        vmovdqu xmm2, [rsi+640]
        vinserti128 ymm2, ymm2, [rsi+1664], 1
        vmovdqu xmm3, [rsi+704]
        vinserti128 ymm3, ymm3, [rsi+1728], 1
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
        vmovdqu xmm0, [rsi+768]
        vinserti128 ymm0, ymm0, [rsi+1792], 1
        vmovdqu xmm1, [rsi+832]
        vinserti128 ymm1, ymm1, [rsi+1856], 1
        vmovdqu xmm2, [rsi+896]
        vinserti128 ymm2, ymm2, [rsi+1920], 1
        vmovdqu xmm3, [rsi+960]
        vinserti128 ymm3, ymm3, [rsi+1984], 1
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

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_transposeP)

// ****************************************************************************
// Local routine: 32 lookups. Arguments: rdi = output (the entry of digit j
// at rdi + 64 * j), rsi = the byte planes, rdx = the 32 digit bytes (index
// in bits 0..4). Four blocks of 16 planes (unrolled): the selected bytes
// (selrows), then a transposition (transposeS) to bytes 16 k .. 16 k + 15 of
// the entries.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_select)

Lp256_montjscalarmul_select:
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
        CFI_CALL(Lp256_montjscalarmul_selrows)
        mov     rsi, rsp
        lea     rdi, [rbx]
        CFI_CALL(Lp256_montjscalarmul_transposeS)
// Block 1: planes 16..31, bytes 16..31 of the entries
        mov     rdi, rsp
        lea     rsi, [rbp+512]
        CFI_CALL(Lp256_montjscalarmul_selrows)
        mov     rsi, rsp
        lea     rdi, [rbx+16]
        CFI_CALL(Lp256_montjscalarmul_transposeS)
// Block 2: planes 32..47, bytes 32..47 of the entries
        mov     rdi, rsp
        lea     rsi, [rbp+1024]
        CFI_CALL(Lp256_montjscalarmul_selrows)
        mov     rsi, rsp
        lea     rdi, [rbx+32]
        CFI_CALL(Lp256_montjscalarmul_transposeS)
// Block 3: planes 48..63, bytes 48..63 of the entries
        mov     rdi, rsp
        lea     rsi, [rbp+1536]
        CFI_CALL(Lp256_montjscalarmul_selrows)
        mov     rsi, rsp
        lea     rdi, [rbx+48]
        CFI_CALL(Lp256_montjscalarmul_transposeS)
        vzeroupper
        CFI_INC_RSP(520)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_select)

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

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_selrows)

Lp256_montjscalarmul_selrows:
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

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_selrows)

// ****************************************************************************
// Local routine: byte transposition for the lookups. Arguments: rsi = 16
// rows of 32 bytes (row r at rsi + 32 * r), rdi = output: the low half of
// column w at rdi + 64 * w and the high half at rdi + 64 * w + 1024. As
// for transposeP. Modifies rax, ymm0-ymm5, ymm15 and its frame.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_transposeS)

Lp256_montjscalarmul_transposeS:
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
        vextracti128 [rdi+1024], ymm0, 1
        vmovdqu [rdi+64], xmm1
        vextracti128 [rdi+1088], ymm1, 1
        vmovdqu [rdi+128], xmm2
        vextracti128 [rdi+1152], ymm2, 1
        vmovdqu [rdi+192], xmm3
        vextracti128 [rdi+1216], ymm3, 1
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
        vmovdqu [rdi+256], xmm0
        vextracti128 [rdi+1280], ymm0, 1
        vmovdqu [rdi+320], xmm1
        vextracti128 [rdi+1344], ymm1, 1
        vmovdqu [rdi+384], xmm2
        vextracti128 [rdi+1408], ymm2, 1
        vmovdqu [rdi+448], xmm3
        vextracti128 [rdi+1472], ymm3, 1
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
        vmovdqu [rdi+512], xmm0
        vextracti128 [rdi+1536], ymm0, 1
        vmovdqu [rdi+576], xmm1
        vextracti128 [rdi+1600], ymm1, 1
        vmovdqu [rdi+640], xmm2
        vextracti128 [rdi+1664], ymm2, 1
        vmovdqu [rdi+704], xmm3
        vextracti128 [rdi+1728], ymm3, 1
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
        vmovdqu [rdi+768], xmm0
        vextracti128 [rdi+1792], ymm0, 1
        vmovdqu [rdi+832], xmm1
        vextracti128 [rdi+1856], ymm1, 1
        vmovdqu [rdi+896], xmm2
        vextracti128 [rdi+1920], ymm2, 1
        vmovdqu [rdi+960], xmm3
        vextracti128 [rdi+1984], ymm3, 1
        CFI_INC_RSP(520)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_transposeS)

// ****************************************************************************
// Local routine: the start of the chain. Arguments: rdi = the state
// (X, N, Z, L, G), rsi = the entry (X, 2Y), rdx = the scale F. X, N := the
// entry, Z := 1 (2^256 mod p_256), L := 3 (X - F^2) (X + F^2), G := -N^2.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_start)

Lp256_montjscalarmul_start:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_DEC_RSP(128)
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
        mov     qword ptr [rbx+64], 1
        mov     rax, 0xffffffff00000000
        mov     [rbx+72], rax
        mov     qword ptr [rbx+80], -1
        mov     rax, 0x00000000fffffffe
        mov     [rbx+88], rax
// ssf = sqr(Fs)
        lea     rdi, [rsp]
        lea     rsi, [r12]
        CFI_CALL(Lp256_montjscalarmul_sqr)
// ssa = sub(xe, ssf)
        lea     rdi, [rsp+32]
        lea     rsi, [rbx]
        lea     rdx, [rsp]
        CFI_CALL(Lp256_montjscalarmul_sub)
// ssb = add(xe, ssf)
        lea     rdi, [rsp+64]
        lea     rsi, [rbx]
        lea     rdx, [rsp]
        CFI_CALL(Lp256_montjscalarmul_add)
// sst = mul(ssa, ssb)
        lea     rdi, [rsp]
        lea     rsi, [rsp+32]
        lea     rdx, [rsp+64]
        CFI_CALL(Lp256_montjscalarmul_mul)
// ssL = triple(sst)
        lea     rdi, [rbx+96]
        lea     rsi, [rsp]
        CFI_CALL(Lp256_montjscalarmul_triple)
// ssG = negsqr(ne)
        lea     rdi, [rbx+128]
        lea     rsi, [rbx+32]
        CFI_CALL(Lp256_montjscalarmul_negsqr)
        CFI_INC_RSP(128)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_start)

// ****************************************************************************
// Local routine: the windows of one batch. Arguments: rdi = the state, rsi =
// the 32 entries looked up (entry j at rsi + 64 * j), rdx = their 32 digit
// bytes, rcx = the number of windows c (31 or 11). For j = c - 1 down to 0:
// window j, with the entry negated iff its digit byte is >= 128.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_windows)

Lp256_montjscalarmul_windows:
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
Lp256_montjscalarmul_windows_loop:
        sub     r13, 1
        movzx   eax, byte ptr [r12+r13]
        shr     eax, 7
        mov     rdx, rax
        neg     rdx
        mov     rsi, r13
        shl     rsi, 6
        add     rsi, rbp
        mov     rdi, rbx
        CFI_CALL(Lp256_montjscalarmul_window)
        test    r13, r13
        jnz     Lp256_montjscalarmul_windows_loop
        CFI_INC_RSP(8)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_windows)

// ****************************************************************************
// Local routine: one window. Arguments: rdi = the state, rsi = the entry
// looked up (X, 2Y), rdx = 0 or -1 (negate the entry). Five doublings with
// the tangent, a doubling, the entry's 2Y negated mod p_256 (optneg) if
// rdx = -1, and the mixed addition.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_window)

Lp256_montjscalarmul_window:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_DEC_RSP(32)
        mov     rbx, rdi
        mov     rbp, rsi
        mov     r12, rdx
        mov     rdi, rbx
        CFI_CALL(Lp256_montjscalarmul_dbltan)
        mov     rdi, rbx
        CFI_CALL(Lp256_montjscalarmul_dbltan)
        mov     rdi, rbx
        CFI_CALL(Lp256_montjscalarmul_dbltan)
        mov     rdi, rbx
        CFI_CALL(Lp256_montjscalarmul_dbltan)
        mov     rdi, rbx
        CFI_CALL(Lp256_montjscalarmul_dbltan)
        mov     rdi, rbx
        CFI_CALL(Lp256_montjscalarmul_dbl)
// ne = optneg(rdx, 2Y): the entry's 2Y, negated if rdx is nonzero
        lea     rdi, [rsp]
        mov     rsi, r12
        lea     rdx, [rbp+32]
        CFI_CALL(Lp256_montjscalarmul_optneg)
        mov     rdi, rbx
        mov     rsi, rbp
        mov     rdx, rsp
        CFI_CALL(Lp256_montjscalarmul_madd)
        CFI_INC_RSP(32)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_window)

// ****************************************************************************
// Local routine: a doubling with the tangent. Argument: rdi = the state
// (X, N, Z, L, G), updated to the state of -2 times the point: v = X G,
// X := L^2 + 2 v, D = X + v (not reduced), Z := Z N, N := G^2 + 2 L D,
// L := L N + D^2, G := -N^2.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_dbltan)

Lp256_montjscalarmul_dbltan:
        CFI_START
        CFI_PUSH(rbx)
        CFI_DEC_RSP(64)
        mov     rbx, rdi
// dv = mul(X, G)
        lea     rdi, [rsp]
        lea     rsi, [rbx]
        lea     rdx, [rbx+128]
        CFI_CALL(Lp256_montjscalarmul_mul)
// dX = sqrplus(L, dv)
        lea     rdi, [rbx]
        lea     rsi, [rbx+96]
        lea     rdx, [rsp]
        CFI_CALL(Lp256_montjscalarmul_sqrplus)
// dD = lazyadd(dX, dv)
        lea     rdi, [rsp+32]
        lea     rsi, [rbx]
        lea     rdx, [rsp]
        CFI_CALL(Lp256_montjscalarmul_lazyadd)
// dZ = mul(Z, N)
        lea     rdi, [rbx+64]
        lea     rsi, [rbx+64]
        lea     rdx, [rbx+32]
        CFI_CALL(Lp256_montjscalarmul_mul)
// dN = sqr2dot(G, L, dD)
        lea     rdi, [rbx+32]
        lea     rsi, [rbx+128]
        lea     rdx, [rbx+96]
        lea     rcx, [rsp+32]
        CFI_CALL(Lp256_montjscalarmul_sqr2dot)
// dG = negsqr(dN)
        lea     rdi, [rbx+128]
        lea     rsi, [rbx+32]
        CFI_CALL(Lp256_montjscalarmul_negsqr)
// dL = dotsq(L, dN, dD)
        lea     rdi, [rbx+96]
        lea     rsi, [rbx+96]
        lea     rdx, [rbx+32]
        lea     rcx, [rsp+32]
        CFI_CALL(Lp256_montjscalarmul_dotsq)
        CFI_INC_RSP(64)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_dbltan)

// ****************************************************************************
// Local routine: a doubling without the tangent (before an addition).
// Argument: rdi = the state; X, N, Z updated as in dbltan, L and G not.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_dbl)

Lp256_montjscalarmul_dbl:
        CFI_START
        CFI_PUSH(rbx)
        CFI_DEC_RSP(64)
        mov     rbx, rdi
// dv = mul(X, G)
        lea     rdi, [rsp]
        lea     rsi, [rbx]
        lea     rdx, [rbx+128]
        CFI_CALL(Lp256_montjscalarmul_mul)
// dX = sqrplus(L, dv)
        lea     rdi, [rbx]
        lea     rsi, [rbx+96]
        lea     rdx, [rsp]
        CFI_CALL(Lp256_montjscalarmul_sqrplus)
// dD = lazyadd(dX, dv)
        lea     rdi, [rsp+32]
        lea     rsi, [rbx]
        lea     rdx, [rsp]
        CFI_CALL(Lp256_montjscalarmul_lazyadd)
// dZ = mul(Z, N)
        lea     rdi, [rbx+64]
        lea     rsi, [rbx+64]
        lea     rdx, [rbx+32]
        CFI_CALL(Lp256_montjscalarmul_mul)
// dN = sqr2dot(G, L, dD)
        lea     rdi, [rbx+32]
        lea     rsi, [rbx+128]
        lea     rdx, [rbx+96]
        lea     rcx, [rsp+32]
        CFI_CALL(Lp256_montjscalarmul_sqr2dot)
        CFI_INC_RSP(64)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_dbl)

// ****************************************************************************
// Local routine: the mixed addition with the tangent. Arguments: rdi = the
// state (X, N, Z) (L, G are outputs only), rsi = the X of the entry, rdx =
// its 2Y. The state becomes that of -(R + T) for R the state point and T
// the entry point, with L and G: zz = Z^2, h = x zz - X, zzz = Z zz, r =
// n zzz - N, R = r / 2, hh = h^2, V = X hh, J = h hh, X := R^2 - 2 V - J,
// w = X - V, vv = w - J, Z := Z h, N := r w + N J, L := w vv + R N,
// G := -N^2.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_madd)

Lp256_montjscalarmul_madd:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_DEC_RSP(224)
        mov     rbx, rdi
        mov     rbp, rsi
        mov     r12, rdx
// mzz = sqr(Z)
        lea     rdi, [rsp]
        lea     rsi, [rbx+64]
        CFI_CALL(Lp256_montjscalarmul_sqr)
// mt1 = mul(xe, mzz)
        lea     rdi, [rsp+32]
        lea     rsi, [rbp]
        lea     rdx, [rsp]
        CFI_CALL(Lp256_montjscalarmul_mul)
// mh = sub(mt1, X)
        lea     rdi, [rsp+64]
        lea     rsi, [rsp+32]
        lea     rdx, [rbx]
        CFI_CALL(Lp256_montjscalarmul_sub)
// mzzz = mul(Z, mzz)
        lea     rdi, [rsp+32]
        lea     rsi, [rbx+64]
        lea     rdx, [rsp]
        CFI_CALL(Lp256_montjscalarmul_mul)
// mhh = sqr(mh)
        lea     rdi, [rsp]
        lea     rsi, [rsp+64]
        CFI_CALL(Lp256_montjscalarmul_sqr)
// mt2 = mul(ne, mzzz)
        lea     rdi, [rsp+96]
        lea     rsi, [r12]
        lea     rdx, [rsp+32]
        CFI_CALL(Lp256_montjscalarmul_mul)
// mr = sub(mt2, N)
        lea     rdi, [rsp+32]
        lea     rsi, [rsp+96]
        lea     rdx, [rbx+32]
        CFI_CALL(Lp256_montjscalarmul_sub)
// mR = half(mr)
        lea     rdi, [rsp+96]
        lea     rsi, [rsp+32]
        CFI_CALL(Lp256_montjscalarmul_half)
// mV = mul(X, mhh)
        lea     rdi, [rsp+128]
        lea     rsi, [rbx]
        lea     rdx, [rsp]
        CFI_CALL(Lp256_montjscalarmul_mul)
// mJ = mul(mh, mhh)
        lea     rdi, [rsp+160]
        lea     rsi, [rsp+64]
        lea     rdx, [rsp]
        CFI_CALL(Lp256_montjscalarmul_mul)
// mt3 = sqr(mR)
        lea     rdi, [rsp]
        lea     rsi, [rsp+96]
        CFI_CALL(Lp256_montjscalarmul_sqr)
// mX1 = sub(mt3, mV)
        lea     rdi, [rsp+192]
        lea     rsi, [rsp]
        lea     rdx, [rsp+128]
        CFI_CALL(Lp256_montjscalarmul_sub)
// mX2 = sub(mX1, mV)
        lea     rdi, [rsp]
        lea     rsi, [rsp+192]
        lea     rdx, [rsp+128]
        CFI_CALL(Lp256_montjscalarmul_sub)
// mX = sub(mX2, mJ)
        lea     rdi, [rbx]
        lea     rsi, [rsp]
        lea     rdx, [rsp+160]
        CFI_CALL(Lp256_montjscalarmul_sub)
// mw = sub(mX, mV)
        lea     rdi, [rsp]
        lea     rsi, [rbx]
        lea     rdx, [rsp+128]
        CFI_CALL(Lp256_montjscalarmul_sub)
// mvv = sub(mw, mJ)
        lea     rdi, [rsp+128]
        lea     rsi, [rsp]
        lea     rdx, [rsp+160]
        CFI_CALL(Lp256_montjscalarmul_sub)
// mZ = mul(Z, mh)
        lea     rdi, [rbx+64]
        lea     rsi, [rbx+64]
        lea     rdx, [rsp+64]
        CFI_CALL(Lp256_montjscalarmul_mul)
// mN = dot(mr, mw, N, mJ)
        lea     rdi, [rbx+32]
        lea     rsi, [rsp+32]
        lea     rdx, [rsp]
        lea     rcx, [rbx+32]
        lea     r8, [rsp+160]
        CFI_CALL(Lp256_montjscalarmul_dot)
// mL = dot(mw, mvv, mR, mN)
        lea     rdi, [rbx+96]
        lea     rsi, [rsp]
        lea     rdx, [rsp+128]
        lea     rcx, [rsp+96]
        lea     r8, [rbx+32]
        CFI_CALL(Lp256_montjscalarmul_dot)
// mG = negsqr(mN)
        lea     rdi, [rbx+128]
        lea     rsi, [rbx+32]
        CFI_CALL(Lp256_montjscalarmul_negsqr)
        CFI_INC_RSP(224)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_madd)

// ****************************************************************************
// Local routine: the end. Arguments: rdi = res, rsi = the state, rdx = F,
// rcx = NEGM. res := (X, Y, Z F) with Y = N / 2, negated if NEGM = -1.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_end)

Lp256_montjscalarmul_end:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_DEC_RSP(40)
        mov     rbx, rdi
        mov     rbp, rsi
        mov     r12, rdx
        mov     r13, rcx
// zo = mul(Z, F): res.z
        lea     rdi, [rbx+64]
        lea     rsi, [rbp+64]
        lea     rdx, [r12]
        CFI_CALL(Lp256_montjscalarmul_mul)
// t = half(N)
        lea     rdi, [rsp]
        lea     rsi, [rbp+32]
        CFI_CALL(Lp256_montjscalarmul_half)
// yo = optneg(t): res.y = -t if NEGM = -1, else t
        lea     rdi, [rbx+32]
        mov     rsi, r13
        mov     rdx, rsp
        CFI_CALL(Lp256_montjscalarmul_optneg)
// res.x = X
        mov     rax, [rbp]
        mov     [rbx], rax
        mov     rax, [rbp+8]
        mov     [rbx+8], rax
        mov     rax, [rbp+16]
        mov     [rbx+16], rax
        mov     rax, [rbp+24]
        mov     [rbx+24], rax
        CFI_INC_RSP(40)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_end)

// ****************************************************************************
// Local copy of bignum_montmul_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_mul)

Lp256_montjscalarmul_mul:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        mov     rcx, rdx
        xor     r13d, r13d
        mov     rdx, [rcx]
        mulx    r9, r8, [rsi]
        mulx    r10, rbx, [rsi+8]
        adc     r9, rbx
        mulx    r11, rbx, [rsi+16]
        adc     r10, rbx
        mulx    r12, rbx, [rsi+24]
        adc     r11, rbx
        adc     r12, r13
        mov     rdx, [rcx+8]
        xor     r14d, r14d
        mulx    rbx, rax, [rsi]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r12, rax
        adox    r13, rbx
        adc     r13, r14
        xor     r15d, r15d
        mov     rdx, 0x0000000100000000
        mulx    rbx, rax, r8
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, r9
        adcx    r10, rax
        adox    r11, rbx
        not     rdx
        lea     rdx, [rdx+2]
        mulx    rbx, rax, r8
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, r9
        adcx    r12, rax
        adox    r13, rbx
        adcx    r13, r15
        adox    r14, r15
        adc     r14, r15
        mov     rdx, [rcx+16]
        xor     r8d, r8d
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r12, rax
        adox    r13, rbx
        adox    r14, r8
        mulx    rbx, rax, [rsi+24]
        adc     r13, rax
        adc     r14, rbx
        adc     r15, r8
        mov     rdx, [rcx+24]
        xor     r9d, r9d
        mulx    rbx, rax, [rsi]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r13, rax
        adox    r14, rbx
        adox    r15, r9
        mulx    rbx, rax, [rsi+24]
        adc     r14, rax
        adc     r15, rbx
        adc     r8, r9
        xor     r9d, r9d
        mov     rdx, 0x0000000100000000
        mulx    rbx, rax, r10
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, r11
        adcx    r12, rax
        adox    r13, rbx
        not     rdx
        lea     rdx, [rdx+2]
        mulx    rbx, rax, r10
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, r11
        adcx    r14, rax
        adox    r15, rbx
        adcx    r15, r9
        adox    r8, r9
        adc     r8, r9
        mov     ecx, 1
        add     rcx, r12
        dec     rdx
        adc     rdx, r13
        dec     r9
        mov     rax, r9
        adc     r9, r14
        mov     r11d, 0x00000000fffffffe
        adc     r11, r15
        adc     rax, r8
        cmovc   r12, rcx
        cmovc   r13, rdx
        cmovc   r14, r9
        cmovc   r15, r11
        mov     [rdi], r12
        mov     [rdi+8], r13
        mov     [rdi+16], r14
        mov     [rdi+24], r15
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_mul)

// ****************************************************************************
// Local copy of bignum_montsqr_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_sqr)

Lp256_montjscalarmul_sqr:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        mov     rdx, [rsi]
        mulx    r15, r8, rdx
        mulx    r10, r9, [rsi+8]
        mulx    r12, r11, [rsi+24]
        mov     rdx, [rsi+16]
        mulx    r14, r13, [rsi+24]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r11, rax
        adox    r12, rbx
        mov     rdx, [rsi+24]
        mulx    rbx, rax, [rsi+8]
        adcx    r12, rax
        adox    r13, rbx
        adcx    r13, rbp
        adox    r14, rbp
        adc     r14, rbp
        xor     ebp, ebp
        adcx    r9, r9
        adox    r9, r15
        mov     rdx, [rsi+8]
        mulx    rdx, rax, rdx
        adcx    r10, r10
        adox    r10, rax
        adcx    r11, r11
        adox    r11, rdx
        mov     rdx, [rsi+16]
        mulx    rdx, rax, rdx
        adcx    r12, r12
        adox    r12, rax
        adcx    r13, r13
        adox    r13, rdx
        mov     rdx, [rsi+24]
        mulx    r15, rax, rdx
        adcx    r14, r14
        adox    r14, rax
        adcx    r15, rbp
        adox    r15, rbp
        xor     ebp, ebp
        mov     rdx, 0x0000000100000000
        mulx    rbx, rax, r8
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, r9
        adcx    r10, rax
        adox    r11, rbx
        mov     rdx, 0xffffffff00000001
        mulx    rbx, rax, r8
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, r9
        adcx    r12, rax
        adox    r13, rbx
        adcx    r13, rbp
        mov     r9d, ebp
        adox    r9, rbp
        adcx    r9, rbp
        add     r14, r9
        adc     r15, rbp
        mov     r8d, ebp
        adc     r8, rbp
        xor     ebp, ebp
        mov     rdx, 0x0000000100000000
        mulx    rbx, rax, r10
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, r11
        adcx    r12, rax
        adox    r13, rbx
        mov     rdx, 0xffffffff00000001
        mulx    rbx, rax, r10
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, r11
        adcx    r14, rax
        adox    r15, rbx
        adcx    r15, rbp
        adox    r8, rbp
        adc     r8, rbp
        mov     ecx, 1
        add     rcx, r12
        lea     rdx, [rdx-1]
        adc     rdx, r13
        lea     rbp, [rbp-1]
        mov     rax, rbp
        adc     rbp, r14
        mov     r11d, 0x00000000fffffffe
        adc     r11, r15
        adc     rax, r8
        cmovc   r12, rcx
        cmovc   r13, rdx
        cmovc   r14, rbp
        cmovc   r15, r11
        mov     [rdi], r12
        mov     [rdi+8], r13
        mov     [rdi+16], r14
        mov     [rdi+24], r15
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_sqr)

// ****************************************************************************
// Local copy of bignum_add_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_add)

Lp256_montjscalarmul_add:
        CFI_START
        xor     r11, r11
        mov     rax, [rsi]
        add     rax, [rdx]
        mov     rcx, [rsi+8]
        adc     rcx, [rdx+8]
        mov     r8, [rsi+16]
        adc     r8, [rdx+16]
        mov     r9, [rsi+24]
        adc     r9, [rdx+24]
        adc     r11, r11
        sub     rax, -1
        mov     r10d, 0x00000000ffffffff
        sbb     rcx, r10
        sbb     r8, 0
        mov     rdx, 0xffffffff00000001
        sbb     r9, rdx
        sbb     r11, 0
        and     r10, r11
        and     rdx, r11
        add     rax, r11
        mov     [rdi], rax
        adc     rcx, r10
        mov     [rdi+8], rcx
        adc     r8, 0
        mov     [rdi+16], r8
        adc     r9, rdx
        mov     [rdi+24], r9
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_add)

// ****************************************************************************
// Local copy of bignum_sub_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_sub)

Lp256_montjscalarmul_sub:
        CFI_START
        mov     rax, [rsi]
        sub     rax, [rdx]
        mov     rcx, [rsi+8]
        sbb     rcx, [rdx+8]
        mov     r8, [rsi+16]
        sbb     r8, [rdx+16]
        mov     r9, [rsi+24]
        sbb     r9, [rdx+24]
        mov     r10d, 0x00000000ffffffff
        sbb     r11, r11
        xor     rdx, rdx
        and     r10, r11
        sub     rdx, r10
        add     rax, r11
        mov     [rdi], rax
        adc     rcx, r10
        mov     [rdi+8], rcx
        adc     r8, 0
        mov     [rdi+16], r8
        adc     r9, rdx
        mov     [rdi+24], r9
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_sub)

// ****************************************************************************
// Local copy of bignum_neg_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_neg)

Lp256_montjscalarmul_neg:
        CFI_START
        mov     rax, [rsi]
        mov     rcx, [rsi+8]
        mov     r10, rax
        or      r10, rcx
        mov     r8, [rsi+16]
        mov     r9, [rsi+24]
        mov     r11, r8
        or      r11, r9
        or      r11, r10
        neg     r11
        sbb     rdx, rdx
        mov     r10d, 0x00000000ffffffff
        mov     r11, 0xffffffff00000001
        and     r10, rdx
        and     r11, rdx
        sub     rdx, rax
        mov     eax, 0
        sbb     r10, rcx
        sbb     rax, r8
        sbb     r11, r9
        mov     [rdi], rdx
        mov     [rdi+8], r10
        mov     [rdi+16], rax
        mov     [rdi+24], r11
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_neg)

// ****************************************************************************
// Local copy of bignum_half_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_half)

Lp256_montjscalarmul_half:
        CFI_START
        mov     rax, [rsi]
        mov     ecx, 1
        and     rcx, rax
        neg     rcx
        mov     edx, 0x00000000ffffffff
        xor     r9, r9
        and     rdx, rcx
        sub     r9, rdx
        xor     r8, r8
        add     rcx, rax
        adc     rdx, [rsi+8]
        adc     r8, [rsi+16]
        adc     r9, [rsi+24]
        sbb     rax, rax
        shrd    rcx, rdx, 1
        mov     [rdi], rcx
        shrd    rdx, r8, 1
        mov     [rdi+8], rdx
        shrd    r8, r9, 1
        mov     [rdi+16], r8
        shrd    r9, rax, 1
        mov     [rdi+24], r9
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_half)

// ****************************************************************************
// Local copy of bignum_triple_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_triple)

Lp256_montjscalarmul_triple:
        CFI_START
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
        mov     edx, 1
        adcx    rdx, rax
        adox    rdx, rax
        add     r8, rdx
        mov     rax, 0x0000000100000000
        mulx    rcx, rax, rax
        sbb     rax, 0
        sbb     rcx, 0
        sub     r9, rax
        sbb     r10, rcx
        mov     rax, 0xffffffff00000001
        mulx    rcx, rax, rax
        sbb     r11, rax
        sbb     rdx, rcx
        dec     rdx
        mov     eax, 0x00000000ffffffff
        and     rax, rdx
        xor     ecx, ecx
        sub     rcx, rax
        add     r8, rdx
        mov     [rdi], r8
        adc     r9, rax
        mov     [rdi+8], r9
        adc     r10, 0
        mov     [rdi+16],r10
        adc     r11, rcx
        mov     [rdi+24],r11
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_triple)

// ****************************************************************************
// Local copy of bignum_optneg_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_optneg)

Lp256_montjscalarmul_optneg:
        CFI_START
        mov     rax, [rdx]
        or      rax, [rdx+8]
        mov     rcx, [rdx+16]
        or      rcx, [rdx+24]
        or      rax, rcx
        neg     rax
        sbb     rax, rax
        and     rsi, rax
        neg     rsi
        sbb     rsi, rsi
        not     rsi
        mov     rax, 0xffffffffffffffff
        mov     ecx, 0x00000000ffffffff
        or      rcx, rsi
        mov     r8, rsi
        mov     r9, 0xffffffff00000001
        or      r9, rsi
        sub     rax, [rdx]
        sbb     rcx, [rdx+8]
        sbb     r8, [rdx+16]
        sbb     r9, [rdx+24]
        xor     rax, rsi
        mov     [rdi], rax
        xor     rcx, rsi
        mov     [rdi+8], rcx
        xor     r8, rsi
        mov     [rdi+16], r8
        xor     r9, rsi
        mov     [rdi+24], r9
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_optneg)

// ****************************************************************************
// Local routine dot:
// z = (a * b + c * d) / 2^256 mod p_256 (rdi = z, rsi = a, rdx = b,
// rcx = c, r8 = d; inputs < 2^256): the rows of a * b, stored, the rows
// of c * d with it added (9 words), one Montgomery reduction.
// The reduction: two waves of two words (q * p_256 for the low
// words q, by multiplications by 2^32 and 0xffffffff00000001),
// then the top word t times 2^256 - p_256 added (not for negsqr)
// and p_256 subtracted if the result is not below it.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_dot)

Lp256_montjscalarmul_dot:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(88)
        mov     [rsp+64], rdi
        mov     [rsp+72], rcx
        mov     [rsp+80], r8
        mov     rcx, rdx
        mov     rdx, [rcx]
        xor     ebp, ebp
        mulx    r9, r8, [rsi]
        mulx    r10, rbx, [rsi+8]
        adc     r9, rbx
        mulx    r11, rbx, [rsi+16]
        adc     r10, rbx
        mulx    r12, rbx, [rsi+24]
        adc     r11, rbx
        adc     r12, rbp
        mov     rdx, [rcx+8]
        xor     r13d, r13d
        mulx    rbx, rax, [rsi]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r12, rax
        adox    r13, rbx
        adc     r13, rbp
        mov     rdx, [rcx+16]
        xor     r14d, r14d
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r13, rax
        adox    r14, rbx
        adc     r14, rbp
        mov     rdx, [rcx+24]
        xor     r15d, r15d
        mulx    rbx, rax, [rsi]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r14, rax
        adox    r15, rbx
        adc     r15, rbp
        mov     [rsp], r8
        mov     [rsp+8], r9
        mov     [rsp+16], r10
        mov     [rsp+24], r11
        mov     [rsp+32], r12
        mov     [rsp+40], r13
        mov     [rsp+48], r14
        mov     [rsp+56], r15
        mov     rsi, [rsp+72]
        mov     rcx, [rsp+80]
        mov     rdx, [rcx]
        xor     ebp, ebp
        mulx    r9, r8, [rsi]
        mulx    r10, rbx, [rsi+8]
        adc     r9, rbx
        mulx    r11, rbx, [rsi+16]
        adc     r10, rbx
        mulx    r12, rbx, [rsi+24]
        adc     r11, rbx
        adc     r12, rbp
        mov     rdx, [rcx+8]
        xor     r13d, r13d
        mulx    rbx, rax, [rsi]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r12, rax
        adox    r13, rbx
        adc     r13, rbp
        mov     rdx, [rcx+16]
        xor     r14d, r14d
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r13, rax
        adox    r14, rbx
        adc     r14, rbp
        mov     rdx, [rcx+24]
        xor     r15d, r15d
        mulx    rbx, rax, [rsi]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r14, rax
        adox    r15, rbx
        adc     r15, rbp
        mov     edi, 0
        add     r8, [rsp]
        adc     r9, [rsp+8]
        adc     r10, [rsp+16]
        adc     r11, [rsp+24]
        adc     r12, [rsp+32]
        adc     r13, [rsp+40]
        adc     r14, [rsp+48]
        adc     r15, [rsp+56]
        adc     rdi, 0
        xor     ebp, ebp
        mov     rdx, 0x0000000100000000
        mulx    rbx, rax, r8
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, r9
        adcx    r10, rax
        adox    r11, rbx
        mov     rdx, 0xffffffff00000001
        mulx    rbx, rax, r8
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, r9
        adcx    r12, rax
        adox    r13, rbx
        adcx    r13, rbp
        adox    r14, rbp
        adcx    r14, rbp
        adox    r15, rbp
        adcx    r15, rbp
        adox    rdi, rbp
        adcx    rdi, rbp
        xor     ebp, ebp
        mov     rdx, 0x0000000100000000
        mulx    rbx, rax, r10
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, r11
        adcx    r12, rax
        adox    r13, rbx
        mov     rdx, 0xffffffff00000001
        mulx    rbx, rax, r10
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, r11
        adcx    r14, rax
        adox    r15, rbx
        adcx    r15, rbp
        adox    rdi, rbp
        adcx    rdi, rbp
        mov     rax, rdi
        shl     rax, 32
        mov     rbx, rax
        neg     rbx
        mov     rcx, rdi
        neg     rcx
        sbb     rcx, rcx
        sub     rax, rdi
        add     rax, rcx
        add     r12, rdi
        adc     r13, rbx
        adc     r14, rcx
        adc     r15, rax
        mov     edi, 0
        adc     rdi, rdi
        mov     eax, 1
        add     rax, r12
        mov     rbx, 0xffffffff00000000
        adc     rbx, r13
        mov     rcx, -1
        adc     rcx, r14
        mov     edx, 0xfffffffe
        adc     rdx, r15
        adc     rdi, -1
        cmovc   r12, rax
        cmovc   r13, rbx
        cmovc   r14, rcx
        cmovc   r15, rdx
        mov     rsi, [rsp+64]
        mov     [rsi], r12
        mov     [rsi+8], r13
        mov     [rsi+16], r14
        mov     [rsi+24], r15
        CFI_INC_RSP(88)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_dot)

// ****************************************************************************
// Local routine dotsq:
// z = (a * b + c^2) / 2^256 mod p_256 (rdi = z, rsi = a, rdx = b,
// rcx = c; inputs < 2^256): the rows of a * b, stored, the square of c
// with it added (9 words), one Montgomery reduction.
// The reduction: two waves of two words (q * p_256 for the low
// words q, by multiplications by 2^32 and 0xffffffff00000001),
// then the top word t times 2^256 - p_256 added (not for negsqr)
// and p_256 subtracted if the result is not below it.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_dotsq)

Lp256_montjscalarmul_dotsq:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(88)
        mov     [rsp+64], rdi
        mov     [rsp+72], rcx
        mov     rcx, rdx
        mov     rdx, [rcx]
        xor     ebp, ebp
        mulx    r9, r8, [rsi]
        mulx    r10, rbx, [rsi+8]
        adc     r9, rbx
        mulx    r11, rbx, [rsi+16]
        adc     r10, rbx
        mulx    r12, rbx, [rsi+24]
        adc     r11, rbx
        adc     r12, rbp
        mov     rdx, [rcx+8]
        xor     r13d, r13d
        mulx    rbx, rax, [rsi]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r12, rax
        adox    r13, rbx
        adc     r13, rbp
        mov     rdx, [rcx+16]
        xor     r14d, r14d
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r13, rax
        adox    r14, rbx
        adc     r14, rbp
        mov     rdx, [rcx+24]
        xor     r15d, r15d
        mulx    rbx, rax, [rsi]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r14, rax
        adox    r15, rbx
        adc     r15, rbp
        mov     [rsp], r8
        mov     [rsp+8], r9
        mov     [rsp+16], r10
        mov     [rsp+24], r11
        mov     [rsp+32], r12
        mov     [rsp+40], r13
        mov     [rsp+48], r14
        mov     [rsp+56], r15
        mov     rsi, [rsp+72]
        mov     rdx, [rsi]
        mulx    r10, r9, [rsi+8]
        mulx    r12, r11, [rsi+24]
        mov     rdx, [rsi+16]
        mulx    r14, r13, [rsi+24]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r11, rax
        adox    r12, rbx
        mov     rdx, [rsi+24]
        mulx    rbx, rax, [rsi+8]
        adcx    r12, rax
        adox    r13, rbx
        adcx    r13, rbp
        adox    r14, rbp
        adcx    r14, rbp
        xor     r15d, r15d
        mov     rdx, [rsi]
        mulx    rbx, r8, rdx
        adcx    r9, r9
        adox    r9, rbx
        mov     rdx, [rsi+8]
        mulx    rbx, rax, rdx
        adcx    r10, r10
        adox    r10, rax
        adcx    r11, r11
        adox    r11, rbx
        mov     rdx, [rsi+16]
        mulx    rbx, rax, rdx
        adcx    r12, r12
        adox    r12, rax
        adcx    r13, r13
        adox    r13, rbx
        mov     rdx, [rsi+24]
        mulx    rbx, rax, rdx
        adcx    r14, r14
        adox    r14, rax
        adcx    r15, rbp
        adox    r15, rbx
        mov     edi, 0
        add     r8, [rsp]
        adc     r9, [rsp+8]
        adc     r10, [rsp+16]
        adc     r11, [rsp+24]
        adc     r12, [rsp+32]
        adc     r13, [rsp+40]
        adc     r14, [rsp+48]
        adc     r15, [rsp+56]
        adc     rdi, 0
        xor     ebp, ebp
        mov     rdx, 0x0000000100000000
        mulx    rbx, rax, r8
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, r9
        adcx    r10, rax
        adox    r11, rbx
        mov     rdx, 0xffffffff00000001
        mulx    rbx, rax, r8
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, r9
        adcx    r12, rax
        adox    r13, rbx
        adcx    r13, rbp
        adox    r14, rbp
        adcx    r14, rbp
        adox    r15, rbp
        adcx    r15, rbp
        adox    rdi, rbp
        adcx    rdi, rbp
        xor     ebp, ebp
        mov     rdx, 0x0000000100000000
        mulx    rbx, rax, r10
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, r11
        adcx    r12, rax
        adox    r13, rbx
        mov     rdx, 0xffffffff00000001
        mulx    rbx, rax, r10
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, r11
        adcx    r14, rax
        adox    r15, rbx
        adcx    r15, rbp
        adox    rdi, rbp
        adcx    rdi, rbp
        mov     rax, rdi
        shl     rax, 32
        mov     rbx, rax
        neg     rbx
        mov     rcx, rdi
        neg     rcx
        sbb     rcx, rcx
        sub     rax, rdi
        add     rax, rcx
        add     r12, rdi
        adc     r13, rbx
        adc     r14, rcx
        adc     r15, rax
        mov     edi, 0
        adc     rdi, rdi
        mov     eax, 1
        add     rax, r12
        mov     rbx, 0xffffffff00000000
        adc     rbx, r13
        mov     rcx, -1
        adc     rcx, r14
        mov     edx, 0xfffffffe
        adc     rdx, r15
        adc     rdi, -1
        cmovc   r12, rax
        cmovc   r13, rbx
        cmovc   r14, rcx
        cmovc   r15, rdx
        mov     rsi, [rsp+64]
        mov     [rsi], r12
        mov     [rsi+8], r13
        mov     [rsi+16], r14
        mov     [rsi+24], r15
        CFI_INC_RSP(88)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_dotsq)

// ****************************************************************************
// Local routine sqr2dot:
// z = (a^2 + 2 * b * c) / 2^256 mod p_256 (rdi = z, rsi = a, rdx = b,
// rcx = c; inputs < 2^256): the square of a, stored, twice the rows of
// b * c with it added (9 words), one Montgomery reduction.
// The reduction: two waves of two words (q * p_256 for the low
// words q, by multiplications by 2^32 and 0xffffffff00000001),
// then the top word t times 2^256 - p_256 added (not for negsqr)
// and p_256 subtracted if the result is not below it.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_sqr2dot)

Lp256_montjscalarmul_sqr2dot:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(72)
        mov     [rsp+64], rdi
        mov     rdi, rdx
        mov     rdx, [rsi]
        mulx    r10, r9, [rsi+8]
        mulx    r12, r11, [rsi+24]
        mov     rdx, [rsi+16]
        mulx    r14, r13, [rsi+24]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r11, rax
        adox    r12, rbx
        mov     rdx, [rsi+24]
        mulx    rbx, rax, [rsi+8]
        adcx    r12, rax
        adox    r13, rbx
        adcx    r13, rbp
        adox    r14, rbp
        adcx    r14, rbp
        xor     r15d, r15d
        mov     rdx, [rsi]
        mulx    rbx, r8, rdx
        adcx    r9, r9
        adox    r9, rbx
        mov     rdx, [rsi+8]
        mulx    rbx, rax, rdx
        adcx    r10, r10
        adox    r10, rax
        adcx    r11, r11
        adox    r11, rbx
        mov     rdx, [rsi+16]
        mulx    rbx, rax, rdx
        adcx    r12, r12
        adox    r12, rax
        adcx    r13, r13
        adox    r13, rbx
        mov     rdx, [rsi+24]
        mulx    rbx, rax, rdx
        adcx    r14, r14
        adox    r14, rax
        adcx    r15, rbp
        adox    r15, rbx
        mov     [rsp], r8
        mov     [rsp+8], r9
        mov     [rsp+16], r10
        mov     [rsp+24], r11
        mov     [rsp+32], r12
        mov     [rsp+40], r13
        mov     [rsp+48], r14
        mov     [rsp+56], r15
        mov     rsi, rdi
        mov     rdx, [rcx]
        xor     ebp, ebp
        mulx    r9, r8, [rsi]
        mulx    r10, rbx, [rsi+8]
        adc     r9, rbx
        mulx    r11, rbx, [rsi+16]
        adc     r10, rbx
        mulx    r12, rbx, [rsi+24]
        adc     r11, rbx
        adc     r12, rbp
        mov     rdx, [rcx+8]
        xor     r13d, r13d
        mulx    rbx, rax, [rsi]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r12, rax
        adox    r13, rbx
        adc     r13, rbp
        mov     rdx, [rcx+16]
        xor     r14d, r14d
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r13, rax
        adox    r14, rbx
        adc     r14, rbp
        mov     rdx, [rcx+24]
        xor     r15d, r15d
        mulx    rbx, rax, [rsi]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r14, rax
        adox    r15, rbx
        adc     r15, rbp
        xor     edi, edi
        add     r8, r8
        adc     r9, r9
        adc     r10, r10
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     r15, r15
        adc     rdi, rdi
        add     r8, [rsp]
        adc     r9, [rsp+8]
        adc     r10, [rsp+16]
        adc     r11, [rsp+24]
        adc     r12, [rsp+32]
        adc     r13, [rsp+40]
        adc     r14, [rsp+48]
        adc     r15, [rsp+56]
        adc     rdi, 0
        xor     ebp, ebp
        mov     rdx, 0x0000000100000000
        mulx    rbx, rax, r8
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, r9
        adcx    r10, rax
        adox    r11, rbx
        mov     rdx, 0xffffffff00000001
        mulx    rbx, rax, r8
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, r9
        adcx    r12, rax
        adox    r13, rbx
        adcx    r13, rbp
        adox    r14, rbp
        adcx    r14, rbp
        adox    r15, rbp
        adcx    r15, rbp
        adox    rdi, rbp
        adcx    rdi, rbp
        xor     ebp, ebp
        mov     rdx, 0x0000000100000000
        mulx    rbx, rax, r10
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, r11
        adcx    r12, rax
        adox    r13, rbx
        mov     rdx, 0xffffffff00000001
        mulx    rbx, rax, r10
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, r11
        adcx    r14, rax
        adox    r15, rbx
        adcx    r15, rbp
        adox    rdi, rbp
        adcx    rdi, rbp
        mov     rax, rdi
        shl     rax, 32
        mov     rbx, rax
        neg     rbx
        mov     rcx, rdi
        neg     rcx
        sbb     rcx, rcx
        sub     rax, rdi
        add     rax, rcx
        add     r12, rdi
        adc     r13, rbx
        adc     r14, rcx
        adc     r15, rax
        mov     edi, 0
        adc     rdi, rdi
        mov     eax, 1
        add     rax, r12
        mov     rbx, 0xffffffff00000000
        adc     rbx, r13
        mov     rcx, -1
        adc     rcx, r14
        mov     edx, 0xfffffffe
        adc     rdx, r15
        adc     rdi, -1
        cmovc   r12, rax
        cmovc   r13, rbx
        cmovc   r14, rcx
        cmovc   r15, rdx
        mov     rsi, [rsp+64]
        mov     [rsi], r12
        mov     [rsi+8], r13
        mov     [rsi+16], r14
        mov     [rsi+24], r15
        CFI_INC_RSP(72)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_sqr2dot)

// ****************************************************************************
// Local routine sqrplus:
// z = (a^2 / 2^256 + 2 * s) mod p_256 (rdi = z, rsi = a, rdx = s;
// inputs < 2^256): the square of a with 2 * s added to its upper four
// words (9 words), one Montgomery reduction.
// The reduction: two waves of two words (q * p_256 for the low
// words q, by multiplications by 2^32 and 0xffffffff00000001),
// then the top word t times 2^256 - p_256 added (not for negsqr)
// and p_256 subtracted if the result is not below it.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_sqrplus)

Lp256_montjscalarmul_sqrplus:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        mov     rcx, rdx
        mov     rdx, [rsi]
        mulx    r10, r9, [rsi+8]
        mulx    r12, r11, [rsi+24]
        mov     rdx, [rsi+16]
        mulx    r14, r13, [rsi+24]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r11, rax
        adox    r12, rbx
        mov     rdx, [rsi+24]
        mulx    rbx, rax, [rsi+8]
        adcx    r12, rax
        adox    r13, rbx
        adcx    r13, rbp
        adox    r14, rbp
        adcx    r14, rbp
        xor     r15d, r15d
        mov     rdx, [rsi]
        mulx    rbx, r8, rdx
        adcx    r9, r9
        adox    r9, rbx
        mov     rdx, [rsi+8]
        mulx    rbx, rax, rdx
        adcx    r10, r10
        adox    r10, rax
        adcx    r11, r11
        adox    r11, rbx
        mov     rdx, [rsi+16]
        mulx    rbx, rax, rdx
        adcx    r12, r12
        adox    r12, rax
        adcx    r13, r13
        adox    r13, rbx
        mov     rdx, [rsi+24]
        mulx    rbx, rax, rdx
        adcx    r14, r14
        adox    r14, rax
        adcx    r15, rbp
        adox    r15, rbx
        xor     esi, esi
        add     r12, [rcx]
        adc     r13, [rcx+8]
        adc     r14, [rcx+16]
        adc     r15, [rcx+24]
        adc     rsi, 0
        add     r12, [rcx]
        adc     r13, [rcx+8]
        adc     r14, [rcx+16]
        adc     r15, [rcx+24]
        adc     rsi, 0
        xor     ebp, ebp
        mov     rdx, 0x0000000100000000
        mulx    rbx, rax, r8
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, r9
        adcx    r10, rax
        adox    r11, rbx
        mov     rdx, 0xffffffff00000001
        mulx    rbx, rax, r8
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, r9
        adcx    r12, rax
        adox    r13, rbx
        adcx    r13, rbp
        adox    r14, rbp
        adcx    r14, rbp
        adox    r15, rbp
        adcx    r15, rbp
        adox    rsi, rbp
        adcx    rsi, rbp
        xor     ebp, ebp
        mov     rdx, 0x0000000100000000
        mulx    rbx, rax, r10
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, r11
        adcx    r12, rax
        adox    r13, rbx
        mov     rdx, 0xffffffff00000001
        mulx    rbx, rax, r10
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, r11
        adcx    r14, rax
        adox    r15, rbx
        adcx    r15, rbp
        adox    rsi, rbp
        adcx    rsi, rbp
        mov     rax, rsi
        shl     rax, 32
        mov     rbx, rax
        neg     rbx
        mov     rcx, rsi
        neg     rcx
        sbb     rcx, rcx
        sub     rax, rsi
        add     rax, rcx
        add     r12, rsi
        adc     r13, rbx
        adc     r14, rcx
        adc     r15, rax
        mov     esi, 0
        adc     rsi, rsi
        mov     eax, 1
        add     rax, r12
        mov     rbx, 0xffffffff00000000
        adc     rbx, r13
        mov     rcx, -1
        adc     rcx, r14
        mov     edx, 0xfffffffe
        adc     rdx, r15
        adc     rsi, -1
        cmovc   r12, rax
        cmovc   r13, rbx
        cmovc   r14, rcx
        cmovc   r15, rdx
        mov     [rdi], r12
        mov     [rdi+8], r13
        mov     [rdi+16], r14
        mov     [rdi+24], r15
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_sqrplus)

// ****************************************************************************
// Local routine negsqr:
// z = p_256 - (a^2 / 2^256 mod p_256), in (0, p_256] (rdi = z,
// rsi = a; a < p_256): the square of a and the Montgomery reduction,
// then the negation.
// The reduction: two waves of two words (q * p_256 for the low
// words q, by multiplications by 2^32 and 0xffffffff00000001),
// then the top word t times 2^256 - p_256 added (not for negsqr)
// and p_256 subtracted if the result is not below it.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_negsqr)

Lp256_montjscalarmul_negsqr:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        mov     rdx, [rsi]
        mulx    r10, r9, [rsi+8]
        mulx    r12, r11, [rsi+24]
        mov     rdx, [rsi+16]
        mulx    r14, r13, [rsi+24]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+8]
        adcx    r11, rax
        adox    r12, rbx
        mov     rdx, [rsi+24]
        mulx    rbx, rax, [rsi+8]
        adcx    r12, rax
        adox    r13, rbx
        adcx    r13, rbp
        adox    r14, rbp
        adcx    r14, rbp
        xor     r15d, r15d
        mov     rdx, [rsi]
        mulx    rbx, r8, rdx
        adcx    r9, r9
        adox    r9, rbx
        mov     rdx, [rsi+8]
        mulx    rbx, rax, rdx
        adcx    r10, r10
        adox    r10, rax
        adcx    r11, r11
        adox    r11, rbx
        mov     rdx, [rsi+16]
        mulx    rbx, rax, rdx
        adcx    r12, r12
        adox    r12, rax
        adcx    r13, r13
        adox    r13, rbx
        mov     rdx, [rsi+24]
        mulx    rbx, rax, rdx
        adcx    r14, r14
        adox    r14, rax
        adcx    r15, rbp
        adox    r15, rbx
        xor     esi, esi
        xor     ebp, ebp
        mov     rdx, 0x0000000100000000
        mulx    rbx, rax, r8
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, r9
        adcx    r10, rax
        adox    r11, rbx
        mov     rdx, 0xffffffff00000001
        mulx    rbx, rax, r8
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, r9
        adcx    r12, rax
        adox    r13, rbx
        adcx    r13, rbp
        adox    r14, rbp
        adcx    r14, rbp
        adox    r15, rbp
        adcx    r15, rbp
        adox    rsi, rbp
        adcx    rsi, rbp
        xor     ebp, ebp
        mov     rdx, 0x0000000100000000
        mulx    rbx, rax, r10
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, r11
        adcx    r12, rax
        adox    r13, rbx
        mov     rdx, 0xffffffff00000001
        mulx    rbx, rax, r10
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, r11
        adcx    r14, rax
        adox    r15, rbx
        adcx    r15, rbp
        adox    rsi, rbp
        adcx    rsi, rbp
        mov     eax, 1
        add     rax, r12
        mov     rbx, 0xffffffff00000000
        adc     rbx, r13
        mov     rcx, -1
        adc     rcx, r14
        mov     edx, 0xfffffffe
        adc     rdx, r15
        adc     rsi, -1
        cmovc   r12, rax
        cmovc   r13, rbx
        cmovc   r14, rcx
        cmovc   r15, rdx
        mov     rax, -1
        mov     ebx, 0xffffffff
        xor     ecx, ecx
        mov     rdx, 0xffffffff00000001
        sub     rax, r12
        sbb     rbx, r13
        sbb     rcx, r14
        sbb     rdx, r15
        mov     [rdi], rax
        mov     [rdi+8], rbx
        mov     [rdi+16], rcx
        mov     [rdi+24], rdx
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_negsqr)

// ****************************************************************************
// Local routine lazyadd:
// z = a + b if that is below 2^256, else a + b - p_256 (rdi = z,
// rsi = a, rdx = b; a <= p_256 and b < 2^256), so z < 2^256 and
// z == a + b.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_lazyadd)

Lp256_montjscalarmul_lazyadd:
        CFI_START
        mov     rax, [rsi]
        mov     rcx, [rsi+8]
        mov     r8, [rsi+16]
        mov     r9, [rsi+24]
        add     rax, [rdx]
        adc     rcx, [rdx+8]
        adc     r8, [rdx+16]
        adc     r9, [rdx+24]
        sbb     rdx, rdx
        mov     r10, rdx
        and     r10d, 1
        mov     r11, 0xffffffff00000000
        and     r11, rdx
        mov     esi, 0xfffffffe
        and     rsi, rdx
        add     rax, r10
        adc     rcx, r11
        adc     r8, rdx
        adc     r9, rsi
        mov     [rdi], rax
        mov     [rdi+8], rcx
        mov     [rdi+16], r8
        mov     [rdi+24], r9
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_lazyadd)

// The table program (read-only data): per operation its number (the
// order of the dispatch in the local routine table: mul sub sqr conj add dotsq neg sqr2dot dot triple)
// and the frame offsets of its operands, the output first (conj: the
// outputs C + Q and C - Q, then u, v, l, xc, xq, nq).

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p256_montjscalarmul_tabprog), %object
.size S2N_BN_SYMBOL(p256_montjscalarmul_tabprog), 1616
#elif defined(__APPLE__)
.const_data
#endif

        .balign 64
S2N_BN_SYMBOL(p256_montjscalarmul_tabprog):
        .short  2, 2464, 2432
        .short  2, 2496, 2464
        .short  2, 2464, 2368
        .short  4, 2528, 2400, 2400
        .short  2, 2400, 2528
        .short  1, 2560, 2464, 2496
        .short  9, 2464, 2560
        .short  0, 2496, 2400, 2368
        .short  2, 2368, 2464
        .short  1, 2560, 2368, 2496
        .short  1, 2368, 2560, 2496
        .short  1, 2560, 2496, 2368
        .short  1, 2592, 2368, 2496
        .short  0, 2368, 2464, 2560
        .short  2, 2464, 2592
        .short  2, 2560, 2400
        .short  0, 2400, 2496, 2464
        .short  1, 2496, 2368, 2560
        .short  2, 2368, 2496
        .short  0, 2624, 2592, 2464
        .short  1, 2464, 2368, 2400
        .short  1, 2368, 2464, 2400
        .short  1, 2464, 2368, 2624
        .short  4, 2368, 2496, 2496
        .short  1, 2656, 2464, 2400
        .short  0, 2688, 2560, 2624
        .short  0, 2560, 2368, 2656
        .short  4, 2368, 2560, 2688
        .short  1, 2560, 2656, 2624
        .short  8, 2624, 2656, 2560, 2496, 2368
        .short  2, 2496, 2368
        .short  0, 2560, 2464, 2496
        .short  2, 2656, 2624
        .short  1, 2720, 2656, 2560
        .short  1, 2656, 2720, 2560
        .short  1, 2720, 2656, 2560
        .short  7, 2560, 2496, 2624, 2720
        .short  5, 2496, 2624, 2560, 2720
        .short  2, 2624, 2560
        .short  0, 2720, 2656, 2624
        .short  2, 2656, 2496
        .short  1, 2752, 2656, 2720
        .short  1, 2656, 2752, 2720
        .short  4, 2752, 2496, 2496
        .short  1, 2784, 2656, 2720
        .short  0, 2816, 2752, 2784
        .short  2, 2752, 2624
        .short  4, 2624, 2816, 2752
        .short  5, 2816, 2496, 2624, 2784
        .short  2, 2496, 2624
        .short  0, 2784, 2656, 2496
        .short  2, 2848, 2816
        .short  0, 2880, 2368, 2560
        .short  1, 2560, 2848, 2784
        .short  1, 2848, 2560, 2784
        .short  1, 2560, 2848, 2784
        .short  7, 2784, 2496, 2816, 2560
        .short  2, 2496, 2880
        .short  0, 2912, 2400, 2496
        .short  0, 2400, 2464, 2496
        .short  0, 2464, 2624, 2784
        .short  1, 2944, 2720, 2912
        .short  1, 2976, 2656, 2912
        .short  1, 3008, 2656, 2400
        .short  0, 3040, 2944, 3008
        .short  0, 3072, 2976, 2464
        .short  0, 3104, 3040, 3072
        .short  4, 3136, 3104, 3104
        .short  0, 3104, 2880, 2496
        .short  2, 2496, 3136
        .short  0, 3168, 2688, 3104
        .short  0, 2688, 3136, 2496
        .short  0, 3200, 2912, 2496
        .short  0, 2912, 3168, 2688
        .short  0, 3232, 2720, 2496
        .short  0, 2720, 3008, 3072
        .short  3, 3264, 3328, 2752, 3168, 2720, 3232, 3200, 2912
        .short  0, 2720, 2368, 3104
        .short  6, 2368, 2720
        .short  0, 2720, 2400, 2496
        .short  0, 2400, 2368, 2688
        .short  0, 2688, 2656, 2496
        .short  0, 2496, 2464, 3040
        .short  0, 2464, 2944, 3072
        .short  6, 2656, 2624
        .short  3, 3072, 3392, 2656, 3168, 2496, 2688, 3200, 2912
        .short  3, 3456, 3520, 2656, 2368, 2464, 2688, 2720, 2400
        .short  0, 2368, 2976, 3040
        .short  2, 2464, 2784
        .short  4, 2496, 2368, 2368
        .short  0, 2368, 2848, 2464
        .short  2, 2624, 2496
        .short  0, 2656, 2368, 2624
        .short  5, 2688, 2816, 2784, 2560
        .short  1, 2560, 2656, 3200
        .short  1, 2752, 2656, 2720
        .short  0, 2784, 2560, 2752
        .short  2, 2816, 2688
        .short  1, 2848, 2656, 3328
        .short  0, 2944, 2784, 2848
        .short  1, 2976, 2816, 2368
        .short  1, 2816, 2976, 2368
        .short  0, 2976, 2816, 2624
        .short  1, 3008, 2656, 3264
        .short  0, 3040, 2944, 3008
        .short  1, 3168, 2976, 3200
        .short  0, 3232, 3040, 3168
        .short  1, 3584, 2976, 2720
        .short  1, 3616, 2976, 3072
        .short  1, 3648, 2976, 3456
        .short  0, 3680, 3232, 3584
        .short  0, 3712, 3648, 3616
        .short  1, 3744, 2976, 3328
        .short  1, 3776, 2976, 3392
        .short  0, 3808, 3680, 3744
        .short  0, 3840, 3712, 3776
        .short  1, 3872, 2976, 3264
        .short  1, 3904, 2976, 3520
        .short  0, 3936, 3808, 3872
        .short  0, 3968, 3840, 3904
        .short  0, 4000, 3936, 3904
        .short  0, 3904, 3968, 3872
        .short  0, 3872, 4000, 3776
        .short  0, 3776, 3904, 3744
        .short  0, 3744, 3872, 3616
        .short  0, 3616, 3776, 3584
        .short  0, 3584, 3744, 3648
        .short  0, 4032, 3616, 3168
        .short  4, 3168, 3584, 3584
        .short  0, 3584, 4032, 3008
        .short  2, 3008, 3168
        .short  4, 4064, 2688, 2688
        .short  1, 2688, 2816, 2368
        .short  0, 2368, 4064, 2688
        .short  2, 2688, 2464
        .short  0, 2464, 2496, 2624
        .short  0, 2496, 3168, 3008
        .short  0, 2624, 3584, 2848
        .short  4, 2816, 2368, 2688
        .short  0, 2368, 2816, 2464
        .short  0, 2816, 2688, 2464
        .short  0, 2464, 2656, 3008
        .short  0, 2656, 2976, 3008
        .short  0, 320, 3200, 3008
        .short  0, 352, 2912, 2496
        .short  0, 384, 2720, 3008
        .short  0, 416, 2400, 2496
        .short  0, 448, 3328, 3008
        .short  0, 480, 3360, 2496
        .short  0, 512, 3264, 3008
        .short  0, 544, 3296, 2496
        .short  0, 576, 3520, 3008
        .short  0, 608, 3552, 2496
        .short  0, 640, 3392, 3008
        .short  0, 672, 3424, 2496
        .short  0, 704, 3072, 3008
        .short  0, 736, 3104, 2496
        .short  0, 768, 3456, 3008
        .short  0, 800, 3488, 2496
        .short  0, 2496, 3872, 3648
        .short  0, 2688, 4000, 3712
        .short  0, 2720, 3936, 3840
        .short  0, 2848, 3808, 3968
        .short  0, 2976, 3680, 3904
        .short  0, 3008, 3232, 3776
        .short  0, 3072, 3040, 3616
        .short  0, 3040, 2944, 4032
        .short  0, 2944, 2784, 3584
        .short  0, 2784, 2560, 2624
        .short  0, 2560, 2624, 2752
        .short  6, 2624, 2368
        .short  3, 2304, 1344, 2624, 3488, 3744, 2656, 768, 800
        .short  3, 2240, 1408, 2624, 3104, 2496, 2656, 704, 736
        .short  3, 2176, 1472, 2624, 3424, 2688, 2656, 640, 672
        .short  3, 2112, 1536, 2624, 3552, 2720, 2656, 576, 608
        .short  3, 2048, 1600, 2624, 3296, 2848, 2656, 512, 544
        .short  3, 1984, 1664, 2624, 3360, 2976, 2656, 448, 480
        .short  3, 1920, 1728, 2624, 2400, 3008, 2656, 384, 416
        .short  3, 1856, 1792, 2624, 2912, 3072, 2656, 320, 352
        .short  3, 1280, 832, 2816, 3296, 3040, 2464, 512, 544
        .short  3, 1216, 896, 2816, 3360, 2944, 2464, 448, 480
        .short  3, 1152, 960, 2816, 2400, 2784, 2464, 384, 416
        .short  3, 1088, 1024, 2816, 2912, 2560, 2464, 320, 352
        .short  0, 2368, 2528, 2592
        .short  0, 2400, 2368, 2880
        .short  0, 2368, 2400, 3136
        .short  0, 2400, 2368, 3168
        .short  0, 128, 2400, 2432

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
