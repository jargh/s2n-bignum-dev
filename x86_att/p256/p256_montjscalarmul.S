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

#include "_internal_s2n_bignum_x86_att.h"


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
        CFI_CALL(Lp256_montjscalarmul_standard)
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

// Load the scalar and reduce it mod n_256 by one conditional subtraction
// (any 256-bit number is below 2 * n_256): k = n - n_256 unless that
// borrows

        movq    (%rsi), %r8
        movq    8(%rsi), %r9
        movq    16(%rsi), %r10
        movq    24(%rsi), %r11
        movq    %r8, %rbx
        movq    %r9, %rcx
        movq    %r10, %rdx
        movq    %r11, %rbp
        movq    $0xf3b9cac2fc632551, %r14
        subq    %r14, %rbx
        movq    $0xbce6faada7179e84, %r14
        sbbq    %r14, %rcx
        sbbq    $-1, %rdx
        movq    $0xffffffff00000000, %r14
        sbbq    %r14, %rbp
        cmovncq %rbx, %r8
        cmovncq %rcx, %r9
        cmovncq %rdx, %r10
        cmovncq %rbp, %r11

// The other candidate n_256 - k; if k is even, swap: then K = k or
// n_256 - k is odd, the other one is even, and NEGM = -1 iff k was even

        movq    $0xf3b9cac2fc632551, %rbx
        movq    $0xbce6faada7179e84, %rcx
        movq    $-1, %rdx
        movq    $0xffffffff00000000, %rbp
        subq    %r8, %rbx
        sbbq    %r9, %rcx
        sbbq    %r10, %rdx
        sbbq    %r11, %rbp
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

// If the other one is below 256, K = n_256 + other instead (K is then
// above n_256 and [K]P = -[k]P or [k]P as before, so NEGM is flipped)

        movq    %rbx, %r14
        shrq    $8, %r14
        orq     %rcx, %r14
        orq     %rdx, %r14
        orq     %rbp, %r14
        movq    $0xf3b9cac2fc632551, %r15
        addq    %rbx, %r15
        cmpq    $1, %r14
        cmovcq  %r15, %r8
        movq    $0xbce6faada7179e84, %r15
        cmovcq  %r15, %r9
        movq    $-1, %r15
        cmovcq  %r15, %r10
        movq    $0xffffffff00000000, %r15
        cmovcq  %r15, %r11
        sbbq    %r15, %r15
        xorq    %r15, NEGM(%rsp)

// u = K DIV 2 + 2^257 (K is odd)

        shrdq   $1, %r9, %r8
        shrdq   $1, %r10, %r9
        shrdq   $1, %r11, %r10
        shrq    $1, %r11
        movq    %r8, 24(%rsp)
        movq    %r9, 32(%rsp)
        movq    %r10, 40(%rsp)
        movq    %r11, 48(%rsp)
        movq    $2,  56(%rsp)

// The 43 digit bytes

        leaq    DIG(%rsp), %rdi
        leaq    U(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmul_digits)

// The table, at the scale F, from the input point, by the table program

        movq    %rsp, %rdi
        movq    PTR(%rsp), %rsi
        leaq    S2N_BN_SYMBOL(p256_montjscalarmul_tabprog)(%rip), %rdx
        CFI_CALL(Lp256_montjscalarmul_table)

// The byte planes of the table, then the lookups of digits 11..42

        leaq    TABB(%rsp), %rdi
        leaq    TABA(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmul_planes)
        leaq    TABA(%rsp), %rdi
        leaq    TABB(%rsp), %rsi
        leaq    75(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_select)

// The start: the entry of digit 42 (positive) with Z = 1

        leaq    STATE(%rsp), %rdi
        leaq    2304(%rsp), %rsi
        leaq    FSCALE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_start)

// Windows 41..11

        leaq    STATE(%rsp), %rdi
        leaq    TABA(%rsp), %rsi
        leaq    75(%rsp), %rdx
        movl    $31, %ecx
        CFI_CALL(Lp256_montjscalarmul_windows)

// The lookups of digits 0..31, then windows 10..0

        leaq    TABA(%rsp), %rdi
        leaq    TABB(%rsp), %rsi
        leaq    DIG(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_select)
        leaq    STATE(%rsp), %rdi
        leaq    TABA(%rsp), %rsi
        leaq    DIG(%rsp), %rdx
        movl    $11, %ecx
        CFI_CALL(Lp256_montjscalarmul_windows)

// The end: the output (X, Y, Z * F) with Y = N / 2, negated if NEGM

        movq    RES(%rsp), %rdi
        leaq    STATE(%rsp), %rsi
        leaq    FSCALE(%rsp), %rdx
        movq    NEGM(%rsp), %rcx
        CFI_CALL(Lp256_montjscalarmul_end)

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
S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p256_montjscalarmul)
#endif

// ****************************************************************************
// Local routine: the 43 digit bytes. Arguments: %rdi = output (43 bytes),
// %rsi = u (5 words). Byte i, for h = (u >> 6 i) AND 63, is the table index
// (h AND 31) XOR (h < 32 ? 31 : 0) plus 128 if (h < 32) XOR (i even): the
// digit 2 h - 63 is negative iff h < 32, and the accumulator before window
// i is negated iff i is even, so the entry of window i is negated iff bit
// 7 of its byte is set. The loop keeps u >> 6 i in %r8, %r9, %r10, %r11, %rbx
// and 128 * (i even) in %r12.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_digits)

Lp256_montjscalarmul_digits:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%r12)
        movq    (%rsi), %r8
        movq    8(%rsi), %r9
        movq    16(%rsi), %r10
        movq    24(%rsi), %r11
        movq    32(%rsi), %rbx
        movl    $128, %r12d
        xorl    %esi, %esi
Lp256_montjscalarmul_digits_loop:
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
        xorl    %r12d, %ecx
        orl     %ecx, %eax
        movb     %al, (%rdi,%rsi)
        shrdq   $6, %r9, %r8
        shrdq   $6, %r10, %r9
        shrdq   $6, %r11, %r10
        shrdq   $6, %rbx, %r11
        shrq    $6, %rbx
        xorl    $128, %r12d
        addq    $1, %rsi
        cmpq    $43, %rsi
        jne     Lp256_montjscalarmul_digits_loop
        CFI_POP(%r12)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_digits)

// ****************************************************************************
// Local routine: the table, by the table program. Arguments: %rdi = the
// main frame base (the table at TABA, entry i = (2i+1)P at TABA + 64 i: X
// at + 0, 2Y at + 32; temporaries at TABB; the scale F at FSCALE), %rsi =
// the input point (x, y, z), %rdx = the table program: 188 records, each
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
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        movq    %rdi, %rbp
        movq    %rdx, %rbx
// Copy the input point to the temporaries 0, 1, 2
        movq    (%rsi), %rax
        movq    %rax, 2368(%rbp)
        movq    8(%rsi), %rax
        movq    %rax, 2376(%rbp)
        movq    16(%rsi), %rax
        movq    %rax, 2384(%rbp)
        movq    24(%rsi), %rax
        movq    %rax, 2392(%rbp)
        movq    32(%rsi), %rax
        movq    %rax, 2400(%rbp)
        movq    40(%rsi), %rax
        movq    %rax, 2408(%rbp)
        movq    48(%rsi), %rax
        movq    %rax, 2416(%rbp)
        movq    56(%rsi), %rax
        movq    %rax, 2424(%rbp)
        movq    64(%rsi), %rax
        movq    %rax, 2432(%rbp)
        movq    72(%rsi), %rax
        movq    %rax, 2440(%rbp)
        movq    80(%rsi), %rax
        movq    %rax, 2448(%rbp)
        movq    88(%rsi), %rax
        movq    %rax, 2456(%rbp)
        movl    $188, %r12d
Lp256_montjscalarmul_table_loop:
        movzwl (%rbx), %eax
        testl   %eax, %eax
        jz      Lp256_montjscalarmul_table_mul
        cmpl    $1, %eax
        je      Lp256_montjscalarmul_table_sub
        cmpl    $2, %eax
        je      Lp256_montjscalarmul_table_sqr
        cmpl    $3, %eax
        je      Lp256_montjscalarmul_table_conj
        cmpl    $4, %eax
        je      Lp256_montjscalarmul_table_add
        cmpl    $5, %eax
        je      Lp256_montjscalarmul_table_dotsq
        cmpl    $6, %eax
        je      Lp256_montjscalarmul_table_neg
        cmpl    $7, %eax
        je      Lp256_montjscalarmul_table_sqr2dot
        cmpl    $8, %eax
        je      Lp256_montjscalarmul_table_dot
Lp256_montjscalarmul_table_triple:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        addq    $6, %rbx
        CFI_CALL(Lp256_montjscalarmul_triple)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmul_table_loop
        jmp     Lp256_montjscalarmul_table_end
Lp256_montjscalarmul_table_mul:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        movzwl 6(%rbx), %edx
        addq    %rbp, %rdx
        addq    $8, %rbx
        CFI_CALL(Lp256_montjscalarmul_mul)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmul_table_loop
        jmp     Lp256_montjscalarmul_table_end
Lp256_montjscalarmul_table_sub:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        movzwl 6(%rbx), %edx
        addq    %rbp, %rdx
        addq    $8, %rbx
        CFI_CALL(Lp256_montjscalarmul_sub)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmul_table_loop
        jmp     Lp256_montjscalarmul_table_end
Lp256_montjscalarmul_table_sqr:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        addq    $6, %rbx
        CFI_CALL(Lp256_montjscalarmul_sqr)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmul_table_loop
        jmp     Lp256_montjscalarmul_table_end
Lp256_montjscalarmul_table_conj:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        movzwl 6(%rbx), %edx
        addq    %rbp, %rdx
        movzwl 8(%rbx), %ecx
        addq    %rbp, %rcx
        movzwl 10(%rbx), %r8d
        addq    %rbp, %r8
        movzwl 12(%rbx), %r9d
        addq    %rbp, %r9
        movzwl 14(%rbx), %r10d
        addq    %rbp, %r10
        movzwl 16(%rbx), %r11d
        addq    %rbp, %r11
        addq    $18, %rbx
        CFI_CALL(Lp256_montjscalarmul_conj)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmul_table_loop
        jmp     Lp256_montjscalarmul_table_end
Lp256_montjscalarmul_table_add:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        movzwl 6(%rbx), %edx
        addq    %rbp, %rdx
        addq    $8, %rbx
        CFI_CALL(Lp256_montjscalarmul_add)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmul_table_loop
        jmp     Lp256_montjscalarmul_table_end
Lp256_montjscalarmul_table_dotsq:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        movzwl 6(%rbx), %edx
        addq    %rbp, %rdx
        movzwl 8(%rbx), %ecx
        addq    %rbp, %rcx
        addq    $10, %rbx
        CFI_CALL(Lp256_montjscalarmul_dotsq)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmul_table_loop
        jmp     Lp256_montjscalarmul_table_end
Lp256_montjscalarmul_table_neg:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        addq    $6, %rbx
        CFI_CALL(Lp256_montjscalarmul_neg)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmul_table_loop
        jmp     Lp256_montjscalarmul_table_end
Lp256_montjscalarmul_table_sqr2dot:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        movzwl 6(%rbx), %edx
        addq    %rbp, %rdx
        movzwl 8(%rbx), %ecx
        addq    %rbp, %rcx
        addq    $10, %rbx
        CFI_CALL(Lp256_montjscalarmul_sqr2dot)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmul_table_loop
        jmp     Lp256_montjscalarmul_table_end
Lp256_montjscalarmul_table_dot:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        movzwl 6(%rbx), %edx
        addq    %rbp, %rdx
        movzwl 8(%rbx), %ecx
        addq    %rbp, %rcx
        movzwl 10(%rbx), %r8d
        addq    %rbp, %r8
        addq    $12, %rbx
        CFI_CALL(Lp256_montjscalarmul_dot)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmul_table_loop
Lp256_montjscalarmul_table_end:
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_table)

// ****************************************************************************
// Local routine: a conjugate pair C + Q, C - Q over one denominator.
// Arguments: %rdi = output C + Q (x, then 2y at + 32), %rsi = output C - Q,
// %rdx = u, %rcx = v (2y of C and of Q at the old scale), %r8 = l (the factor
// of the new scale over the old one divided by twice the difference of the
// x coordinates at the old scale), %r9 = xc, %r10 = xq (x of C and of Q at
// the new scale), %r11 = nq (2y of Q at the new scale). With t = xc + xq:
// s = (u -+ v) l, X = s^2 - t, N = 2 s (xq - X) -+ nq.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_conj)

Lp256_montjscalarmul_conj:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(152)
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
        CFI_CALL(Lp256_montjscalarmul_add)
// cs0 = sub(cu, cv)
        leaq    48(%rsp), %rdi
        leaq    (%r12), %rsi
        leaq    (%r13), %rdx
        CFI_CALL(Lp256_montjscalarmul_sub)
// cs1 = mul(cs0, ck)
        leaq    80(%rsp), %rdi
        leaq    48(%rsp), %rsi
        leaq    (%r14), %rdx
        CFI_CALL(Lp256_montjscalarmul_mul)
// cq1 = sqr(cs1)
        leaq    48(%rsp), %rdi
        leaq    80(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmul_sqr)
// cx1 = sub(cq1, ct)
        leaq    (%rbx), %rdi
        leaq    48(%rsp), %rsi
        leaq    16(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_sub)
// cd1 = sub(cxq, cx1)
        leaq    48(%rsp), %rdi
        movq    (%rsp), %rsi
        leaq    (%rbx), %rdx
        CFI_CALL(Lp256_montjscalarmul_sub)
// ce1 = add(cs1, cs1)
        leaq    112(%rsp), %rdi
        leaq    80(%rsp), %rsi
        leaq    80(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_add)
// cm1 = mul(ce1, cd1)
        leaq    80(%rsp), %rdi
        leaq    112(%rsp), %rsi
        leaq    48(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_mul)
// cn1 = sub(cm1, cnq)
        leaq    32(%rbx), %rdi
        leaq    80(%rsp), %rsi
        movq    8(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_sub)
// cw0 = add(cu, cv)
        leaq    48(%rsp), %rdi
        leaq    (%r12), %rsi
        leaq    (%r13), %rdx
        CFI_CALL(Lp256_montjscalarmul_add)
// cs2 = mul(cw0, ck)
        leaq    80(%rsp), %rdi
        leaq    48(%rsp), %rsi
        leaq    (%r14), %rdx
        CFI_CALL(Lp256_montjscalarmul_mul)
// cq2 = sqr(cs2)
        leaq    48(%rsp), %rdi
        leaq    80(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmul_sqr)
// cx2 = sub(cq2, ct)
        leaq    (%rbp), %rdi
        leaq    48(%rsp), %rsi
        leaq    16(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_sub)
// cd2 = sub(cxq, cx2)
        leaq    16(%rsp), %rdi
        movq    (%rsp), %rsi
        leaq    (%rbp), %rdx
        CFI_CALL(Lp256_montjscalarmul_sub)
// ce2 = add(cs2, cs2)
        leaq    48(%rsp), %rdi
        leaq    80(%rsp), %rsi
        leaq    80(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_add)
// cm2 = mul(ce2, cd2)
        leaq    80(%rsp), %rdi
        leaq    48(%rsp), %rsi
        leaq    16(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_mul)
// cn2 = add(cm2, cnq)
        leaq    32(%rbp), %rdi
        leaq    80(%rsp), %rsi
        movq    8(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_add)
        CFI_INC_RSP(152)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_conj)

// ****************************************************************************
// Local routine: the byte planes of the table. Arguments: %rdi = output
// (plane b, byte b of the 32 entries, at %rdi + 32 * b, b = 0..63), %rsi =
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
        addq    $16, %rsi
        addq    $512, %rdi
        CFI_CALL(Lp256_montjscalarmul_transposeP)
        addq    $16, %rsi
        addq    $512, %rdi
        CFI_CALL(Lp256_montjscalarmul_transposeP)
        addq    $16, %rsi
        addq    $512, %rdi
        CFI_CALL(Lp256_montjscalarmul_transposeP)
        vzeroupper
        CFI_INC_RSP(8)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_planes)

// ****************************************************************************
// Local routine: byte transposition for the planes. Arguments: %rsi = 16
// rows of two 16-byte halves (row r at %rsi + 64 * r and %rsi + 64 * r +
// 1024), %rdi = output (column w, 32 bytes, at %rdi + 32 * w). In each
// half: 4 x 4 dword transposes of each group of four rows, a fixed byte
// shuffle within each dword quadruple, and 4 x 4 dword transposes again
// (C4A's transposition). Modifies %rax, %ymm0-ymm5, %ymm15 and its frame.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_transposeP)

Lp256_montjscalarmul_transposeP:
        CFI_START
        CFI_DEC_RSP(520)
        movq    $0x0d0905010c080400, %rax
        vmovq   %rax, %xmm15
        movq    $0x0f0b07030e0a0602, %rax
        vpinsrq $1, %rax, %xmm15, %xmm15
        vinserti128 $1, %xmm15, %ymm15, %ymm15
        vmovdqu (%rsi), %xmm0
        vinserti128 $1, 1024(%rsi), %ymm0, %ymm0
        vmovdqu 64(%rsi), %xmm1
        vinserti128 $1, 1088(%rsi), %ymm1, %ymm1
        vmovdqu 128(%rsi), %xmm2
        vinserti128 $1, 1152(%rsi), %ymm2, %ymm2
        vmovdqu 192(%rsi), %xmm3
        vinserti128 $1, 1216(%rsi), %ymm3, %ymm3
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
        vmovdqu 256(%rsi), %xmm0
        vinserti128 $1, 1280(%rsi), %ymm0, %ymm0
        vmovdqu 320(%rsi), %xmm1
        vinserti128 $1, 1344(%rsi), %ymm1, %ymm1
        vmovdqu 384(%rsi), %xmm2
        vinserti128 $1, 1408(%rsi), %ymm2, %ymm2
        vmovdqu 448(%rsi), %xmm3
        vinserti128 $1, 1472(%rsi), %ymm3, %ymm3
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
        vmovdqu 512(%rsi), %xmm0
        vinserti128 $1, 1536(%rsi), %ymm0, %ymm0
        vmovdqu 576(%rsi), %xmm1
        vinserti128 $1, 1600(%rsi), %ymm1, %ymm1
        vmovdqu 640(%rsi), %xmm2
        vinserti128 $1, 1664(%rsi), %ymm2, %ymm2
        vmovdqu 704(%rsi), %xmm3
        vinserti128 $1, 1728(%rsi), %ymm3, %ymm3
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
        vmovdqu 768(%rsi), %xmm0
        vinserti128 $1, 1792(%rsi), %ymm0, %ymm0
        vmovdqu 832(%rsi), %xmm1
        vinserti128 $1, 1856(%rsi), %ymm1, %ymm1
        vmovdqu 896(%rsi), %xmm2
        vinserti128 $1, 1920(%rsi), %ymm2, %ymm2
        vmovdqu 960(%rsi), %xmm3
        vinserti128 $1, 1984(%rsi), %ymm3, %ymm3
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

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_transposeP)

// ****************************************************************************
// Local routine: 32 lookups. Arguments: %rdi = output (the entry of digit j
// at %rdi + 64 * j), %rsi = the byte planes, %rdx = the 32 digit bytes (index
// in bits 0..4). Four blocks of 16 planes (unrolled): the selected bytes
// (selrows), then a transposition (transposeS) to bytes 16 k .. 16 k + 15 of
// the entries.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_select)

Lp256_montjscalarmul_select:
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
        CFI_CALL(Lp256_montjscalarmul_selrows)
        movq    %rsp, %rsi
        leaq    (%rbx), %rdi
        CFI_CALL(Lp256_montjscalarmul_transposeS)
// Block 1: planes 16..31, bytes 16..31 of the entries
        movq    %rsp, %rdi
        leaq    512(%rbp), %rsi
        CFI_CALL(Lp256_montjscalarmul_selrows)
        movq    %rsp, %rsi
        leaq    16(%rbx), %rdi
        CFI_CALL(Lp256_montjscalarmul_transposeS)
// Block 2: planes 32..47, bytes 32..47 of the entries
        movq    %rsp, %rdi
        leaq    1024(%rbp), %rsi
        CFI_CALL(Lp256_montjscalarmul_selrows)
        movq    %rsp, %rsi
        leaq    32(%rbx), %rdi
        CFI_CALL(Lp256_montjscalarmul_transposeS)
// Block 3: planes 48..63, bytes 48..63 of the entries
        movq    %rsp, %rdi
        leaq    1536(%rbp), %rsi
        CFI_CALL(Lp256_montjscalarmul_selrows)
        movq    %rsp, %rsi
        leaq    48(%rbx), %rdi
        CFI_CALL(Lp256_montjscalarmul_transposeS)
        vzeroupper
        CFI_INC_RSP(520)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_select)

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

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_selrows)

Lp256_montjscalarmul_selrows:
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

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_selrows)

// ****************************************************************************
// Local routine: byte transposition for the lookups. Arguments: %rsi = 16
// rows of 32 bytes (row r at %rsi + 32 * r), %rdi = output: the low half of
// column w at %rdi + 64 * w and the high half at %rdi + 64 * w + 1024. As
// for transposeP. Modifies %rax, %ymm0-ymm5, %ymm15 and its frame.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_transposeS)

Lp256_montjscalarmul_transposeS:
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
        vextracti128 $1, %ymm0, 1024(%rdi)
        vmovdqu %xmm1, 64(%rdi)
        vextracti128 $1, %ymm1, 1088(%rdi)
        vmovdqu %xmm2, 128(%rdi)
        vextracti128 $1, %ymm2, 1152(%rdi)
        vmovdqu %xmm3, 192(%rdi)
        vextracti128 $1, %ymm3, 1216(%rdi)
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
        vmovdqu %xmm0, 256(%rdi)
        vextracti128 $1, %ymm0, 1280(%rdi)
        vmovdqu %xmm1, 320(%rdi)
        vextracti128 $1, %ymm1, 1344(%rdi)
        vmovdqu %xmm2, 384(%rdi)
        vextracti128 $1, %ymm2, 1408(%rdi)
        vmovdqu %xmm3, 448(%rdi)
        vextracti128 $1, %ymm3, 1472(%rdi)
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
        vmovdqu %xmm0, 512(%rdi)
        vextracti128 $1, %ymm0, 1536(%rdi)
        vmovdqu %xmm1, 576(%rdi)
        vextracti128 $1, %ymm1, 1600(%rdi)
        vmovdqu %xmm2, 640(%rdi)
        vextracti128 $1, %ymm2, 1664(%rdi)
        vmovdqu %xmm3, 704(%rdi)
        vextracti128 $1, %ymm3, 1728(%rdi)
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
        vmovdqu %xmm0, 768(%rdi)
        vextracti128 $1, %ymm0, 1792(%rdi)
        vmovdqu %xmm1, 832(%rdi)
        vextracti128 $1, %ymm1, 1856(%rdi)
        vmovdqu %xmm2, 896(%rdi)
        vextracti128 $1, %ymm2, 1920(%rdi)
        vmovdqu %xmm3, 960(%rdi)
        vextracti128 $1, %ymm3, 1984(%rdi)
        CFI_INC_RSP(520)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_transposeS)

// ****************************************************************************
// Local routine: the start of the chain. Arguments: %rdi = the state
// (X, N, Z, L, G), %rsi = the entry (X, 2Y), %rdx = the scale F. X, N := the
// entry, Z := 1 (2^256 mod p_256), L := 3 (X - F^2) (X + F^2), G := -N^2.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_start)

Lp256_montjscalarmul_start:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_DEC_RSP(128)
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
        movq    $1,  64(%rbx)
        movq    $0xffffffff00000000, %rax
        movq    %rax, 72(%rbx)
        movq    $-1,  80(%rbx)
        movq    $0x00000000fffffffe, %rax
        movq    %rax, 88(%rbx)
// ssf = sqr(Fs)
        leaq    (%rsp), %rdi
        leaq    (%r12), %rsi
        CFI_CALL(Lp256_montjscalarmul_sqr)
// ssa = sub(xe, ssf)
        leaq    32(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_sub)
// ssb = add(xe, ssf)
        leaq    64(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_add)
// sst = mul(ssa, ssb)
        leaq    (%rsp), %rdi
        leaq    32(%rsp), %rsi
        leaq    64(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_mul)
// ssL = triple(sst)
        leaq    96(%rbx), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmul_triple)
// ssG = negsqr(ne)
        leaq    128(%rbx), %rdi
        leaq    32(%rbx), %rsi
        CFI_CALL(Lp256_montjscalarmul_negsqr)
        CFI_INC_RSP(128)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_start)

// ****************************************************************************
// Local routine: the windows of one batch. Arguments: %rdi = the state, %rsi =
// the 32 entries looked up (entry j at %rsi + 64 * j), %rdx = their 32 digit
// bytes, %rcx = the number of windows c (31 or 11). For j = c - 1 down to 0:
// window j, with the entry negated iff its digit byte is >= 128.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_windows)

Lp256_montjscalarmul_windows:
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
Lp256_montjscalarmul_windows_loop:
        subq    $1, %r13
        movzbl (%r12,%r13), %eax
        shrl    $7, %eax
        movq    %rax, %rdx
        negq    %rdx
        movq    %r13, %rsi
        shlq    $6, %rsi
        addq    %rbp, %rsi
        movq    %rbx, %rdi
        CFI_CALL(Lp256_montjscalarmul_window)
        testq   %r13, %r13
        jnz     Lp256_montjscalarmul_windows_loop
        CFI_INC_RSP(8)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_windows)

// ****************************************************************************
// Local routine: one window. Arguments: %rdi = the state, %rsi = the entry
// looked up (X, 2Y), %rdx = 0 or -1 (negate the entry). Five doublings with
// the tangent, a doubling, the entry's 2Y negated mod p_256 (optneg) if
// %rdx = -1, and the mixed addition.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_window)

Lp256_montjscalarmul_window:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_DEC_RSP(32)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
        movq    %rbx, %rdi
        CFI_CALL(Lp256_montjscalarmul_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp256_montjscalarmul_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp256_montjscalarmul_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp256_montjscalarmul_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp256_montjscalarmul_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp256_montjscalarmul_dbl)
// ne = optneg(%rdx, 2Y): the entry's 2Y, negated if %rdx is nonzero
        leaq    (%rsp), %rdi
        movq    %r12, %rsi
        leaq    32(%rbp), %rdx
        CFI_CALL(Lp256_montjscalarmul_optneg)
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movq    %rsp, %rdx
        CFI_CALL(Lp256_montjscalarmul_madd)
        CFI_INC_RSP(32)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_window)

// ****************************************************************************
// Local routine: a doubling with the tangent. Argument: %rdi = the state
// (X, N, Z, L, G), updated to the state of -2 times the point: v = X G,
// X := L^2 + 2 v, D = X + v (not reduced), Z := Z N, N := G^2 + 2 L D,
// L := L N + D^2, G := -N^2.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_dbltan)

Lp256_montjscalarmul_dbltan:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_DEC_RSP(64)
        movq    %rdi, %rbx
// dv = mul(X, G)
        leaq    (%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    128(%rbx), %rdx
        CFI_CALL(Lp256_montjscalarmul_mul)
// dX = sqrplus(L, dv)
        leaq    (%rbx), %rdi
        leaq    96(%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_sqrplus)
// dD = lazyadd(dX, dv)
        leaq    32(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_lazyadd)
// dZ = mul(Z, N)
        leaq    64(%rbx), %rdi
        leaq    64(%rbx), %rsi
        leaq    32(%rbx), %rdx
        CFI_CALL(Lp256_montjscalarmul_mul)
// dN = sqr2dot(G, L, dD)
        leaq    32(%rbx), %rdi
        leaq    128(%rbx), %rsi
        leaq    96(%rbx), %rdx
        leaq    32(%rsp), %rcx
        CFI_CALL(Lp256_montjscalarmul_sqr2dot)
// dG = negsqr(dN)
        leaq    128(%rbx), %rdi
        leaq    32(%rbx), %rsi
        CFI_CALL(Lp256_montjscalarmul_negsqr)
// dL = dotsq(L, dN, dD)
        leaq    96(%rbx), %rdi
        leaq    96(%rbx), %rsi
        leaq    32(%rbx), %rdx
        leaq    32(%rsp), %rcx
        CFI_CALL(Lp256_montjscalarmul_dotsq)
        CFI_INC_RSP(64)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_dbltan)

// ****************************************************************************
// Local routine: a doubling without the tangent (before an addition).
// Argument: %rdi = the state; X, N, Z updated as in dbltan, L and G not.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_dbl)

Lp256_montjscalarmul_dbl:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_DEC_RSP(64)
        movq    %rdi, %rbx
// dv = mul(X, G)
        leaq    (%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    128(%rbx), %rdx
        CFI_CALL(Lp256_montjscalarmul_mul)
// dX = sqrplus(L, dv)
        leaq    (%rbx), %rdi
        leaq    96(%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_sqrplus)
// dD = lazyadd(dX, dv)
        leaq    32(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_lazyadd)
// dZ = mul(Z, N)
        leaq    64(%rbx), %rdi
        leaq    64(%rbx), %rsi
        leaq    32(%rbx), %rdx
        CFI_CALL(Lp256_montjscalarmul_mul)
// dN = sqr2dot(G, L, dD)
        leaq    32(%rbx), %rdi
        leaq    128(%rbx), %rsi
        leaq    96(%rbx), %rdx
        leaq    32(%rsp), %rcx
        CFI_CALL(Lp256_montjscalarmul_sqr2dot)
        CFI_INC_RSP(64)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_dbl)

// ****************************************************************************
// Local routine: the mixed addition with the tangent. Arguments: %rdi = the
// state (X, N, Z) (L, G are outputs only), %rsi = the X of the entry, %rdx =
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
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_DEC_RSP(224)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
// mzz = sqr(Z)
        leaq    (%rsp), %rdi
        leaq    64(%rbx), %rsi
        CFI_CALL(Lp256_montjscalarmul_sqr)
// mt1 = mul(xe, mzz)
        leaq    32(%rsp), %rdi
        leaq    (%rbp), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_mul)
// mh = sub(mt1, X)
        leaq    64(%rsp), %rdi
        leaq    32(%rsp), %rsi
        leaq    (%rbx), %rdx
        CFI_CALL(Lp256_montjscalarmul_sub)
// mzzz = mul(Z, mzz)
        leaq    32(%rsp), %rdi
        leaq    64(%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_mul)
// mhh = sqr(mh)
        leaq    (%rsp), %rdi
        leaq    64(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmul_sqr)
// mt2 = mul(ne, mzzz)
        leaq    96(%rsp), %rdi
        leaq    (%r12), %rsi
        leaq    32(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_mul)
// mr = sub(mt2, N)
        leaq    32(%rsp), %rdi
        leaq    96(%rsp), %rsi
        leaq    32(%rbx), %rdx
        CFI_CALL(Lp256_montjscalarmul_sub)
// mR = half(mr)
        leaq    96(%rsp), %rdi
        leaq    32(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmul_half)
// mV = mul(X, mhh)
        leaq    128(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_mul)
// mJ = mul(mh, mhh)
        leaq    160(%rsp), %rdi
        leaq    64(%rsp), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_mul)
// mt3 = sqr(mR)
        leaq    (%rsp), %rdi
        leaq    96(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmul_sqr)
// mX1 = sub(mt3, mV)
        leaq    192(%rsp), %rdi
        leaq    (%rsp), %rsi
        leaq    128(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_sub)
// mX2 = sub(mX1, mV)
        leaq    (%rsp), %rdi
        leaq    192(%rsp), %rsi
        leaq    128(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_sub)
// mX = sub(mX2, mJ)
        leaq    (%rbx), %rdi
        leaq    (%rsp), %rsi
        leaq    160(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_sub)
// mw = sub(mX, mV)
        leaq    (%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    128(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_sub)
// mvv = sub(mw, mJ)
        leaq    128(%rsp), %rdi
        leaq    (%rsp), %rsi
        leaq    160(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_sub)
// mZ = mul(Z, mh)
        leaq    64(%rbx), %rdi
        leaq    64(%rbx), %rsi
        leaq    64(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmul_mul)
// mN = dot(mr, mw, N, mJ)
        leaq    32(%rbx), %rdi
        leaq    32(%rsp), %rsi
        leaq    (%rsp), %rdx
        leaq    32(%rbx), %rcx
        leaq    160(%rsp), %r8
        CFI_CALL(Lp256_montjscalarmul_dot)
// mL = dot(mw, mvv, mR, mN)
        leaq    96(%rbx), %rdi
        leaq    (%rsp), %rsi
        leaq    128(%rsp), %rdx
        leaq    96(%rsp), %rcx
        leaq    32(%rbx), %r8
        CFI_CALL(Lp256_montjscalarmul_dot)
// mG = negsqr(mN)
        leaq    128(%rbx), %rdi
        leaq    32(%rbx), %rsi
        CFI_CALL(Lp256_montjscalarmul_negsqr)
        CFI_INC_RSP(224)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_madd)

// ****************************************************************************
// Local routine: the end. Arguments: %rdi = res, %rsi = the state, %rdx = F,
// %rcx = NEGM. res := (X, Y, Z F) with Y = N / 2, negated if NEGM = -1.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_end)

Lp256_montjscalarmul_end:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_DEC_RSP(40)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
        movq    %rcx, %r13
// zo = mul(Z, F): res.z
        leaq    64(%rbx), %rdi
        leaq    64(%rbp), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp256_montjscalarmul_mul)
// t = half(N)
        leaq    (%rsp), %rdi
        leaq    32(%rbp), %rsi
        CFI_CALL(Lp256_montjscalarmul_half)
// yo = optneg(t): res.y = -t if NEGM = -1, else t
        leaq    32(%rbx), %rdi
        movq    %r13, %rsi
        movq    %rsp, %rdx
        CFI_CALL(Lp256_montjscalarmul_optneg)
// res.x = X
        movq    (%rbp), %rax
        movq    %rax, (%rbx)
        movq    8(%rbp), %rax
        movq    %rax, 8(%rbx)
        movq    16(%rbp), %rax
        movq    %rax, 16(%rbx)
        movq    24(%rbp), %rax
        movq    %rax, 24(%rbx)
        CFI_INC_RSP(40)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_end)

// ****************************************************************************
// Local copy of bignum_montmul_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_mul)

Lp256_montjscalarmul_mul:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        movq    %rdx, %rcx
        xorl    %r13d, %r13d
        movq    (%rcx), %rdx
        mulxq   (%rsi), %r8, %r9
        mulxq   8(%rsi), %rbx, %r10
        adcq    %rbx, %r9
        mulxq   16(%rsi), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   24(%rsi), %rbx, %r12
        adcq    %rbx, %r11
        adcq    %r13, %r12
        movq    8(%rcx), %rdx
        xorl    %r14d, %r14d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcq    %r14, %r13
        xorl    %r15d, %r15d
        movq    $0x0000000100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        notq    %rdx
        leaq    2(%rdx), %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %r15, %r13
        adoxq   %r15, %r14
        adcq    %r15, %r14
        movq    16(%rcx), %rdx
        xorl    %r8d, %r8d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adoxq   %r8, %r14
        mulxq   24(%rsi), %rax, %rbx
        adcq    %rax, %r13
        adcq    %rbx, %r14
        adcq    %r8, %r15
        movq    24(%rcx), %rdx
        xorl    %r9d, %r9d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        adoxq   %r9, %r15
        mulxq   24(%rsi), %rax, %rbx
        adcq    %rax, %r14
        adcq    %rbx, %r15
        adcq    %r9, %r8
        xorl    %r9d, %r9d
        movq    $0x0000000100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        notq    %rdx
        leaq    2(%rdx), %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %r9, %r15
        adoxq   %r9, %r8
        adcq    %r9, %r8
        movl    $1, %ecx
        addq    %r12, %rcx
        decq    %rdx
        adcq    %r13, %rdx
        decq    %r9
        movq    %r9, %rax
        adcq    %r14, %r9
        movl    $0x00000000fffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovcq  %rcx, %r12
        cmovcq  %rdx, %r13
        cmovcq  %r9, %r14
        cmovcq  %r11, %r15
        movq    %r12, (%rdi)
        movq    %r13, 8(%rdi)
        movq    %r14, 16(%rdi)
        movq    %r15, 24(%rdi)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_mul)

// ****************************************************************************
// Local copy of bignum_montsqr_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_sqr)

Lp256_montjscalarmul_sqr:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        movq    (%rsi), %rdx
        mulxq   %rdx, %r8, %r15
        mulxq   8(%rsi), %r9, %r10
        mulxq   24(%rsi), %r11, %r12
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %r13, %r14
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    24(%rsi), %rdx
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcq    %rbp, %r14
        xorl    %ebp, %ebp
        adcxq   %r9, %r9
        adoxq   %r15, %r9
        movq    8(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    16(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    24(%rsi), %rdx
        mulxq   %rdx, %rax, %r15
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %rbp, %r15
        adoxq   %rbp, %r15
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    $0xffffffff00000001, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        movl    %ebp, %r9d
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        addq    %r9, %r14
        adcq    %rbp, %r15
        movl    %ebp, %r8d
        adcq    %rbp, %r8
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    $0xffffffff00000001, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %r8
        adcq    %rbp, %r8
        movl    $1, %ecx
        addq    %r12, %rcx
        leaq    -1(%rdx), %rdx
        adcq    %r13, %rdx
        leaq    -1(%rbp), %rbp
        movq    %rbp, %rax
        adcq    %r14, %rbp
        movl    $0x00000000fffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovcq  %rcx, %r12
        cmovcq  %rdx, %r13
        cmovcq  %rbp, %r14
        cmovcq  %r11, %r15
        movq    %r12, (%rdi)
        movq    %r13, 8(%rdi)
        movq    %r14, 16(%rdi)
        movq    %r15, 24(%rdi)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_sqr)

// ****************************************************************************
// Local copy of bignum_add_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_add)

Lp256_montjscalarmul_add:
        CFI_START
        xorq    %r11, %r11
        movq    (%rsi), %rax
        addq    (%rdx), %rax
        movq    8(%rsi), %rcx
        adcq    8(%rdx), %rcx
        movq    16(%rsi), %r8
        adcq    16(%rdx), %r8
        movq    24(%rsi), %r9
        adcq    24(%rdx), %r9
        adcq    %r11, %r11
        subq    $-1, %rax
        movl    $0x00000000ffffffff, %r10d
        sbbq    %r10, %rcx
        sbbq    $0, %r8
        movq    $0xffffffff00000001, %rdx
        sbbq    %rdx, %r9
        sbbq    $0, %r11
        andq    %r11, %r10
        andq    %r11, %rdx
        addq    %r11, %rax
        movq    %rax, (%rdi)
        adcq    %r10, %rcx
        movq    %rcx, 8(%rdi)
        adcq    $0, %r8
        movq    %r8, 16(%rdi)
        adcq    %rdx, %r9
        movq    %r9, 24(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_add)

// ****************************************************************************
// Local copy of bignum_sub_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_sub)

Lp256_montjscalarmul_sub:
        CFI_START
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    8(%rsi), %rcx
        sbbq    8(%rdx), %rcx
        movq    16(%rsi), %r8
        sbbq    16(%rdx), %r8
        movq    24(%rsi), %r9
        sbbq    24(%rdx), %r9
        movl    $0x00000000ffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, (%rdi)
        adcq    %r10, %rcx
        movq    %rcx, 8(%rdi)
        adcq    $0, %r8
        movq    %r8, 16(%rdi)
        adcq    %rdx, %r9
        movq    %r9, 24(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_sub)

// ****************************************************************************
// Local copy of bignum_neg_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_neg)

Lp256_montjscalarmul_neg:
        CFI_START
        movq    (%rsi), %rax
        movq    8(%rsi), %rcx
        movq    %rax, %r10
        orq     %rcx, %r10
        movq    16(%rsi), %r8
        movq    24(%rsi), %r9
        movq    %r8, %r11
        orq     %r9, %r11
        orq     %r10, %r11
        negq    %r11
        sbbq    %rdx, %rdx
        movl    $0x00000000ffffffff, %r10d
        movq    $0xffffffff00000001, %r11
        andq    %rdx, %r10
        andq    %rdx, %r11
        subq    %rax, %rdx
        movl    $0, %eax
        sbbq    %rcx, %r10
        sbbq    %r8, %rax
        sbbq    %r9, %r11
        movq    %rdx, (%rdi)
        movq    %r10, 8(%rdi)
        movq    %rax, 16(%rdi)
        movq    %r11, 24(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_neg)

// ****************************************************************************
// Local copy of bignum_half_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_half)

Lp256_montjscalarmul_half:
        CFI_START
        movq    (%rsi), %rax
        movl    $1, %ecx
        andq    %rax, %rcx
        negq    %rcx
        movl    $0x00000000ffffffff, %edx
        xorq    %r9, %r9
        andq    %rcx, %rdx
        subq    %rdx, %r9
        xorq    %r8, %r8
        addq    %rax, %rcx
        adcq    8(%rsi), %rdx
        adcq    16(%rsi), %r8
        adcq    24(%rsi), %r9
        sbbq    %rax, %rax
        shrdq   $1, %rdx, %rcx
        movq    %rcx, (%rdi)
        shrdq   $1, %r8, %rdx
        movq    %rdx, 8(%rdi)
        shrdq   $1, %r9, %r8
        movq    %r8, 16(%rdi)
        shrdq   $1, %rax, %r9
        movq    %r9, 24(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_half)

// ****************************************************************************
// Local copy of bignum_triple_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_triple)

Lp256_montjscalarmul_triple:
        CFI_START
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
        movl    $1, %edx
        adcxq   %rax, %rdx
        adoxq   %rax, %rdx
        addq    %rdx, %r8
        movq    $0x0000000100000000, %rax
        mulxq   %rax, %rax, %rcx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        subq    %rax, %r9
        sbbq    %rcx, %r10
        movq    $0xffffffff00000001, %rax
        mulxq   %rax, %rax, %rcx
        sbbq    %rax, %r11
        sbbq    %rcx, %rdx
        decq    %rdx
        movl    $0x00000000ffffffff, %eax
        andq    %rdx, %rax
        xorl    %ecx, %ecx
        subq    %rax, %rcx
        addq    %rdx, %r8
        movq    %r8, (%rdi)
        adcq    %rax, %r9
        movq    %r9, 8(%rdi)
        adcq    $0, %r10
        movq    %r10, 16(%rdi)
        adcq    %rcx, %r11
        movq    %r11, 24(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_triple)

// ****************************************************************************
// Local copy of bignum_optneg_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_optneg)

Lp256_montjscalarmul_optneg:
        CFI_START
        movq    (%rdx), %rax
        orq     8(%rdx), %rax
        movq    16(%rdx), %rcx
        orq     24(%rdx), %rcx
        orq     %rcx, %rax
        negq    %rax
        sbbq    %rax, %rax
        andq    %rax, %rsi
        negq    %rsi
        sbbq    %rsi, %rsi
        notq    %rsi
        movq    $0xffffffffffffffff, %rax
        movl    $0x00000000ffffffff, %ecx
        orq     %rsi, %rcx
        movq    %rsi, %r8
        movq    $0xffffffff00000001, %r9
        orq     %rsi, %r9
        subq    (%rdx), %rax
        sbbq    8(%rdx), %rcx
        sbbq    16(%rdx), %r8
        sbbq    24(%rdx), %r9
        xorq    %rsi, %rax
        movq    %rax, (%rdi)
        xorq    %rsi, %rcx
        movq    %rcx, 8(%rdi)
        xorq    %rsi, %r8
        movq    %r8, 16(%rdi)
        xorq    %rsi, %r9
        movq    %r9, 24(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_optneg)

// ****************************************************************************
// Local routine dot:
// z = (a * b + c * d) / 2^256 mod p_256 (%rdi = z, %rsi = a, %rdx = b,
// %rcx = c, %r8 = d; inputs < 2^256): the rows of a * b, stored, the rows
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
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(88)
        movq    %rdi, 64(%rsp)
        movq    %rcx, 72(%rsp)
        movq    %r8, 80(%rsp)
        movq    %rdx, %rcx
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        mulxq   8(%rsi), %rbx, %r10
        adcq    %rbx, %r9
        mulxq   16(%rsi), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   24(%rsi), %rbx, %r12
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        movq    8(%rcx), %rdx
        xorl    %r13d, %r13d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcq    %rbp, %r13
        movq    16(%rcx), %rdx
        xorl    %r14d, %r14d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        adcq    %rbp, %r14
        movq    24(%rcx), %rdx
        xorl    %r15d, %r15d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcq    %rbp, %r15
        movq    %r8, (%rsp)
        movq    %r9, 8(%rsp)
        movq    %r10, 16(%rsp)
        movq    %r11, 24(%rsp)
        movq    %r12, 32(%rsp)
        movq    %r13, 40(%rsp)
        movq    %r14, 48(%rsp)
        movq    %r15, 56(%rsp)
        movq    72(%rsp), %rsi
        movq    80(%rsp), %rcx
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        mulxq   8(%rsi), %rbx, %r10
        adcq    %rbx, %r9
        mulxq   16(%rsi), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   24(%rsi), %rbx, %r12
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        movq    8(%rcx), %rdx
        xorl    %r13d, %r13d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcq    %rbp, %r13
        movq    16(%rcx), %rdx
        xorl    %r14d, %r14d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        adcq    %rbp, %r14
        movq    24(%rcx), %rdx
        xorl    %r15d, %r15d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcq    %rbp, %r15
        movl    $0, %edi
        addq    (%rsp), %r8
        adcq    8(%rsp), %r9
        adcq    16(%rsp), %r10
        adcq    24(%rsp), %r11
        adcq    32(%rsp), %r12
        adcq    40(%rsp), %r13
        adcq    48(%rsp), %r14
        adcq    56(%rsp), %r15
        adcq    $0, %rdi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    $0xffffffff00000001, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        adoxq   %rbp, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rdi
        adcxq   %rbp, %rdi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    $0xffffffff00000001, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rdi
        adcxq   %rbp, %rdi
        movq    %rdi, %rax
        shlq    $32, %rax
        movq    %rax, %rbx
        negq    %rbx
        movq    %rdi, %rcx
        negq    %rcx
        sbbq    %rcx, %rcx
        subq    %rdi, %rax
        addq    %rcx, %rax
        addq    %rdi, %r12
        adcq    %rbx, %r13
        adcq    %rcx, %r14
        adcq    %rax, %r15
        movl    $0, %edi
        adcq    %rdi, %rdi
        movl    $1, %eax
        addq    %r12, %rax
        movq    $0xffffffff00000000, %rbx
        adcq    %r13, %rbx
        movq    $-1, %rcx
        adcq    %r14, %rcx
        movl    $0xfffffffe, %edx
        adcq    %r15, %rdx
        adcq    $-1, %rdi
        cmovcq  %rax, %r12
        cmovcq  %rbx, %r13
        cmovcq  %rcx, %r14
        cmovcq  %rdx, %r15
        movq    64(%rsp), %rsi
        movq    %r12, (%rsi)
        movq    %r13, 8(%rsi)
        movq    %r14, 16(%rsi)
        movq    %r15, 24(%rsi)
        CFI_INC_RSP(88)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_dot)

// ****************************************************************************
// Local routine dotsq:
// z = (a * b + c^2) / 2^256 mod p_256 (%rdi = z, %rsi = a, %rdx = b,
// %rcx = c; inputs < 2^256): the rows of a * b, stored, the square of c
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
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(88)
        movq    %rdi, 64(%rsp)
        movq    %rcx, 72(%rsp)
        movq    %rdx, %rcx
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        mulxq   8(%rsi), %rbx, %r10
        adcq    %rbx, %r9
        mulxq   16(%rsi), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   24(%rsi), %rbx, %r12
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        movq    8(%rcx), %rdx
        xorl    %r13d, %r13d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcq    %rbp, %r13
        movq    16(%rcx), %rdx
        xorl    %r14d, %r14d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        adcq    %rbp, %r14
        movq    24(%rcx), %rdx
        xorl    %r15d, %r15d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcq    %rbp, %r15
        movq    %r8, (%rsp)
        movq    %r9, 8(%rsp)
        movq    %r10, 16(%rsp)
        movq    %r11, 24(%rsp)
        movq    %r12, 32(%rsp)
        movq    %r13, 40(%rsp)
        movq    %r14, 48(%rsp)
        movq    %r15, 56(%rsp)
        movq    72(%rsp), %rsi
        movq    (%rsi), %rdx
        mulxq   8(%rsi), %r9, %r10
        mulxq   24(%rsi), %r11, %r12
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %r13, %r14
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    24(%rsi), %rdx
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        xorl    %r15d, %r15d
        movq    (%rsi), %rdx
        mulxq   %rdx, %r8, %rbx
        adcxq   %r9, %r9
        adoxq   %rbx, %r9
        movq    8(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rbx, %r11
        movq    16(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rbx, %r13
        movq    24(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %rbp, %r15
        adoxq   %rbx, %r15
        movl    $0, %edi
        addq    (%rsp), %r8
        adcq    8(%rsp), %r9
        adcq    16(%rsp), %r10
        adcq    24(%rsp), %r11
        adcq    32(%rsp), %r12
        adcq    40(%rsp), %r13
        adcq    48(%rsp), %r14
        adcq    56(%rsp), %r15
        adcq    $0, %rdi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    $0xffffffff00000001, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        adoxq   %rbp, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rdi
        adcxq   %rbp, %rdi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    $0xffffffff00000001, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rdi
        adcxq   %rbp, %rdi
        movq    %rdi, %rax
        shlq    $32, %rax
        movq    %rax, %rbx
        negq    %rbx
        movq    %rdi, %rcx
        negq    %rcx
        sbbq    %rcx, %rcx
        subq    %rdi, %rax
        addq    %rcx, %rax
        addq    %rdi, %r12
        adcq    %rbx, %r13
        adcq    %rcx, %r14
        adcq    %rax, %r15
        movl    $0, %edi
        adcq    %rdi, %rdi
        movl    $1, %eax
        addq    %r12, %rax
        movq    $0xffffffff00000000, %rbx
        adcq    %r13, %rbx
        movq    $-1, %rcx
        adcq    %r14, %rcx
        movl    $0xfffffffe, %edx
        adcq    %r15, %rdx
        adcq    $-1, %rdi
        cmovcq  %rax, %r12
        cmovcq  %rbx, %r13
        cmovcq  %rcx, %r14
        cmovcq  %rdx, %r15
        movq    64(%rsp), %rsi
        movq    %r12, (%rsi)
        movq    %r13, 8(%rsi)
        movq    %r14, 16(%rsi)
        movq    %r15, 24(%rsi)
        CFI_INC_RSP(88)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_dotsq)

// ****************************************************************************
// Local routine sqr2dot:
// z = (a^2 + 2 * b * c) / 2^256 mod p_256 (%rdi = z, %rsi = a, %rdx = b,
// %rcx = c; inputs < 2^256): the square of a, stored, twice the rows of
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
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(72)
        movq    %rdi, 64(%rsp)
        movq    %rdx, %rdi
        movq    (%rsi), %rdx
        mulxq   8(%rsi), %r9, %r10
        mulxq   24(%rsi), %r11, %r12
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %r13, %r14
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    24(%rsi), %rdx
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        xorl    %r15d, %r15d
        movq    (%rsi), %rdx
        mulxq   %rdx, %r8, %rbx
        adcxq   %r9, %r9
        adoxq   %rbx, %r9
        movq    8(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rbx, %r11
        movq    16(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rbx, %r13
        movq    24(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %rbp, %r15
        adoxq   %rbx, %r15
        movq    %r8, (%rsp)
        movq    %r9, 8(%rsp)
        movq    %r10, 16(%rsp)
        movq    %r11, 24(%rsp)
        movq    %r12, 32(%rsp)
        movq    %r13, 40(%rsp)
        movq    %r14, 48(%rsp)
        movq    %r15, 56(%rsp)
        movq    %rdi, %rsi
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        mulxq   8(%rsi), %rbx, %r10
        adcq    %rbx, %r9
        mulxq   16(%rsi), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   24(%rsi), %rbx, %r12
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        movq    8(%rcx), %rdx
        xorl    %r13d, %r13d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcq    %rbp, %r13
        movq    16(%rcx), %rdx
        xorl    %r14d, %r14d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        adcq    %rbp, %r14
        movq    24(%rcx), %rdx
        xorl    %r15d, %r15d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcq    %rbp, %r15
        xorl    %edi, %edi
        addq    %r8, %r8
        adcq    %r9, %r9
        adcq    %r10, %r10
        adcq    %r11, %r11
        adcq    %r12, %r12
        adcq    %r13, %r13
        adcq    %r14, %r14
        adcq    %r15, %r15
        adcq    %rdi, %rdi
        addq    (%rsp), %r8
        adcq    8(%rsp), %r9
        adcq    16(%rsp), %r10
        adcq    24(%rsp), %r11
        adcq    32(%rsp), %r12
        adcq    40(%rsp), %r13
        adcq    48(%rsp), %r14
        adcq    56(%rsp), %r15
        adcq    $0, %rdi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    $0xffffffff00000001, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        adoxq   %rbp, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rdi
        adcxq   %rbp, %rdi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    $0xffffffff00000001, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rdi
        adcxq   %rbp, %rdi
        movq    %rdi, %rax
        shlq    $32, %rax
        movq    %rax, %rbx
        negq    %rbx
        movq    %rdi, %rcx
        negq    %rcx
        sbbq    %rcx, %rcx
        subq    %rdi, %rax
        addq    %rcx, %rax
        addq    %rdi, %r12
        adcq    %rbx, %r13
        adcq    %rcx, %r14
        adcq    %rax, %r15
        movl    $0, %edi
        adcq    %rdi, %rdi
        movl    $1, %eax
        addq    %r12, %rax
        movq    $0xffffffff00000000, %rbx
        adcq    %r13, %rbx
        movq    $-1, %rcx
        adcq    %r14, %rcx
        movl    $0xfffffffe, %edx
        adcq    %r15, %rdx
        adcq    $-1, %rdi
        cmovcq  %rax, %r12
        cmovcq  %rbx, %r13
        cmovcq  %rcx, %r14
        cmovcq  %rdx, %r15
        movq    64(%rsp), %rsi
        movq    %r12, (%rsi)
        movq    %r13, 8(%rsi)
        movq    %r14, 16(%rsi)
        movq    %r15, 24(%rsi)
        CFI_INC_RSP(72)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_sqr2dot)

// ****************************************************************************
// Local routine sqrplus:
// z = (a^2 / 2^256 + 2 * s) mod p_256 (%rdi = z, %rsi = a, %rdx = s;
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
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        movq    %rdx, %rcx
        movq    (%rsi), %rdx
        mulxq   8(%rsi), %r9, %r10
        mulxq   24(%rsi), %r11, %r12
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %r13, %r14
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    24(%rsi), %rdx
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        xorl    %r15d, %r15d
        movq    (%rsi), %rdx
        mulxq   %rdx, %r8, %rbx
        adcxq   %r9, %r9
        adoxq   %rbx, %r9
        movq    8(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rbx, %r11
        movq    16(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rbx, %r13
        movq    24(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %rbp, %r15
        adoxq   %rbx, %r15
        xorl    %esi, %esi
        addq    (%rcx), %r12
        adcq    8(%rcx), %r13
        adcq    16(%rcx), %r14
        adcq    24(%rcx), %r15
        adcq    $0, %rsi
        addq    (%rcx), %r12
        adcq    8(%rcx), %r13
        adcq    16(%rcx), %r14
        adcq    24(%rcx), %r15
        adcq    $0, %rsi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    $0xffffffff00000001, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        adoxq   %rbp, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rsi
        adcxq   %rbp, %rsi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    $0xffffffff00000001, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rsi
        adcxq   %rbp, %rsi
        movq    %rsi, %rax
        shlq    $32, %rax
        movq    %rax, %rbx
        negq    %rbx
        movq    %rsi, %rcx
        negq    %rcx
        sbbq    %rcx, %rcx
        subq    %rsi, %rax
        addq    %rcx, %rax
        addq    %rsi, %r12
        adcq    %rbx, %r13
        adcq    %rcx, %r14
        adcq    %rax, %r15
        movl    $0, %esi
        adcq    %rsi, %rsi
        movl    $1, %eax
        addq    %r12, %rax
        movq    $0xffffffff00000000, %rbx
        adcq    %r13, %rbx
        movq    $-1, %rcx
        adcq    %r14, %rcx
        movl    $0xfffffffe, %edx
        adcq    %r15, %rdx
        adcq    $-1, %rsi
        cmovcq  %rax, %r12
        cmovcq  %rbx, %r13
        cmovcq  %rcx, %r14
        cmovcq  %rdx, %r15
        movq    %r12, (%rdi)
        movq    %r13, 8(%rdi)
        movq    %r14, 16(%rdi)
        movq    %r15, 24(%rdi)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_sqrplus)

// ****************************************************************************
// Local routine negsqr:
// z = p_256 - (a^2 / 2^256 mod p_256), in (0, p_256] (%rdi = z,
// %rsi = a; a < p_256): the square of a and the Montgomery reduction,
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
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        movq    (%rsi), %rdx
        mulxq   8(%rsi), %r9, %r10
        mulxq   24(%rsi), %r11, %r12
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %r13, %r14
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    24(%rsi), %rdx
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        xorl    %r15d, %r15d
        movq    (%rsi), %rdx
        mulxq   %rdx, %r8, %rbx
        adcxq   %r9, %r9
        adoxq   %rbx, %r9
        movq    8(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rbx, %r11
        movq    16(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rbx, %r13
        movq    24(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %rbp, %r15
        adoxq   %rbx, %r15
        xorl    %esi, %esi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    $0xffffffff00000001, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        adoxq   %rbp, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rsi
        adcxq   %rbp, %rsi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    $0xffffffff00000001, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rsi
        adcxq   %rbp, %rsi
        movl    $1, %eax
        addq    %r12, %rax
        movq    $0xffffffff00000000, %rbx
        adcq    %r13, %rbx
        movq    $-1, %rcx
        adcq    %r14, %rcx
        movl    $0xfffffffe, %edx
        adcq    %r15, %rdx
        adcq    $-1, %rsi
        cmovcq  %rax, %r12
        cmovcq  %rbx, %r13
        cmovcq  %rcx, %r14
        cmovcq  %rdx, %r15
        movq    $-1, %rax
        movl    $0xffffffff, %ebx
        xorl    %ecx, %ecx
        movq    $0xffffffff00000001, %rdx
        subq    %r12, %rax
        sbbq    %r13, %rbx
        sbbq    %r14, %rcx
        sbbq    %r15, %rdx
        movq    %rax, (%rdi)
        movq    %rbx, 8(%rdi)
        movq    %rcx, 16(%rdi)
        movq    %rdx, 24(%rdi)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmul_negsqr)

// ****************************************************************************
// Local routine lazyadd:
// z = a + b if that is below 2^256, else a + b - p_256 (%rdi = z,
// %rsi = a, %rdx = b; a <= p_256 and b < 2^256), so z < 2^256 and
// z == a + b.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmul_lazyadd)

Lp256_montjscalarmul_lazyadd:
        CFI_START
        movq    (%rsi), %rax
        movq    8(%rsi), %rcx
        movq    16(%rsi), %r8
        movq    24(%rsi), %r9
        addq    (%rdx), %rax
        adcq    8(%rdx), %rcx
        adcq    16(%rdx), %r8
        adcq    24(%rdx), %r9
        sbbq    %rdx, %rdx
        movq    %rdx, %r10
        andl    $1, %r10d
        movq    $0xffffffff00000000, %r11
        andq    %rdx, %r11
        movl    $0xfffffffe, %esi
        andq    %rdx, %rsi
        addq    %r10, %rax
        adcq    %r11, %rcx
        adcq    %rdx, %r8
        adcq    %rsi, %r9
        movq    %rax, (%rdi)
        movq    %rcx, 8(%rdi)
        movq    %r8, 16(%rdi)
        movq    %r9, 24(%rdi)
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
