// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Jacobian form scalar multiplication for the P-521 generator
// Input scalar[9]; output res[27]
//
// extern void p521_jscalarmulbase
//   (uint64_t res[static 27],const uint64_t scalar[static 9]);
//
// Given a scalar n, returns a representation of n * G where G is the
// standard generator of the NIST elliptic curve P-521. The output is in
// Jacobian form, like p521_jscalarmul: the triple (x,y,z) represents the
// affine point (x/z^2,y/z^3) when z is nonzero or the point at infinity
// (group identity) if z = 0. If the result is the point at infinity (the
// scalar is a multiple of n_521) then the output has z coordinate zero.
// Any 576-bit scalar can be used.
//
// The method is a signed comb with four tables. The scalar is reduced mod
// n_521 to k, and K = k if k is odd, else K = n_521 - k (the result is then
// negated at the end), so that K is odd and 1 <= K <= n_521. With
// B = K DIV 2 + 2^527, K = sum_{p < 528} (2 * B_p - 1) * 2^p. Position
// p = b_m + 16 * v + j (j < 16) is tooth v of table m in column j, where
// tables m = 0, 1, 2, 3 have t_m = 8, 8, 8, 9 teeth and b_m = 400, 272,
// 144, 0. The comb computes R := sum_m d(m,15) * G and then, for j = 14
// down to 0, R := 2 * R + sum_m d(m,j) * G, where d(m,j) is the signed sum
// sum_v (2 * B_{b_m+16v+j} - 1) * 2^(b_m+16v); so R = K * G at the end.
// Each d(m,j) * G is a precomputed affine point (the digit with its top
// tooth +1, indexed by the other teeth: 128 entries for 8 teeth, 256 for
// 9) or its negation.
//
// Each column is summed as a tree over a common denominator: with
// A = d(0,j) * G + d(1,j) * G and B = d(2,j) * G + d(3,j) * G, the new R is
// (R + A) + (R + B), each of the five sums a chord of the curve with all
// points of a level at a common scale. The state between columns is -R as
// (x * F^2, -2 * y * F^3) with the scale F prepared for the x differences
// of the next column's pairs, so that a column costs 31 multiplications
// and 8 squarings. No addition is exceptional except the last when
// K = n_521, which gives z = 0 as it should.
//
// The table entries are looked up by byte-plane passes before they are
// used: the table is stored as byte planes (byte i of 16 consecutive
// entries together), and one pass over a table selects the entries of up
// to 16 columns at once with AVX2 vpshufb, applying the negation to the
// y bytes, and then transposes the planes back into entries. Every pass
// reads the whole table, so the timing and memory access pattern do not
// depend on the scalar. The 256-entry table is looked up once, for all 16
// columns, the three 128-entry tables twice, for columns 8..15 at the
// start and for columns 0..7 before column 8, which halves their buffer.
// The field operations are calls of local copies of bignum_mul_p521,
// bignum_sqr_p521, bignum_add_p521, bignum_sub_p521 and bignum_double_p521
// and of two local routines for 2 * x - y and 4 * x.
//
// This version uses the BMI2 and ADX instruction set extensions (MULX,
// ADCX and ADOX), like bignum_mul_p521, and AVX2 for the table lookups.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar
// Microsoft x64 ABI:   RCX = res, RDX = scalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p521_jscalarmulbase)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p521_jscalarmulbase)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p521_jscalarmulbase)
        .text
        .balign 64

// The stack frame: the looked-up entries, the temporaries of the column
// routines (sharing space with the scratch area of the lookups and with the
// scalar words), the state (X, N, F, L0, L1), the index and negation lane
// vectors, the result pointer and the mask for negating the result. The
// offsets are written as numerals since the AWS-LC FIPS delocator rejects
// nested expressions.

#define RB 0
#define SB 3888
#define SCR 6208
#define STATE 7232
#define CTL 7600
#define NEG 7680
#define RES 7744
#define FOLDM 7752

#define NSPACE 7768

S2N_BN_SYMBOL(p521_jscalarmulbase):
        CFI_START
        _CET_ENDBR

// The Windows version literally calls the standard ABI version, saving
// the callee-saved registers %xmm6-xmm15 (the lookups use %ymm0-ymm15).
// This simplifies the proofs since subroutine offsets are fixed.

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
        CFI_CALL(Lp521_jscalarmulbase_standard)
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

S2N_BN_SIZE_DIRECTIVE(p521_jscalarmulbase)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_standard)

Lp521_jscalarmulbase_standard:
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

// Preserve the "res" input argument

        movq    %rdi, RES(%rsp)

// Reduce the scalar mod n_521: k = scalar MOD n_521

        leaq    6208(%rsp), %rdi
        CFI_CALL(Lp521_jscalarmulbase_bignum_mod_n521_9)

// The odd recoding: K = k if k is odd, else K = n_521 - k and the result is
// negated at the end (the mask FOLDM). Then B = K DIV 2 + 2^527, so that
// K = sum_{p < 528} (2 * B_p - 1) * 2^p.

        movq    $0xbb6fb71e91386409, %rdx
        subq    6208(%rsp), %rdx
        movq    %rdx, 6280(%rsp)
        movq    $0x3bb5c9b8899c47ae, %rdx
        sbbq    6216(%rsp), %rdx
        movq    %rdx, 6288(%rsp)
        movq    $0x7fcc0148f709a5d0, %rdx
        sbbq    6224(%rsp), %rdx
        movq    %rdx, 6296(%rsp)
        movq    $0x51868783bf2f966b, %rdx
        sbbq    6232(%rsp), %rdx
        movq    %rdx, 6304(%rsp)
        movq    $0xfffffffffffffffa, %rdx
        sbbq    6240(%rsp), %rdx
        movq    %rdx, 6312(%rsp)
        movq    $0xffffffffffffffff, %rdx
        sbbq    6248(%rsp), %rdx
        movq    %rdx, 6320(%rsp)
        movq    $0xffffffffffffffff, %rdx
        sbbq    6256(%rsp), %rdx
        movq    %rdx, 6328(%rsp)
        movq    $0xffffffffffffffff, %rdx
        sbbq    6264(%rsp), %rdx
        movq    %rdx, 6336(%rsp)
        movq    $0x00000000000001ff, %rdx
        sbbq    6272(%rsp), %rdx
        movq    %rdx, 6344(%rsp)
        movl    6208(%rsp), %eax
        notl    %eax
        andl    $1, %eax
        negq    %rax
        movq    %rax, 7752(%rsp)
        testq   %rax, %rax
        movq    6208(%rsp), %r8
        cmovnzq 6280(%rsp), %r8
        movq    6216(%rsp), %r9
        cmovnzq 6288(%rsp), %r9
        movq    6224(%rsp), %r10
        cmovnzq 6296(%rsp), %r10
        movq    6232(%rsp), %r11
        cmovnzq 6304(%rsp), %r11
        movq    6240(%rsp), %rbx
        cmovnzq 6312(%rsp), %rbx
        movq    6248(%rsp), %rbp
        cmovnzq 6320(%rsp), %rbp
        movq    6256(%rsp), %r13
        cmovnzq 6328(%rsp), %r13
        movq    6264(%rsp), %r14
        cmovnzq 6336(%rsp), %r14
        movq    6272(%rsp), %r15
        cmovnzq 6344(%rsp), %r15
        shrdq   $1, %r9, %r8
        shrdq   $1, %r10, %r9
        shrdq   $1, %r11, %r10
        shrdq   $1, %rbx, %r11
        shrdq   $1, %rbp, %rbx
        shrdq   $1, %r13, %rbp
        shrdq   $1, %r14, %r13
        shrdq   $1, %r15, %r14
        shrq    $1, %r15
        orq     $0x8000, %r15
        movq    %r8, 6208(%rsp)
        movq    %r9, 6216(%rsp)
        movq    %r10, 6224(%rsp)
        movq    %r11, 6232(%rsp)
        movq    %rbx, 6240(%rsp)
        movq    %rbp, 6248(%rsp)
        movq    %r13, 6256(%rsp)
        movq    %r14, 6264(%rsp)
        movq    %r15, 6272(%rsp)

// The digits: for each column j = 0, ..., 15 (in %rcx, with %rdi = CTL + j)
// and table m, the tooth bits p = b_m + 16 * v + j of B (bit b_m + 16 * v of
// w = B >> j, in nine registers shifted one bit right at the end of each
// iteration) give the index byte CTL[16 * c + j] and the negation byte
// NEG[16 * c + j] (0 or 0xff), c = (m + 1) MOD 4: the entry is negated if
// the top tooth is 0, and then the index is the complement of the other
// teeth. The 8 bytes after the index bytes are zeroed, so that every 16
// index bytes read by a lookup pass are valid indices.

        movq    6208(%rsp), %r8
        movq    6216(%rsp), %r9
        movq    6224(%rsp), %r10
        movq    6232(%rsp), %r11
        movq    6240(%rsp), %rbx
        movq    6248(%rsp), %rbp
        movq    6256(%rsp), %r12
        movq    6264(%rsp), %r13
        movq    6272(%rsp), %r14
        xorl    %ecx, %ecx
        movq    %rcx, 7664(%rsp)
        leaq    7600(%rsp), %rdi
Lp521_jscalarmulbase_digitloop:
        xorl    %edx, %edx
        movq    %r14, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r13, %rax
        shrq    $48, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r13, %rax
        shrq    $32, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r13, %rax
        shrq    $16, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r13, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r12, %rax
        shrq    $48, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r12, %rax
        shrq    $32, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r12, %rax
        shrq    $16, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movl    %edx, %eax
        shrl    $7, %eax
        xorl    $1, %eax
        negl    %eax
        xorl    %eax, %edx
        andl    $127, %edx
        movb     %dl, 16(%rdi)
        movb     %al, 96(%rdi)
        xorl    %edx, %edx
        movq    %r12, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %rbp, %rax
        shrq    $48, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %rbp, %rax
        shrq    $32, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %rbp, %rax
        shrq    $16, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %rbp, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %rbx, %rax
        shrq    $48, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %rbx, %rax
        shrq    $32, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %rbx, %rax
        shrq    $16, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movl    %edx, %eax
        shrl    $7, %eax
        xorl    $1, %eax
        negl    %eax
        xorl    %eax, %edx
        andl    $127, %edx
        movb     %dl, 32(%rdi)
        movb     %al, 112(%rdi)
        xorl    %edx, %edx
        movq    %rbx, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r11, %rax
        shrq    $48, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r11, %rax
        shrq    $32, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r11, %rax
        shrq    $16, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r11, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r10, %rax
        shrq    $48, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r10, %rax
        shrq    $32, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r10, %rax
        shrq    $16, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movl    %edx, %eax
        shrl    $7, %eax
        xorl    $1, %eax
        negl    %eax
        xorl    %eax, %edx
        andl    $127, %edx
        movb     %dl, 48(%rdi)
        movb     %al, 128(%rdi)
        xorl    %edx, %edx
        movq    %r10, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r9, %rax
        shrq    $48, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r9, %rax
        shrq    $32, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r9, %rax
        shrq    $16, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r9, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r8, %rax
        shrq    $48, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r8, %rax
        shrq    $32, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r8, %rax
        shrq    $16, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r8, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movl    %edx, %eax
        shrl    $8, %eax
        xorl    $1, %eax
        negl    %eax
        xorl    %eax, %edx
        andl    $255, %edx
        movb     %dl, (%rdi)
        movb     %al, 80(%rdi)
        shrdq   $1, %r9, %r8
        shrdq   $1, %r10, %r9
        shrdq   $1, %r11, %r10
        shrdq   $1, %rbx, %r11
        shrdq   $1, %rbp, %rbx
        shrdq   $1, %r12, %rbp
        shrdq   $1, %r13, %r12
        shrdq   $1, %r14, %r13
        shrq    $1, %r14
        addq    $1, %rdi
        addl    $1, %ecx
        cmpl    $16, %ecx
        jne     Lp521_jscalarmulbase_digitloop

// The top column's entries are used negated

        notb     7711(%rsp)
        notb     7727(%rsp)
        notb     7743(%rsp)
        notb     7695(%rsp)

// Point at the table (the plane tables, then the constants of the passes)

        leaq    S2N_BN_SYMBOL(p521_jscalarmulbase_table)(%rip), %r15

// The lookups: one pass over each table for columns 0..15, or for columns
// 8..15 (the tables looked up in two batches)

        leaq    50688(%r15), %rsi
        leaq    7600(%rsp), %rdx
        leaq    7680(%rsp), %rcx
        leaq    3888(%rsp), %rdi
        leaq    84480(%r15), %rax
        CFI_CALL(Lp521_jscalarmulbase_pass256_16)
        leaq    (%r15), %rsi
        leaq    7624(%rsp), %rdx
        leaq    7704(%rsp), %rcx
        leaq    0(%rsp), %rdi
        leaq    84480(%r15), %rax
        CFI_CALL(Lp521_jscalarmulbase_pass128_8)
        leaq    16896(%r15), %rsi
        leaq    7640(%rsp), %rdx
        leaq    7720(%rsp), %rcx
        leaq    144(%rsp), %rdi
        leaq    84480(%r15), %rax
        CFI_CALL(Lp521_jscalarmulbase_pass128_8)
        leaq    33792(%r15), %rsi
        leaq    7656(%rsp), %rdx
        leaq    7736(%rsp), %rcx
        leaq    288(%rsp), %rdi
        leaq    84480(%r15), %rax
        CFI_CALL(Lp521_jscalarmulbase_pass128_8)
        vzeroupper

// The top column, then the other columns

        leaq    3024(%rsp), %rbp
        leaq    2592(%rsp), %r12
        leaq    6048(%rsp), %r13
        leaq    5904(%rsp), %r14
        CFI_CALL(Lp521_jscalarmulbase_column_top)
        leaq    2592(%rsp), %rbp
        leaq    2160(%rsp), %r12
        leaq    5904(%rsp), %r13
        leaq    5760(%rsp), %r14
        CFI_CALL(Lp521_jscalarmulbase_column)
        leaq    2160(%rsp), %rbp
        leaq    1728(%rsp), %r12
        leaq    5760(%rsp), %r13
        leaq    5616(%rsp), %r14
        CFI_CALL(Lp521_jscalarmulbase_column)
        leaq    1728(%rsp), %rbp
        leaq    1296(%rsp), %r12
        leaq    5616(%rsp), %r13
        leaq    5472(%rsp), %r14
        CFI_CALL(Lp521_jscalarmulbase_column)
        leaq    1296(%rsp), %rbp
        leaq    864(%rsp), %r12
        leaq    5472(%rsp), %r13
        leaq    5328(%rsp), %r14
        CFI_CALL(Lp521_jscalarmulbase_column)
        leaq    864(%rsp), %rbp
        leaq    432(%rsp), %r12
        leaq    5328(%rsp), %r13
        leaq    5184(%rsp), %r14
        CFI_CALL(Lp521_jscalarmulbase_column)
        leaq    432(%rsp), %rbp
        leaq    0(%rsp), %r12
        leaq    5184(%rsp), %r13
        leaq    5040(%rsp), %r14
        CFI_CALL(Lp521_jscalarmulbase_column)

// The second batch of lookups: columns 0..7

        leaq    (%r15), %rsi
        leaq    7616(%rsp), %rdx
        leaq    7696(%rsp), %rcx
        leaq    432(%rsp), %rdi
        leaq    84480(%r15), %rax
        CFI_CALL(Lp521_jscalarmulbase_pass128_8)
        leaq    16896(%r15), %rsi
        leaq    7632(%rsp), %rdx
        leaq    7712(%rsp), %rcx
        leaq    576(%rsp), %rdi
        leaq    84480(%r15), %rax
        CFI_CALL(Lp521_jscalarmulbase_pass128_8)
        leaq    33792(%r15), %rsi
        leaq    7648(%rsp), %rdx
        leaq    7728(%rsp), %rcx
        leaq    720(%rsp), %rdi
        leaq    84480(%r15), %rax
        CFI_CALL(Lp521_jscalarmulbase_pass128_8)
        vzeroupper

        leaq    0(%rsp), %rbp
        leaq    3456(%rsp), %r12
        leaq    5040(%rsp), %r13
        leaq    4896(%rsp), %r14
        CFI_CALL(Lp521_jscalarmulbase_column)
        leaq    3456(%rsp), %rbp
        leaq    3024(%rsp), %r12
        leaq    4896(%rsp), %r13
        leaq    4752(%rsp), %r14
        CFI_CALL(Lp521_jscalarmulbase_column)
        leaq    3024(%rsp), %rbp
        leaq    2592(%rsp), %r12
        leaq    4752(%rsp), %r13
        leaq    4608(%rsp), %r14
        CFI_CALL(Lp521_jscalarmulbase_column)
        leaq    2592(%rsp), %rbp
        leaq    2160(%rsp), %r12
        leaq    4608(%rsp), %r13
        leaq    4464(%rsp), %r14
        CFI_CALL(Lp521_jscalarmulbase_column)
        leaq    2160(%rsp), %rbp
        leaq    1728(%rsp), %r12
        leaq    4464(%rsp), %r13
        leaq    4320(%rsp), %r14
        CFI_CALL(Lp521_jscalarmulbase_column)
        leaq    1728(%rsp), %rbp
        leaq    1296(%rsp), %r12
        leaq    4320(%rsp), %r13
        leaq    4176(%rsp), %r14
        CFI_CALL(Lp521_jscalarmulbase_column)
        leaq    1296(%rsp), %rbp
        leaq    864(%rsp), %r12
        leaq    4176(%rsp), %r13
        leaq    4032(%rsp), %r14
        CFI_CALL(Lp521_jscalarmulbase_column)
        leaq    864(%rsp), %rbp
        leaq    432(%rsp), %r12
        leaq    4032(%rsp), %r13
        leaq    3888(%rsp), %r14
        CFI_CALL(Lp521_jscalarmulbase_column)
        leaq    432(%rsp), %rbp
        leaq    3888(%rsp), %r13
        CFI_CALL(Lp521_jscalarmulbase_column_last)

// The result: (X, Y, Z) with Y = -N / 2, negated if FOLDM

        movq    7744(%rsp), %rdi
        movq    7232(%rsp), %rax
        movq    %rax, (%rdi)
        movq    7240(%rsp), %rax
        movq    %rax, 8(%rdi)
        movq    7248(%rsp), %rax
        movq    %rax, 16(%rdi)
        movq    7256(%rsp), %rax
        movq    %rax, 24(%rdi)
        movq    7264(%rsp), %rax
        movq    %rax, 32(%rdi)
        movq    7272(%rsp), %rax
        movq    %rax, 40(%rdi)
        movq    7280(%rsp), %rax
        movq    %rax, 48(%rdi)
        movq    7288(%rsp), %rax
        movq    %rax, 56(%rdi)
        movq    7296(%rsp), %rax
        movq    %rax, 64(%rdi)
        movq    7376(%rsp), %rax
        movq    %rax, 144(%rdi)
        movq    7384(%rsp), %rax
        movq    %rax, 152(%rdi)
        movq    7392(%rsp), %rax
        movq    %rax, 160(%rdi)
        movq    7400(%rsp), %rax
        movq    %rax, 168(%rdi)
        movq    7408(%rsp), %rax
        movq    %rax, 176(%rdi)
        movq    7416(%rsp), %rax
        movq    %rax, 184(%rdi)
        movq    7424(%rsp), %rax
        movq    %rax, 192(%rdi)
        movq    7432(%rsp), %rax
        movq    %rax, 200(%rdi)
        movq    7440(%rsp), %rax
        movq    %rax, 208(%rdi)
        movq    7304(%rsp), %rax
        movq    7312(%rsp), %rdx
        movq    7320(%rsp), %r8
        movq    7328(%rsp), %r9
        movq    7336(%rsp), %r10
        movq    7344(%rsp), %r11
        movq    7352(%rsp), %rbx
        movq    7360(%rsp), %rbp
        movq    7368(%rsp), %r12
        movq    %rax, %rcx
        shlq    $8, %rcx
        andl    $0x100, %ecx
        shrdq   $1, %rdx, %rax
        shrdq   $1, %r8, %rdx
        shrdq   $1, %r9, %r8
        shrdq   $1, %r10, %r9
        shrdq   $1, %r11, %r10
        shrdq   $1, %rbx, %r11
        shrdq   $1, %rbp, %rbx
        shrdq   $1, %r12, %rbp
        shrq    $1, %r12
        orq     %rcx, %r12
        movq    %rax, %rcx
        orq     %rdx, %rcx
        orq     %r8, %rcx
        orq     %r9, %rcx
        orq     %r10, %rcx
        orq     %r11, %rcx
        orq     %rbx, %rcx
        orq     %rbp, %rcx
        orq     %r12, %rcx
        negq    %rcx
        sbbq    %rcx, %rcx
        movq    7752(%rsp), %rsi
        notq    %rsi
        andq    %rsi, %rcx
        xorq    %rcx, %rax
        movq    %rax, 72(%rdi)
        xorq    %rcx, %rdx
        movq    %rdx, 80(%rdi)
        xorq    %rcx, %r8
        movq    %r8, 88(%rdi)
        xorq    %rcx, %r9
        movq    %r9, 96(%rdi)
        xorq    %rcx, %r10
        movq    %r10, 104(%rdi)
        xorq    %rcx, %r11
        movq    %r11, 112(%rdi)
        xorq    %rcx, %rbx
        movq    %rbx, 120(%rdi)
        xorq    %rcx, %rbp
        movq    %rbp, 128(%rdi)
        andl    $0x1FF, %ecx
        xorq    %rcx, %r12
        movq    %r12, 136(%rdi)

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
S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p521_jscalarmulbase)
#endif

// ****************************************************************************
// The top column: %rbp = its four entries (negated), %r12 = the next column's.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_column_top)

Lp521_jscalarmulbase_column_top:
        CFI_START
        leaq    6216(%rsp), %rdi
        leaq    (%rbp), %rsi
        leaq    144(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6288(%rsp), %rdi
        leaq    288(%rbp), %rsi
        leaq    (%r13), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6360(%rsp), %rdi
        leaq    6216(%rsp), %rsi
        leaq    6288(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6432(%rsp), %rdi
        leaq    72(%rbp), %rsi
        leaq    216(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6504(%rsp), %rdi
        leaq    360(%rbp), %rsi
        leaq    72(%r13), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6576(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    6648(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        leaq    6288(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6288(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6216(%rsp), %rdi
        leaq    (%rbp), %rsi
        leaq    144(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6432(%rsp), %rdi
        leaq    288(%rbp), %rsi
        leaq    (%r13), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6504(%rsp), %rdi
        leaq    6576(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6216(%rsp), %rdi
        leaq    6576(%rsp), %rsi
        leaq    6432(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6432(%rsp), %rdi
        leaq    (%r12), %rsi
        leaq    144(%r12), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6720(%rsp), %rdi
        leaq    288(%r12), %rsi
        leaq    (%r14), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6792(%rsp), %rdi
        leaq    6576(%rsp), %rsi
        leaq    6360(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6576(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        leaq    6720(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6864(%rsp), %rdi
        leaq    6648(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    6936(%rsp), %rdi
        leaq    6288(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    7008(%rsp), %rdi
        leaq    6864(%rsp), %rsi
        leaq    6504(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6864(%rsp), %rdi
        leaq    6936(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6936(%rsp), %rdi
        leaq    72(%rbp), %rsi
        leaq    216(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    7080(%rsp), %rdi
        leaq    7008(%rsp), %rsi
        leaq    6504(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_dsub_p521)
        leaq    6504(%rsp), %rdi
        leaq    360(%rbp), %rsi
        leaq    72(%r13), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    7152(%rsp), %rdi
        leaq    6864(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_dsub_p521)
        leaq    6216(%rsp), %rdi
        leaq    6648(%rsp), %rsi
        leaq    7080(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6648(%rsp), %rdi
        leaq    6792(%rsp), %rsi
        leaq    6936(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6936(%rsp), %rdi
        leaq    6288(%rsp), %rsi
        leaq    7152(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6288(%rsp), %rdi
        leaq    6792(%rsp), %rsi
        leaq    6504(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6504(%rsp), %rdi
        leaq    7008(%rsp), %rsi
        leaq    6864(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6792(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6576(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    7080(%rsp), %rdi
        leaq    6216(%rsp), %rsi
        leaq    6648(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6216(%rsp), %rdi
        leaq    6936(%rsp), %rsi
        leaq    6288(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6288(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        leaq    6504(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6360(%rsp), %rdi
        leaq    6792(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    6504(%rsp), %rdi
        leaq    7080(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6648(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6576(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6504(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_quad_p521)
        leaq    6360(%rsp), %rdi
        leaq    7008(%rsp), %rsi
        leaq    6864(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6576(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6360(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6360(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6792(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6504(%rsp), %rdi
        leaq    6288(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_double_p521)
        leaq    7456(%rsp), %rdi
        leaq    6720(%rsp), %rsi
        leaq    6504(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6288(%rsp), %rdi
        leaq    6648(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    7240(%rsp), %rdi
        leaq    6288(%rsp), %rsi
        leaq    6576(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6288(%rsp), %rdi
        leaq    7080(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6216(%rsp), %rdi
        leaq    7240(%rsp), %rsi
        leaq    6576(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_dsub_p521)
        leaq    6576(%rsp), %rdi
        leaq    6648(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6216(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        leaq    6288(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    7528(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        leaq    6504(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    7384(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        leaq    7456(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    7312(%rsp), %rdi
        leaq    6576(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_column_top)

// ****************************************************************************
// A column: %rbp = its four entries, %r12 = the next column's.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_column)

Lp521_jscalarmulbase_column:
        CFI_START
        leaq    6216(%rsp), %rdi
        leaq    72(%rbp), %rsi
        leaq    216(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6288(%rsp), %rdi
        leaq    360(%rbp), %rsi
        leaq    72(%r13), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6360(%rsp), %rdi
        leaq    7384(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    6432(%rsp), %rdi
        leaq    6216(%rsp), %rsi
        leaq    7456(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6216(%rsp), %rdi
        leaq    6288(%rsp), %rsi
        leaq    7528(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6288(%rsp), %rdi
        leaq    (%rbp), %rsi
        leaq    144(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6504(%rsp), %rdi
        leaq    288(%rbp), %rsi
        leaq    (%r13), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6576(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        leaq    6288(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6288(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        leaq    6504(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6504(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        leaq    7384(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6360(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    6648(%rsp), %rdi
        leaq    6216(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    6720(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        leaq    6576(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6360(%rsp), %rdi
        leaq    6648(%rsp), %rsi
        leaq    6288(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6648(%rsp), %rdi
        leaq    72(%rbp), %rsi
        leaq    216(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6792(%rsp), %rdi
        leaq    6720(%rsp), %rsi
        leaq    6576(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_dsub_p521)
        leaq    6576(%rsp), %rdi
        leaq    360(%rbp), %rsi
        leaq    72(%r13), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6864(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        leaq    6288(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_dsub_p521)
        leaq    6288(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        leaq    6792(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6432(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6648(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6648(%rsp), %rdi
        leaq    6216(%rsp), %rsi
        leaq    6864(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6216(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6576(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6504(%rsp), %rdi
        leaq    6720(%rsp), %rsi
        leaq    7240(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6576(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        leaq    7240(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6792(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6576(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6864(%rsp), %rdi
        leaq    6288(%rsp), %rsi
        leaq    6432(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6288(%rsp), %rdi
        leaq    6648(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6216(%rsp), %rdi
        leaq    6792(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    6432(%rsp), %rdi
        leaq    6864(%rsp), %rsi
        leaq    7312(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6648(%rsp), %rdi
        leaq    6288(%rsp), %rsi
        leaq    7312(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6936(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        leaq    6576(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6432(%rsp), %rdi
        leaq    6648(%rsp), %rsi
        leaq    6504(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6504(%rsp), %rdi
        leaq    6216(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_quad_p521)
        leaq    6216(%rsp), %rdi
        leaq    6720(%rsp), %rsi
        leaq    7240(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6576(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        leaq    7240(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6360(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6216(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6576(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6576(%rsp), %rdi
        leaq    (%r12), %rsi
        leaq    144(%r12), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6648(%rsp), %rdi
        leaq    288(%r12), %rsi
        leaq    (%r14), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6720(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6792(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6504(%rsp), %rdi
        leaq    6576(%rsp), %rsi
        leaq    6648(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    7008(%rsp), %rdi
        leaq    6936(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    7080(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    7152(%rsp), %rdi
        leaq    7008(%rsp), %rsi
        leaq    6360(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    7008(%rsp), %rdi
        leaq    7080(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    7080(%rsp), %rdi
        leaq    6864(%rsp), %rsi
        leaq    7312(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6864(%rsp), %rdi
        leaq    7152(%rsp), %rsi
        leaq    6360(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_dsub_p521)
        leaq    6360(%rsp), %rdi
        leaq    6288(%rsp), %rsi
        leaq    7312(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6288(%rsp), %rdi
        leaq    7008(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_dsub_p521)
        leaq    6216(%rsp), %rdi
        leaq    6936(%rsp), %rsi
        leaq    6864(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6864(%rsp), %rdi
        leaq    6720(%rsp), %rsi
        leaq    7080(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6936(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        leaq    6288(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6288(%rsp), %rdi
        leaq    6720(%rsp), %rsi
        leaq    6360(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6360(%rsp), %rdi
        leaq    7152(%rsp), %rsi
        leaq    7008(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6432(%rsp), %rdi
        leaq    7384(%rsp), %rsi
        leaq    6792(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6720(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        leaq    6504(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6792(%rsp), %rdi
        leaq    6216(%rsp), %rsi
        leaq    6864(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6216(%rsp), %rdi
        leaq    6936(%rsp), %rsi
        leaq    6288(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6288(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        leaq    6360(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6360(%rsp), %rdi
        leaq    6720(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    6432(%rsp), %rdi
        leaq    6792(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6864(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        leaq    6504(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6432(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_quad_p521)
        leaq    6360(%rsp), %rdi
        leaq    7152(%rsp), %rsi
        leaq    7008(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6504(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        leaq    6360(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6360(%rsp), %rdi
        leaq    6288(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_quad_p521)
        leaq    6288(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        leaq    6720(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    7456(%rsp), %rdi
        leaq    6648(%rsp), %rsi
        leaq    6360(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6432(%rsp), %rdi
        leaq    6864(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    7240(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        leaq    6504(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6432(%rsp), %rdi
        leaq    6792(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6216(%rsp), %rdi
        leaq    7240(%rsp), %rsi
        leaq    6504(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_dsub_p521)
        leaq    6504(%rsp), %rdi
        leaq    6864(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6216(%rsp), %rdi
        leaq    6288(%rsp), %rsi
        leaq    6432(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    7528(%rsp), %rdi
        leaq    6576(%rsp), %rsi
        leaq    6360(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    7384(%rsp), %rdi
        leaq    6576(%rsp), %rsi
        leaq    7456(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    7312(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_column)

// ****************************************************************************
// The last column: %rbp = its four entries.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_column_last)

Lp521_jscalarmulbase_column_last:
        CFI_START
        leaq    6216(%rsp), %rdi
        leaq    72(%rbp), %rsi
        leaq    216(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6288(%rsp), %rdi
        leaq    360(%rbp), %rsi
        leaq    72(%r13), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6360(%rsp), %rdi
        leaq    7384(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    6432(%rsp), %rdi
        leaq    6216(%rsp), %rsi
        leaq    7456(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6216(%rsp), %rdi
        leaq    6288(%rsp), %rsi
        leaq    7528(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6288(%rsp), %rdi
        leaq    (%rbp), %rsi
        leaq    144(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6504(%rsp), %rdi
        leaq    288(%rbp), %rsi
        leaq    (%r13), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6576(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        leaq    6288(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6288(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        leaq    6504(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6504(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        leaq    7384(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6360(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    6648(%rsp), %rdi
        leaq    6216(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    6720(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        leaq    6576(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6360(%rsp), %rdi
        leaq    6648(%rsp), %rsi
        leaq    6288(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6648(%rsp), %rdi
        leaq    72(%rbp), %rsi
        leaq    216(%rbp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6792(%rsp), %rdi
        leaq    6720(%rsp), %rsi
        leaq    6576(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_dsub_p521)
        leaq    6576(%rsp), %rdi
        leaq    360(%rbp), %rsi
        leaq    72(%r13), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6864(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        leaq    6288(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_dsub_p521)
        leaq    6288(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        leaq    6792(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6432(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6648(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6648(%rsp), %rdi
        leaq    6216(%rsp), %rsi
        leaq    6864(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6216(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6576(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6504(%rsp), %rdi
        leaq    6720(%rsp), %rsi
        leaq    7240(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6576(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        leaq    7240(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6792(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6576(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6864(%rsp), %rdi
        leaq    6288(%rsp), %rsi
        leaq    6432(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6288(%rsp), %rdi
        leaq    6648(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6216(%rsp), %rdi
        leaq    6792(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    6432(%rsp), %rdi
        leaq    6864(%rsp), %rsi
        leaq    7312(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6648(%rsp), %rdi
        leaq    6288(%rsp), %rsi
        leaq    7312(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6936(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        leaq    6576(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6432(%rsp), %rdi
        leaq    6648(%rsp), %rsi
        leaq    6504(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6504(%rsp), %rdi
        leaq    6216(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_quad_p521)
        leaq    6216(%rsp), %rdi
        leaq    6720(%rsp), %rsi
        leaq    7240(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6576(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        leaq    7240(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6360(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6216(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6576(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6576(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6792(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6504(%rsp), %rdi
        leaq    6936(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    6648(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    6720(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6360(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6504(%rsp), %rdi
        leaq    6648(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6648(%rsp), %rdi
        leaq    6864(%rsp), %rsi
        leaq    7312(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6864(%rsp), %rdi
        leaq    6720(%rsp), %rsi
        leaq    6360(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_dsub_p521)
        leaq    6360(%rsp), %rdi
        leaq    6288(%rsp), %rsi
        leaq    7312(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6288(%rsp), %rdi
        leaq    6504(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_dsub_p521)
        leaq    6216(%rsp), %rdi
        leaq    6936(%rsp), %rsi
        leaq    6864(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6864(%rsp), %rdi
        leaq    6576(%rsp), %rsi
        leaq    6648(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6648(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        leaq    6288(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6288(%rsp), %rdi
        leaq    6576(%rsp), %rsi
        leaq    6360(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6360(%rsp), %rdi
        leaq    6720(%rsp), %rsi
        leaq    6504(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6432(%rsp), %rdi
        leaq    6360(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    6576(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_quad_p521)
        leaq    6432(%rsp), %rdi
        leaq    6720(%rsp), %rsi
        leaq    6504(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6504(%rsp), %rdi
        leaq    6576(%rsp), %rsi
        leaq    6432(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6432(%rsp), %rdi
        leaq    6216(%rsp), %rsi
        leaq    6864(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6216(%rsp), %rdi
        leaq    6648(%rsp), %rsi
        leaq    6288(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6288(%rsp), %rdi
        leaq    7384(%rsp), %rsi
        leaq    6792(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6648(%rsp), %rdi
        leaq    6576(%rsp), %rsi
        leaq    6360(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6576(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6720(%rsp), %rdi
        leaq    6576(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_bignum_sqr_p521)
        leaq    7240(%rsp), %rdi
        leaq    6720(%rsp), %rsi
        leaq    6504(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_sub_p521)
        leaq    6720(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        leaq    6216(%rsp), %rdi
        leaq    7240(%rsp), %rsi
        leaq    6504(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_dsub_p521)
        leaq    6432(%rsp), %rdi
        leaq    6288(%rsp), %rsi
        leaq    6360(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6288(%rsp), %rdi
        leaq    6576(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    6216(%rsp), %rdi
        leaq    6648(%rsp), %rsi
        leaq    6720(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_mul_p521)
        leaq    7384(%rsp), %rdi
        leaq    6432(%rsp), %rsi
        CFI_CALL(Lp521_jscalarmulbase_quad_p521)
        leaq    7312(%rsp), %rdi
        leaq    6288(%rsp), %rsi
        leaq    6216(%rsp), %rdx
        CFI_CALL(Lp521_jscalarmulbase_bignum_add_p521)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_column_last)

// ****************************************************************************
// Byte-plane pass over a table of 128 entries for 8 lookups (lanes 432 bytes
// apart).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_pass128_8)

Lp521_jscalarmulbase_pass128_8:
        CFI_START
// The control vectors for the groups g of 16 entries: in lane c,
// (ctl[c] XOR 16 * g) + 0x70, whose bit 7 is clear iff entry ctl[c] is in
// group g (for 256 entries the top bit of ctl[c] selects the half). Groups
// 0..7 in %ymm8-ymm15, groups 8..15 at CTLV.
        vmovdqu (%rdx), %xmm0
        vinserti128 $1, %xmm0, %ymm0, %ymm0
        vpxor   224(%rax), %ymm0, %ymm15
        vpaddb  256(%rax), %ymm15, %ymm15
        vpxor   192(%rax), %ymm0, %ymm14
        vpaddb  256(%rax), %ymm14, %ymm14
        vpxor   160(%rax), %ymm0, %ymm13
        vpaddb  256(%rax), %ymm13, %ymm13
        vpxor   128(%rax), %ymm0, %ymm12
        vpaddb  256(%rax), %ymm12, %ymm12
        vpxor   96(%rax), %ymm0, %ymm11
        vpaddb  256(%rax), %ymm11, %ymm11
        vpxor   64(%rax), %ymm0, %ymm10
        vpaddb  256(%rax), %ymm10, %ymm10
        vpxor   32(%rax), %ymm0, %ymm9
        vpaddb  256(%rax), %ymm9, %ymm9
        vpxor   (%rax), %ymm0, %ymm8
        vpaddb  256(%rax), %ymm8, %ymm8
// Masks: %ymm6 = [0 | neg] (y bytes), %xmm4 = neg, %xmm5 = neg AND 1 (y byte 65,
// bit 520); %ymm7 = 0
        vpxor   %ymm7, %ymm7, %ymm7
        vmovdqu (%rcx), %xmm4
        vinserti128 $1, %xmm4, %ymm7, %ymm6
        vpand   352(%rax), %xmm4, %xmm5
// Words 8 of x and of y: planes 64, 65 of x and of y into rows 0, 1, 8, 9 of
// PB (16 bytes each), the other rows 0, then transposed: the 16 bytes of lane
// c are words 8 of x and y, stored at entry + 64 and entry + 128 (words 9 and
// 16 of the entry are overwritten below).
        vmovdqu %xmm7, 6760(%rsp)
        vmovdqu %xmm7, 6776(%rsp)
        vmovdqu %xmm7, 6792(%rsp)
        vmovdqu %xmm7, 6808(%rsp)
        vmovdqu %xmm7, 6824(%rsp)
        vmovdqu %xmm7, 6840(%rsp)
        vmovdqu %xmm7, 6888(%rsp)
        vmovdqu %xmm7, 6904(%rsp)
        vmovdqu %xmm7, 6920(%rsp)
        vmovdqu %xmm7, 6936(%rsp)
        vmovdqu %xmm7, 6952(%rsp)
        vmovdqu %xmm7, 6968(%rsp)
        vmovdqu (%rsi), %xmm0
        vpshufb %xmm8, %xmm0, %xmm0
        vmovdqa %xmm0, %xmm2
        vmovdqu 16(%rsi), %xmm1
        vpshufb %xmm9, %xmm1, %xmm1
        vmovdqa %xmm1, %xmm3
        vmovdqu 32(%rsi), %xmm0
        vpshufb %xmm10, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 48(%rsi), %xmm1
        vpshufb %xmm11, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 64(%rsi), %xmm0
        vpshufb %xmm12, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 80(%rsi), %xmm1
        vpshufb %xmm13, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 96(%rsi), %xmm0
        vpshufb %xmm14, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 112(%rsi), %xmm1
        vpshufb %xmm15, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vpor    %xmm3, %xmm2, %xmm2
        vmovdqu %xmm2, 6728(%rsp)
        vmovdqu 128(%rsi), %xmm0
        vpshufb %xmm8, %xmm0, %xmm0
        vmovdqa %xmm0, %xmm2
        vmovdqu 144(%rsi), %xmm1
        vpshufb %xmm9, %xmm1, %xmm1
        vmovdqa %xmm1, %xmm3
        vmovdqu 160(%rsi), %xmm0
        vpshufb %xmm10, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 176(%rsi), %xmm1
        vpshufb %xmm11, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 192(%rsi), %xmm0
        vpshufb %xmm12, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 208(%rsi), %xmm1
        vpshufb %xmm13, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 224(%rsi), %xmm0
        vpshufb %xmm14, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 240(%rsi), %xmm1
        vpshufb %xmm15, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vpor    %xmm3, %xmm2, %xmm2
        vmovdqu %xmm2, 6744(%rsp)
        vmovdqu 256(%rsi), %xmm0
        vpshufb %xmm8, %xmm0, %xmm0
        vmovdqa %xmm0, %xmm2
        vmovdqu 272(%rsi), %xmm1
        vpshufb %xmm9, %xmm1, %xmm1
        vmovdqa %xmm1, %xmm3
        vmovdqu 288(%rsi), %xmm0
        vpshufb %xmm10, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 304(%rsi), %xmm1
        vpshufb %xmm11, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 320(%rsi), %xmm0
        vpshufb %xmm12, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 336(%rsi), %xmm1
        vpshufb %xmm13, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 352(%rsi), %xmm0
        vpshufb %xmm14, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 368(%rsi), %xmm1
        vpshufb %xmm15, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vpor    %xmm3, %xmm2, %xmm2
        vpxor   %xmm4, %xmm2, %xmm2
        vmovdqu %xmm2, 6856(%rsp)
        vmovdqu 384(%rsi), %xmm0
        vpshufb %xmm8, %xmm0, %xmm0
        vmovdqa %xmm0, %xmm2
        vmovdqu 400(%rsi), %xmm1
        vpshufb %xmm9, %xmm1, %xmm1
        vmovdqa %xmm1, %xmm3
        vmovdqu 416(%rsi), %xmm0
        vpshufb %xmm10, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 432(%rsi), %xmm1
        vpshufb %xmm11, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 448(%rsi), %xmm0
        vpshufb %xmm12, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 464(%rsi), %xmm1
        vpshufb %xmm13, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 480(%rsi), %xmm0
        vpshufb %xmm14, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 496(%rsi), %xmm1
        vpshufb %xmm15, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vpor    %xmm3, %xmm2, %xmm2
        vpxor   %xmm5, %xmm2, %xmm2
        vmovdqu %xmm2, 6872(%rsp)
        vmovdqu 6728(%rsp), %xmm0
        vmovdqu 6728+16(%rsp), %xmm1
        vmovdqu 6728+32(%rsp), %xmm2
        vmovdqu 6728+48(%rsp), %xmm3
        vpshufd $0xb1, %xmm1, %xmm4
        vpshufd $0xb1, %xmm0, %xmm5
        vpblendd $0xaa, %xmm4, %xmm0, %xmm0
        vpblendd $0xaa, %xmm1, %xmm5, %xmm1
        vpshufd $0xb1, %xmm3, %xmm4
        vpshufd $0xb1, %xmm2, %xmm5
        vpblendd $0xaa, %xmm4, %xmm2, %xmm2
        vpblendd $0xaa, %xmm3, %xmm5, %xmm3
        vpunpcklqdq %xmm2, %xmm0, %xmm4
        vpunpckhqdq %xmm2, %xmm0, %xmm2
        vpunpcklqdq %xmm3, %xmm1, %xmm5
        vpunpckhqdq %xmm3, %xmm1, %xmm3
        vmovdqa %xmm4, %xmm0
        vmovdqa %xmm5, %xmm1
        vpshufb 384(%rax), %xmm0, %xmm0
        vmovdqu %xmm0, 6728(%rsp)
        vpshufb 384(%rax), %xmm1, %xmm1
        vmovdqu %xmm1, 6728+16(%rsp)
        vmovdqu 6728+64(%rsp), %xmm0
        vmovdqu 6728+80(%rsp), %xmm1
        vmovdqu 6728+96(%rsp), %xmm2
        vmovdqu 6728+112(%rsp), %xmm3
        vpshufd $0xb1, %xmm1, %xmm4
        vpshufd $0xb1, %xmm0, %xmm5
        vpblendd $0xaa, %xmm4, %xmm0, %xmm0
        vpblendd $0xaa, %xmm1, %xmm5, %xmm1
        vpshufd $0xb1, %xmm3, %xmm4
        vpshufd $0xb1, %xmm2, %xmm5
        vpblendd $0xaa, %xmm4, %xmm2, %xmm2
        vpblendd $0xaa, %xmm3, %xmm5, %xmm3
        vpunpcklqdq %xmm2, %xmm0, %xmm4
        vpunpckhqdq %xmm2, %xmm0, %xmm2
        vpunpcklqdq %xmm3, %xmm1, %xmm5
        vpunpckhqdq %xmm3, %xmm1, %xmm3
        vmovdqa %xmm4, %xmm0
        vmovdqa %xmm5, %xmm1
        vpshufb 384(%rax), %xmm0, %xmm0
        vmovdqu %xmm0, 6728+64(%rsp)
        vpshufb 384(%rax), %xmm1, %xmm1
        vmovdqu %xmm1, 6728+80(%rsp)
        vmovdqu 6728+128(%rsp), %xmm0
        vmovdqu 6728+144(%rsp), %xmm1
        vmovdqu 6728+160(%rsp), %xmm2
        vmovdqu 6728+176(%rsp), %xmm3
        vpshufd $0xb1, %xmm1, %xmm4
        vpshufd $0xb1, %xmm0, %xmm5
        vpblendd $0xaa, %xmm4, %xmm0, %xmm0
        vpblendd $0xaa, %xmm1, %xmm5, %xmm1
        vpshufd $0xb1, %xmm3, %xmm4
        vpshufd $0xb1, %xmm2, %xmm5
        vpblendd $0xaa, %xmm4, %xmm2, %xmm2
        vpblendd $0xaa, %xmm3, %xmm5, %xmm3
        vpunpcklqdq %xmm2, %xmm0, %xmm4
        vpunpckhqdq %xmm2, %xmm0, %xmm2
        vpunpcklqdq %xmm3, %xmm1, %xmm5
        vpunpckhqdq %xmm3, %xmm1, %xmm3
        vmovdqa %xmm4, %xmm0
        vmovdqa %xmm5, %xmm1
        vpshufb 384(%rax), %xmm0, %xmm0
        vmovdqu %xmm0, 6728+128(%rsp)
        vpshufb 384(%rax), %xmm1, %xmm1
        vmovdqu %xmm1, 6728+144(%rsp)
        vmovdqu 6728+192(%rsp), %xmm0
        vmovdqu 6728+208(%rsp), %xmm1
        vmovdqu 6728+224(%rsp), %xmm2
        vmovdqu 6728+240(%rsp), %xmm3
        vpshufd $0xb1, %xmm1, %xmm4
        vpshufd $0xb1, %xmm0, %xmm5
        vpblendd $0xaa, %xmm4, %xmm0, %xmm0
        vpblendd $0xaa, %xmm1, %xmm5, %xmm1
        vpshufd $0xb1, %xmm3, %xmm4
        vpshufd $0xb1, %xmm2, %xmm5
        vpblendd $0xaa, %xmm4, %xmm2, %xmm2
        vpblendd $0xaa, %xmm3, %xmm5, %xmm3
        vpunpcklqdq %xmm2, %xmm0, %xmm4
        vpunpckhqdq %xmm2, %xmm0, %xmm2
        vpunpcklqdq %xmm3, %xmm1, %xmm5
        vpunpckhqdq %xmm3, %xmm1, %xmm3
        vmovdqa %xmm4, %xmm0
        vmovdqa %xmm5, %xmm1
        vpshufb 384(%rax), %xmm0, %xmm0
        vmovdqu %xmm0, 6728+192(%rsp)
        vpshufb 384(%rax), %xmm1, %xmm1
        vmovdqu %xmm1, 6728+208(%rsp)
        vmovdqu 6728(%rsp), %xmm0
        vmovdqu 6728+64(%rsp), %xmm1
        vmovdqu 6728+128(%rsp), %xmm2
        vmovdqu 6728+192(%rsp), %xmm3
        vpshufd $0xb1, %xmm1, %xmm4
        vpshufd $0xb1, %xmm0, %xmm5
        vpblendd $0xaa, %xmm4, %xmm0, %xmm0
        vpblendd $0xaa, %xmm1, %xmm5, %xmm1
        vpshufd $0xb1, %xmm3, %xmm4
        vpshufd $0xb1, %xmm2, %xmm5
        vpblendd $0xaa, %xmm4, %xmm2, %xmm2
        vpblendd $0xaa, %xmm3, %xmm5, %xmm3
        vpunpcklqdq %xmm2, %xmm0, %xmm4
        vpunpckhqdq %xmm2, %xmm0, %xmm2
        vpunpcklqdq %xmm3, %xmm1, %xmm5
        vpunpckhqdq %xmm3, %xmm1, %xmm3
        vmovdqa %xmm4, %xmm0
        vmovdqa %xmm5, %xmm1
        vmovdqu %xmm0, 64(%rdi)
        vmovdqu %xmm0, 128(%rdi)
        vmovdqu %xmm1, 496(%rdi)
        vmovdqu %xmm1, 560(%rdi)
        vmovdqu %xmm2, 928(%rdi)
        vmovdqu %xmm2, 992(%rdi)
        vmovdqu %xmm3, 1360(%rdi)
        vmovdqu %xmm3, 1424(%rdi)
        vmovdqu 6728+16(%rsp), %xmm0
        vmovdqu 6728+80(%rsp), %xmm1
        vmovdqu 6728+144(%rsp), %xmm2
        vmovdqu 6728+208(%rsp), %xmm3
        vpshufd $0xb1, %xmm1, %xmm4
        vpshufd $0xb1, %xmm0, %xmm5
        vpblendd $0xaa, %xmm4, %xmm0, %xmm0
        vpblendd $0xaa, %xmm1, %xmm5, %xmm1
        vpshufd $0xb1, %xmm3, %xmm4
        vpshufd $0xb1, %xmm2, %xmm5
        vpblendd $0xaa, %xmm4, %xmm2, %xmm2
        vpblendd $0xaa, %xmm3, %xmm5, %xmm3
        vpunpcklqdq %xmm2, %xmm0, %xmm4
        vpunpckhqdq %xmm2, %xmm0, %xmm2
        vpunpcklqdq %xmm3, %xmm1, %xmm5
        vpunpckhqdq %xmm3, %xmm1, %xmm3
        vmovdqa %xmm4, %xmm0
        vmovdqa %xmm5, %xmm1
        vmovdqu %xmm0, 1792(%rdi)
        vmovdqu %xmm0, 1856(%rdi)
        vmovdqu %xmm1, 2224(%rdi)
        vmovdqu %xmm1, 2288(%rdi)
        vmovdqu %xmm2, 2656(%rdi)
        vmovdqu %xmm2, 2720(%rdi)
        vmovdqu %xmm3, 3088(%rdi)
        vmovdqu %xmm3, 3152(%rdi)
// Words 0..7 of x and y in four blocks of 16 byte planes (k = %r11 / 16, %rdi
// advanced by 16 per block): rows u of PB = planes 16 k + u of x | of y, then
// transposed: lane c gets bytes 16 k .. 16 k + 15 of x and of y.
        addq    $512, %rsi
        xorl    %r11d, %r11d
Lp521_jscalarmulbase_pass128_8_block:
        leaq    6728(%rsp), %r9
        movl    $16, %ecx
Lp521_jscalarmulbase_pass128_8_row:
        vmovdqu (%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm0
        vmovdqa %ymm0, %ymm2
        vmovdqu 32(%rsi), %ymm1
        vpshufb %ymm9, %ymm1, %ymm1
        vmovdqa %ymm1, %ymm3
        vmovdqu 64(%rsi), %ymm0
        vpshufb %ymm10, %ymm0, %ymm0
        vpor    %ymm0, %ymm2, %ymm2
        vmovdqu 96(%rsi), %ymm1
        vpshufb %ymm11, %ymm1, %ymm1
        vpor    %ymm1, %ymm3, %ymm3
        vmovdqu 128(%rsi), %ymm0
        vpshufb %ymm12, %ymm0, %ymm0
        vpor    %ymm0, %ymm2, %ymm2
        vmovdqu 160(%rsi), %ymm1
        vpshufb %ymm13, %ymm1, %ymm1
        vpor    %ymm1, %ymm3, %ymm3
        vmovdqu 192(%rsi), %ymm0
        vpshufb %ymm14, %ymm0, %ymm0
        vpor    %ymm0, %ymm2, %ymm2
        vmovdqu 224(%rsi), %ymm1
        vpshufb %ymm15, %ymm1, %ymm1
        vpor    %ymm1, %ymm3, %ymm3
        vpor    %ymm3, %ymm2, %ymm2
        vpxor   %ymm6, %ymm2, %ymm2
        vmovdqu %ymm2, (%r9)
        addq    $256, %rsi
        addq    $32, %r9
        subl    $1, %ecx
        jnz     Lp521_jscalarmulbase_pass128_8_row
        vmovdqu 6728(%rsp), %ymm0
        vmovdqu 6728+32(%rsp), %ymm1
        vmovdqu 6728+64(%rsp), %ymm2
        vmovdqu 6728+96(%rsp), %ymm3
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
        vpshufb 384(%rax), %ymm0, %ymm0
        vmovdqu %ymm0, 6728(%rsp)
        vpshufb 384(%rax), %ymm1, %ymm1
        vmovdqu %ymm1, 6728+32(%rsp)
        vmovdqu 6728+128(%rsp), %ymm0
        vmovdqu 6728+160(%rsp), %ymm1
        vmovdqu 6728+192(%rsp), %ymm2
        vmovdqu 6728+224(%rsp), %ymm3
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
        vpshufb 384(%rax), %ymm0, %ymm0
        vmovdqu %ymm0, 6728+128(%rsp)
        vpshufb 384(%rax), %ymm1, %ymm1
        vmovdqu %ymm1, 6728+160(%rsp)
        vmovdqu 6728+256(%rsp), %ymm0
        vmovdqu 6728+288(%rsp), %ymm1
        vmovdqu 6728+320(%rsp), %ymm2
        vmovdqu 6728+352(%rsp), %ymm3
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
        vpshufb 384(%rax), %ymm0, %ymm0
        vmovdqu %ymm0, 6728+256(%rsp)
        vpshufb 384(%rax), %ymm1, %ymm1
        vmovdqu %ymm1, 6728+288(%rsp)
        vmovdqu 6728+384(%rsp), %ymm0
        vmovdqu 6728+416(%rsp), %ymm1
        vmovdqu 6728+448(%rsp), %ymm2
        vmovdqu 6728+480(%rsp), %ymm3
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
        vpshufb 384(%rax), %ymm0, %ymm0
        vmovdqu %ymm0, 6728+384(%rsp)
        vpshufb 384(%rax), %ymm1, %ymm1
        vmovdqu %ymm1, 6728+416(%rsp)
        vmovdqu 6728(%rsp), %ymm0
        vmovdqu 6728+128(%rsp), %ymm1
        vmovdqu 6728+256(%rsp), %ymm2
        vmovdqu 6728+384(%rsp), %ymm3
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
        vextracti128 $1, %ymm0, 72(%rdi)
        vmovdqu %xmm1, 432(%rdi)
        vextracti128 $1, %ymm1, 504(%rdi)
        vmovdqu %xmm2, 864(%rdi)
        vextracti128 $1, %ymm2, 936(%rdi)
        vmovdqu %xmm3, 1296(%rdi)
        vextracti128 $1, %ymm3, 1368(%rdi)
        vmovdqu 6728+32(%rsp), %ymm0
        vmovdqu 6728+160(%rsp), %ymm1
        vmovdqu 6728+288(%rsp), %ymm2
        vmovdqu 6728+416(%rsp), %ymm3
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
        vmovdqu %xmm0, 1728(%rdi)
        vextracti128 $1, %ymm0, 1800(%rdi)
        vmovdqu %xmm1, 2160(%rdi)
        vextracti128 $1, %ymm1, 2232(%rdi)
        vmovdqu %xmm2, 2592(%rdi)
        vextracti128 $1, %ymm2, 2664(%rdi)
        vmovdqu %xmm3, 3024(%rdi)
        vextracti128 $1, %ymm3, 3096(%rdi)
        addq    $16, %rdi
        addl    $16, %r11d
        cmpl    $64, %r11d
        jne     Lp521_jscalarmulbase_pass128_8_block
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_pass128_8)

// ****************************************************************************
// Byte-plane pass over a table of 256 entries for 16 lookups (lanes 144 bytes
// apart).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_pass256_16)

Lp521_jscalarmulbase_pass256_16:
        CFI_START
// The control vectors for the groups g of 16 entries: in lane c,
// (ctl[c] XOR 16 * g) + 0x70, whose bit 7 is clear iff entry ctl[c] is in
// group g (for 256 entries the top bit of ctl[c] selects the half). Groups
// 0..7 in %ymm8-ymm15, groups 8..15 at CTLV.
        vmovdqu (%rdx), %xmm0
        vinserti128 $1, %xmm0, %ymm0, %ymm0
        vpand   320(%rax), %ymm0, %ymm1
        vpxor   320(%rax), %ymm1, %ymm2
        vpand   288(%rax), %ymm0, %ymm0
        vpxor   (%rax), %ymm0, %ymm3
        vpaddb  256(%rax), %ymm3, %ymm3
        vpor    %ymm2, %ymm3, %ymm3
        vmovdqu %ymm3, 6216(%rsp)
        vpxor   32(%rax), %ymm0, %ymm3
        vpaddb  256(%rax), %ymm3, %ymm3
        vpor    %ymm2, %ymm3, %ymm3
        vmovdqu %ymm3, 6248(%rsp)
        vpxor   64(%rax), %ymm0, %ymm3
        vpaddb  256(%rax), %ymm3, %ymm3
        vpor    %ymm2, %ymm3, %ymm3
        vmovdqu %ymm3, 6280(%rsp)
        vpxor   96(%rax), %ymm0, %ymm3
        vpaddb  256(%rax), %ymm3, %ymm3
        vpor    %ymm2, %ymm3, %ymm3
        vmovdqu %ymm3, 6312(%rsp)
        vpxor   128(%rax), %ymm0, %ymm3
        vpaddb  256(%rax), %ymm3, %ymm3
        vpor    %ymm2, %ymm3, %ymm3
        vmovdqu %ymm3, 6344(%rsp)
        vpxor   160(%rax), %ymm0, %ymm3
        vpaddb  256(%rax), %ymm3, %ymm3
        vpor    %ymm2, %ymm3, %ymm3
        vmovdqu %ymm3, 6376(%rsp)
        vpxor   192(%rax), %ymm0, %ymm3
        vpaddb  256(%rax), %ymm3, %ymm3
        vpor    %ymm2, %ymm3, %ymm3
        vmovdqu %ymm3, 6408(%rsp)
        vpxor   224(%rax), %ymm0, %ymm3
        vpaddb  256(%rax), %ymm3, %ymm3
        vpor    %ymm2, %ymm3, %ymm3
        vmovdqu %ymm3, 6440(%rsp)
        vpxor   224(%rax), %ymm0, %ymm15
        vpaddb  256(%rax), %ymm15, %ymm15
        vpor    %ymm1, %ymm15, %ymm15
        vpxor   192(%rax), %ymm0, %ymm14
        vpaddb  256(%rax), %ymm14, %ymm14
        vpor    %ymm1, %ymm14, %ymm14
        vpxor   160(%rax), %ymm0, %ymm13
        vpaddb  256(%rax), %ymm13, %ymm13
        vpor    %ymm1, %ymm13, %ymm13
        vpxor   128(%rax), %ymm0, %ymm12
        vpaddb  256(%rax), %ymm12, %ymm12
        vpor    %ymm1, %ymm12, %ymm12
        vpxor   96(%rax), %ymm0, %ymm11
        vpaddb  256(%rax), %ymm11, %ymm11
        vpor    %ymm1, %ymm11, %ymm11
        vpxor   64(%rax), %ymm0, %ymm10
        vpaddb  256(%rax), %ymm10, %ymm10
        vpor    %ymm1, %ymm10, %ymm10
        vpxor   32(%rax), %ymm0, %ymm9
        vpaddb  256(%rax), %ymm9, %ymm9
        vpor    %ymm1, %ymm9, %ymm9
        vpxor   (%rax), %ymm0, %ymm8
        vpaddb  256(%rax), %ymm8, %ymm8
        vpor    %ymm1, %ymm8, %ymm8
// Masks: %ymm6 = [0 | neg] (y bytes), %xmm4 = neg, %xmm5 = neg AND 1 (y byte 65,
// bit 520); %ymm7 = 0
        vpxor   %ymm7, %ymm7, %ymm7
        vmovdqu (%rcx), %xmm4
        vinserti128 $1, %xmm4, %ymm7, %ymm6
        vpand   352(%rax), %xmm4, %xmm5
// Words 8 of x and of y: planes 64, 65 of x and of y into rows 0, 1, 8, 9 of
// PB (16 bytes each), the other rows 0, then transposed: the 16 bytes of lane
// c are words 8 of x and y, stored at entry + 64 and entry + 128 (words 9 and
// 16 of the entry are overwritten below).
        vmovdqu %xmm7, 6760(%rsp)
        vmovdqu %xmm7, 6776(%rsp)
        vmovdqu %xmm7, 6792(%rsp)
        vmovdqu %xmm7, 6808(%rsp)
        vmovdqu %xmm7, 6824(%rsp)
        vmovdqu %xmm7, 6840(%rsp)
        vmovdqu %xmm7, 6888(%rsp)
        vmovdqu %xmm7, 6904(%rsp)
        vmovdqu %xmm7, 6920(%rsp)
        vmovdqu %xmm7, 6936(%rsp)
        vmovdqu %xmm7, 6952(%rsp)
        vmovdqu %xmm7, 6968(%rsp)
        vmovdqu (%rsi), %xmm0
        vpshufb %xmm8, %xmm0, %xmm0
        vmovdqa %xmm0, %xmm2
        vmovdqu 16(%rsi), %xmm1
        vpshufb %xmm9, %xmm1, %xmm1
        vmovdqa %xmm1, %xmm3
        vmovdqu 32(%rsi), %xmm0
        vpshufb %xmm10, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 48(%rsi), %xmm1
        vpshufb %xmm11, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 64(%rsi), %xmm0
        vpshufb %xmm12, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 80(%rsi), %xmm1
        vpshufb %xmm13, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 96(%rsi), %xmm0
        vpshufb %xmm14, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 112(%rsi), %xmm1
        vpshufb %xmm15, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 128(%rsi), %xmm0
        vpshufb 6216(%rsp), %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 144(%rsi), %xmm1
        vpshufb 6248(%rsp), %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 160(%rsi), %xmm0
        vpshufb 6280(%rsp), %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 176(%rsi), %xmm1
        vpshufb 6312(%rsp), %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 192(%rsi), %xmm0
        vpshufb 6344(%rsp), %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 208(%rsi), %xmm1
        vpshufb 6376(%rsp), %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 224(%rsi), %xmm0
        vpshufb 6408(%rsp), %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 240(%rsi), %xmm1
        vpshufb 6440(%rsp), %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vpor    %xmm3, %xmm2, %xmm2
        vmovdqu %xmm2, 6728(%rsp)
        vmovdqu 256(%rsi), %xmm0
        vpshufb %xmm8, %xmm0, %xmm0
        vmovdqa %xmm0, %xmm2
        vmovdqu 272(%rsi), %xmm1
        vpshufb %xmm9, %xmm1, %xmm1
        vmovdqa %xmm1, %xmm3
        vmovdqu 288(%rsi), %xmm0
        vpshufb %xmm10, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 304(%rsi), %xmm1
        vpshufb %xmm11, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 320(%rsi), %xmm0
        vpshufb %xmm12, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 336(%rsi), %xmm1
        vpshufb %xmm13, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 352(%rsi), %xmm0
        vpshufb %xmm14, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 368(%rsi), %xmm1
        vpshufb %xmm15, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 384(%rsi), %xmm0
        vpshufb 6216(%rsp), %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 400(%rsi), %xmm1
        vpshufb 6248(%rsp), %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 416(%rsi), %xmm0
        vpshufb 6280(%rsp), %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 432(%rsi), %xmm1
        vpshufb 6312(%rsp), %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 448(%rsi), %xmm0
        vpshufb 6344(%rsp), %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 464(%rsi), %xmm1
        vpshufb 6376(%rsp), %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 480(%rsi), %xmm0
        vpshufb 6408(%rsp), %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 496(%rsi), %xmm1
        vpshufb 6440(%rsp), %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vpor    %xmm3, %xmm2, %xmm2
        vmovdqu %xmm2, 6744(%rsp)
        vmovdqu 512(%rsi), %xmm0
        vpshufb %xmm8, %xmm0, %xmm0
        vmovdqa %xmm0, %xmm2
        vmovdqu 528(%rsi), %xmm1
        vpshufb %xmm9, %xmm1, %xmm1
        vmovdqa %xmm1, %xmm3
        vmovdqu 544(%rsi), %xmm0
        vpshufb %xmm10, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 560(%rsi), %xmm1
        vpshufb %xmm11, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 576(%rsi), %xmm0
        vpshufb %xmm12, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 592(%rsi), %xmm1
        vpshufb %xmm13, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 608(%rsi), %xmm0
        vpshufb %xmm14, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 624(%rsi), %xmm1
        vpshufb %xmm15, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 640(%rsi), %xmm0
        vpshufb 6216(%rsp), %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 656(%rsi), %xmm1
        vpshufb 6248(%rsp), %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 672(%rsi), %xmm0
        vpshufb 6280(%rsp), %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 688(%rsi), %xmm1
        vpshufb 6312(%rsp), %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 704(%rsi), %xmm0
        vpshufb 6344(%rsp), %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 720(%rsi), %xmm1
        vpshufb 6376(%rsp), %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 736(%rsi), %xmm0
        vpshufb 6408(%rsp), %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 752(%rsi), %xmm1
        vpshufb 6440(%rsp), %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vpor    %xmm3, %xmm2, %xmm2
        vpxor   %xmm4, %xmm2, %xmm2
        vmovdqu %xmm2, 6856(%rsp)
        vmovdqu 768(%rsi), %xmm0
        vpshufb %xmm8, %xmm0, %xmm0
        vmovdqa %xmm0, %xmm2
        vmovdqu 784(%rsi), %xmm1
        vpshufb %xmm9, %xmm1, %xmm1
        vmovdqa %xmm1, %xmm3
        vmovdqu 800(%rsi), %xmm0
        vpshufb %xmm10, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 816(%rsi), %xmm1
        vpshufb %xmm11, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 832(%rsi), %xmm0
        vpshufb %xmm12, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 848(%rsi), %xmm1
        vpshufb %xmm13, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 864(%rsi), %xmm0
        vpshufb %xmm14, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 880(%rsi), %xmm1
        vpshufb %xmm15, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 896(%rsi), %xmm0
        vpshufb 6216(%rsp), %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 912(%rsi), %xmm1
        vpshufb 6248(%rsp), %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 928(%rsi), %xmm0
        vpshufb 6280(%rsp), %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 944(%rsi), %xmm1
        vpshufb 6312(%rsp), %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 960(%rsi), %xmm0
        vpshufb 6344(%rsp), %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 976(%rsi), %xmm1
        vpshufb 6376(%rsp), %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 992(%rsi), %xmm0
        vpshufb 6408(%rsp), %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 1008(%rsi), %xmm1
        vpshufb 6440(%rsp), %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vpor    %xmm3, %xmm2, %xmm2
        vpxor   %xmm5, %xmm2, %xmm2
        vmovdqu %xmm2, 6872(%rsp)
        vmovdqu 6728(%rsp), %xmm0
        vmovdqu 6728+16(%rsp), %xmm1
        vmovdqu 6728+32(%rsp), %xmm2
        vmovdqu 6728+48(%rsp), %xmm3
        vpshufd $0xb1, %xmm1, %xmm4
        vpshufd $0xb1, %xmm0, %xmm5
        vpblendd $0xaa, %xmm4, %xmm0, %xmm0
        vpblendd $0xaa, %xmm1, %xmm5, %xmm1
        vpshufd $0xb1, %xmm3, %xmm4
        vpshufd $0xb1, %xmm2, %xmm5
        vpblendd $0xaa, %xmm4, %xmm2, %xmm2
        vpblendd $0xaa, %xmm3, %xmm5, %xmm3
        vpunpcklqdq %xmm2, %xmm0, %xmm4
        vpunpckhqdq %xmm2, %xmm0, %xmm2
        vpunpcklqdq %xmm3, %xmm1, %xmm5
        vpunpckhqdq %xmm3, %xmm1, %xmm3
        vmovdqa %xmm4, %xmm0
        vmovdqa %xmm5, %xmm1
        vpshufb 384(%rax), %xmm0, %xmm0
        vmovdqu %xmm0, 6728(%rsp)
        vpshufb 384(%rax), %xmm1, %xmm1
        vmovdqu %xmm1, 6728+16(%rsp)
        vpshufb 384(%rax), %xmm2, %xmm2
        vmovdqu %xmm2, 6728+32(%rsp)
        vpshufb 384(%rax), %xmm3, %xmm3
        vmovdqu %xmm3, 6728+48(%rsp)
        vmovdqu 6728+64(%rsp), %xmm0
        vmovdqu 6728+80(%rsp), %xmm1
        vmovdqu 6728+96(%rsp), %xmm2
        vmovdqu 6728+112(%rsp), %xmm3
        vpshufd $0xb1, %xmm1, %xmm4
        vpshufd $0xb1, %xmm0, %xmm5
        vpblendd $0xaa, %xmm4, %xmm0, %xmm0
        vpblendd $0xaa, %xmm1, %xmm5, %xmm1
        vpshufd $0xb1, %xmm3, %xmm4
        vpshufd $0xb1, %xmm2, %xmm5
        vpblendd $0xaa, %xmm4, %xmm2, %xmm2
        vpblendd $0xaa, %xmm3, %xmm5, %xmm3
        vpunpcklqdq %xmm2, %xmm0, %xmm4
        vpunpckhqdq %xmm2, %xmm0, %xmm2
        vpunpcklqdq %xmm3, %xmm1, %xmm5
        vpunpckhqdq %xmm3, %xmm1, %xmm3
        vmovdqa %xmm4, %xmm0
        vmovdqa %xmm5, %xmm1
        vpshufb 384(%rax), %xmm0, %xmm0
        vmovdqu %xmm0, 6728+64(%rsp)
        vpshufb 384(%rax), %xmm1, %xmm1
        vmovdqu %xmm1, 6728+80(%rsp)
        vpshufb 384(%rax), %xmm2, %xmm2
        vmovdqu %xmm2, 6728+96(%rsp)
        vpshufb 384(%rax), %xmm3, %xmm3
        vmovdqu %xmm3, 6728+112(%rsp)
        vmovdqu 6728+128(%rsp), %xmm0
        vmovdqu 6728+144(%rsp), %xmm1
        vmovdqu 6728+160(%rsp), %xmm2
        vmovdqu 6728+176(%rsp), %xmm3
        vpshufd $0xb1, %xmm1, %xmm4
        vpshufd $0xb1, %xmm0, %xmm5
        vpblendd $0xaa, %xmm4, %xmm0, %xmm0
        vpblendd $0xaa, %xmm1, %xmm5, %xmm1
        vpshufd $0xb1, %xmm3, %xmm4
        vpshufd $0xb1, %xmm2, %xmm5
        vpblendd $0xaa, %xmm4, %xmm2, %xmm2
        vpblendd $0xaa, %xmm3, %xmm5, %xmm3
        vpunpcklqdq %xmm2, %xmm0, %xmm4
        vpunpckhqdq %xmm2, %xmm0, %xmm2
        vpunpcklqdq %xmm3, %xmm1, %xmm5
        vpunpckhqdq %xmm3, %xmm1, %xmm3
        vmovdqa %xmm4, %xmm0
        vmovdqa %xmm5, %xmm1
        vpshufb 384(%rax), %xmm0, %xmm0
        vmovdqu %xmm0, 6728+128(%rsp)
        vpshufb 384(%rax), %xmm1, %xmm1
        vmovdqu %xmm1, 6728+144(%rsp)
        vpshufb 384(%rax), %xmm2, %xmm2
        vmovdqu %xmm2, 6728+160(%rsp)
        vpshufb 384(%rax), %xmm3, %xmm3
        vmovdqu %xmm3, 6728+176(%rsp)
        vmovdqu 6728+192(%rsp), %xmm0
        vmovdqu 6728+208(%rsp), %xmm1
        vmovdqu 6728+224(%rsp), %xmm2
        vmovdqu 6728+240(%rsp), %xmm3
        vpshufd $0xb1, %xmm1, %xmm4
        vpshufd $0xb1, %xmm0, %xmm5
        vpblendd $0xaa, %xmm4, %xmm0, %xmm0
        vpblendd $0xaa, %xmm1, %xmm5, %xmm1
        vpshufd $0xb1, %xmm3, %xmm4
        vpshufd $0xb1, %xmm2, %xmm5
        vpblendd $0xaa, %xmm4, %xmm2, %xmm2
        vpblendd $0xaa, %xmm3, %xmm5, %xmm3
        vpunpcklqdq %xmm2, %xmm0, %xmm4
        vpunpckhqdq %xmm2, %xmm0, %xmm2
        vpunpcklqdq %xmm3, %xmm1, %xmm5
        vpunpckhqdq %xmm3, %xmm1, %xmm3
        vmovdqa %xmm4, %xmm0
        vmovdqa %xmm5, %xmm1
        vpshufb 384(%rax), %xmm0, %xmm0
        vmovdqu %xmm0, 6728+192(%rsp)
        vpshufb 384(%rax), %xmm1, %xmm1
        vmovdqu %xmm1, 6728+208(%rsp)
        vpshufb 384(%rax), %xmm2, %xmm2
        vmovdqu %xmm2, 6728+224(%rsp)
        vpshufb 384(%rax), %xmm3, %xmm3
        vmovdqu %xmm3, 6728+240(%rsp)
        vmovdqu 6728(%rsp), %xmm0
        vmovdqu 6728+64(%rsp), %xmm1
        vmovdqu 6728+128(%rsp), %xmm2
        vmovdqu 6728+192(%rsp), %xmm3
        vpshufd $0xb1, %xmm1, %xmm4
        vpshufd $0xb1, %xmm0, %xmm5
        vpblendd $0xaa, %xmm4, %xmm0, %xmm0
        vpblendd $0xaa, %xmm1, %xmm5, %xmm1
        vpshufd $0xb1, %xmm3, %xmm4
        vpshufd $0xb1, %xmm2, %xmm5
        vpblendd $0xaa, %xmm4, %xmm2, %xmm2
        vpblendd $0xaa, %xmm3, %xmm5, %xmm3
        vpunpcklqdq %xmm2, %xmm0, %xmm4
        vpunpckhqdq %xmm2, %xmm0, %xmm2
        vpunpcklqdq %xmm3, %xmm1, %xmm5
        vpunpckhqdq %xmm3, %xmm1, %xmm3
        vmovdqa %xmm4, %xmm0
        vmovdqa %xmm5, %xmm1
        vmovdqu %xmm0, 64(%rdi)
        vmovdqu %xmm0, 128(%rdi)
        vmovdqu %xmm1, 208(%rdi)
        vmovdqu %xmm1, 272(%rdi)
        vmovdqu %xmm2, 352(%rdi)
        vmovdqu %xmm2, 416(%rdi)
        vmovdqu %xmm3, 496(%rdi)
        vmovdqu %xmm3, 560(%rdi)
        vmovdqu 6728+16(%rsp), %xmm0
        vmovdqu 6728+80(%rsp), %xmm1
        vmovdqu 6728+144(%rsp), %xmm2
        vmovdqu 6728+208(%rsp), %xmm3
        vpshufd $0xb1, %xmm1, %xmm4
        vpshufd $0xb1, %xmm0, %xmm5
        vpblendd $0xaa, %xmm4, %xmm0, %xmm0
        vpblendd $0xaa, %xmm1, %xmm5, %xmm1
        vpshufd $0xb1, %xmm3, %xmm4
        vpshufd $0xb1, %xmm2, %xmm5
        vpblendd $0xaa, %xmm4, %xmm2, %xmm2
        vpblendd $0xaa, %xmm3, %xmm5, %xmm3
        vpunpcklqdq %xmm2, %xmm0, %xmm4
        vpunpckhqdq %xmm2, %xmm0, %xmm2
        vpunpcklqdq %xmm3, %xmm1, %xmm5
        vpunpckhqdq %xmm3, %xmm1, %xmm3
        vmovdqa %xmm4, %xmm0
        vmovdqa %xmm5, %xmm1
        vmovdqu %xmm0, 640(%rdi)
        vmovdqu %xmm0, 704(%rdi)
        vmovdqu %xmm1, 784(%rdi)
        vmovdqu %xmm1, 848(%rdi)
        vmovdqu %xmm2, 928(%rdi)
        vmovdqu %xmm2, 992(%rdi)
        vmovdqu %xmm3, 1072(%rdi)
        vmovdqu %xmm3, 1136(%rdi)
        vmovdqu 6728+32(%rsp), %xmm0
        vmovdqu 6728+96(%rsp), %xmm1
        vmovdqu 6728+160(%rsp), %xmm2
        vmovdqu 6728+224(%rsp), %xmm3
        vpshufd $0xb1, %xmm1, %xmm4
        vpshufd $0xb1, %xmm0, %xmm5
        vpblendd $0xaa, %xmm4, %xmm0, %xmm0
        vpblendd $0xaa, %xmm1, %xmm5, %xmm1
        vpshufd $0xb1, %xmm3, %xmm4
        vpshufd $0xb1, %xmm2, %xmm5
        vpblendd $0xaa, %xmm4, %xmm2, %xmm2
        vpblendd $0xaa, %xmm3, %xmm5, %xmm3
        vpunpcklqdq %xmm2, %xmm0, %xmm4
        vpunpckhqdq %xmm2, %xmm0, %xmm2
        vpunpcklqdq %xmm3, %xmm1, %xmm5
        vpunpckhqdq %xmm3, %xmm1, %xmm3
        vmovdqa %xmm4, %xmm0
        vmovdqa %xmm5, %xmm1
        vmovdqu %xmm0, 1216(%rdi)
        vmovdqu %xmm0, 1280(%rdi)
        vmovdqu %xmm1, 1360(%rdi)
        vmovdqu %xmm1, 1424(%rdi)
        vmovdqu %xmm2, 1504(%rdi)
        vmovdqu %xmm2, 1568(%rdi)
        vmovdqu %xmm3, 1648(%rdi)
        vmovdqu %xmm3, 1712(%rdi)
        vmovdqu 6728+48(%rsp), %xmm0
        vmovdqu 6728+112(%rsp), %xmm1
        vmovdqu 6728+176(%rsp), %xmm2
        vmovdqu 6728+240(%rsp), %xmm3
        vpshufd $0xb1, %xmm1, %xmm4
        vpshufd $0xb1, %xmm0, %xmm5
        vpblendd $0xaa, %xmm4, %xmm0, %xmm0
        vpblendd $0xaa, %xmm1, %xmm5, %xmm1
        vpshufd $0xb1, %xmm3, %xmm4
        vpshufd $0xb1, %xmm2, %xmm5
        vpblendd $0xaa, %xmm4, %xmm2, %xmm2
        vpblendd $0xaa, %xmm3, %xmm5, %xmm3
        vpunpcklqdq %xmm2, %xmm0, %xmm4
        vpunpckhqdq %xmm2, %xmm0, %xmm2
        vpunpcklqdq %xmm3, %xmm1, %xmm5
        vpunpckhqdq %xmm3, %xmm1, %xmm3
        vmovdqa %xmm4, %xmm0
        vmovdqa %xmm5, %xmm1
        vmovdqu %xmm0, 1792(%rdi)
        vmovdqu %xmm0, 1856(%rdi)
        vmovdqu %xmm1, 1936(%rdi)
        vmovdqu %xmm1, 2000(%rdi)
        vmovdqu %xmm2, 2080(%rdi)
        vmovdqu %xmm2, 2144(%rdi)
        vmovdqu %xmm3, 2224(%rdi)
        vmovdqu %xmm3, 2288(%rdi)
// Words 0..7 of x and y in four blocks of 16 byte planes (k = %r11 / 16, %rdi
// advanced by 16 per block): rows u of PB = planes 16 k + u of x | of y, then
// transposed: lane c gets bytes 16 k .. 16 k + 15 of x and of y.
        addq    $1024, %rsi
        xorl    %r11d, %r11d
Lp521_jscalarmulbase_pass256_16_block:
        leaq    6728(%rsp), %r9
        movl    $16, %ecx
Lp521_jscalarmulbase_pass256_16_row:
        vmovdqu (%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm0
        vmovdqa %ymm0, %ymm2
        vmovdqu 32(%rsi), %ymm1
        vpshufb %ymm9, %ymm1, %ymm1
        vmovdqa %ymm1, %ymm3
        vmovdqu 64(%rsi), %ymm0
        vpshufb %ymm10, %ymm0, %ymm0
        vpor    %ymm0, %ymm2, %ymm2
        vmovdqu 96(%rsi), %ymm1
        vpshufb %ymm11, %ymm1, %ymm1
        vpor    %ymm1, %ymm3, %ymm3
        vmovdqu 128(%rsi), %ymm0
        vpshufb %ymm12, %ymm0, %ymm0
        vpor    %ymm0, %ymm2, %ymm2
        vmovdqu 160(%rsi), %ymm1
        vpshufb %ymm13, %ymm1, %ymm1
        vpor    %ymm1, %ymm3, %ymm3
        vmovdqu 192(%rsi), %ymm0
        vpshufb %ymm14, %ymm0, %ymm0
        vpor    %ymm0, %ymm2, %ymm2
        vmovdqu 224(%rsi), %ymm1
        vpshufb %ymm15, %ymm1, %ymm1
        vpor    %ymm1, %ymm3, %ymm3
        vmovdqu 256(%rsi), %ymm0
        vpshufb 6216(%rsp), %ymm0, %ymm0
        vpor    %ymm0, %ymm2, %ymm2
        vmovdqu 288(%rsi), %ymm1
        vpshufb 6248(%rsp), %ymm1, %ymm1
        vpor    %ymm1, %ymm3, %ymm3
        vmovdqu 320(%rsi), %ymm0
        vpshufb 6280(%rsp), %ymm0, %ymm0
        vpor    %ymm0, %ymm2, %ymm2
        vmovdqu 352(%rsi), %ymm1
        vpshufb 6312(%rsp), %ymm1, %ymm1
        vpor    %ymm1, %ymm3, %ymm3
        vmovdqu 384(%rsi), %ymm0
        vpshufb 6344(%rsp), %ymm0, %ymm0
        vpor    %ymm0, %ymm2, %ymm2
        vmovdqu 416(%rsi), %ymm1
        vpshufb 6376(%rsp), %ymm1, %ymm1
        vpor    %ymm1, %ymm3, %ymm3
        vmovdqu 448(%rsi), %ymm0
        vpshufb 6408(%rsp), %ymm0, %ymm0
        vpor    %ymm0, %ymm2, %ymm2
        vmovdqu 480(%rsi), %ymm1
        vpshufb 6440(%rsp), %ymm1, %ymm1
        vpor    %ymm1, %ymm3, %ymm3
        vpor    %ymm3, %ymm2, %ymm2
        vpxor   %ymm6, %ymm2, %ymm2
        vmovdqu %ymm2, (%r9)
        addq    $512, %rsi
        addq    $32, %r9
        subl    $1, %ecx
        jnz     Lp521_jscalarmulbase_pass256_16_row
        vmovdqu 6728(%rsp), %ymm0
        vmovdqu 6728+32(%rsp), %ymm1
        vmovdqu 6728+64(%rsp), %ymm2
        vmovdqu 6728+96(%rsp), %ymm3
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
        vpshufb 384(%rax), %ymm0, %ymm0
        vmovdqu %ymm0, 6728(%rsp)
        vpshufb 384(%rax), %ymm1, %ymm1
        vmovdqu %ymm1, 6728+32(%rsp)
        vpshufb 384(%rax), %ymm2, %ymm2
        vmovdqu %ymm2, 6728+64(%rsp)
        vpshufb 384(%rax), %ymm3, %ymm3
        vmovdqu %ymm3, 6728+96(%rsp)
        vmovdqu 6728+128(%rsp), %ymm0
        vmovdqu 6728+160(%rsp), %ymm1
        vmovdqu 6728+192(%rsp), %ymm2
        vmovdqu 6728+224(%rsp), %ymm3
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
        vpshufb 384(%rax), %ymm0, %ymm0
        vmovdqu %ymm0, 6728+128(%rsp)
        vpshufb 384(%rax), %ymm1, %ymm1
        vmovdqu %ymm1, 6728+160(%rsp)
        vpshufb 384(%rax), %ymm2, %ymm2
        vmovdqu %ymm2, 6728+192(%rsp)
        vpshufb 384(%rax), %ymm3, %ymm3
        vmovdqu %ymm3, 6728+224(%rsp)
        vmovdqu 6728+256(%rsp), %ymm0
        vmovdqu 6728+288(%rsp), %ymm1
        vmovdqu 6728+320(%rsp), %ymm2
        vmovdqu 6728+352(%rsp), %ymm3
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
        vpshufb 384(%rax), %ymm0, %ymm0
        vmovdqu %ymm0, 6728+256(%rsp)
        vpshufb 384(%rax), %ymm1, %ymm1
        vmovdqu %ymm1, 6728+288(%rsp)
        vpshufb 384(%rax), %ymm2, %ymm2
        vmovdqu %ymm2, 6728+320(%rsp)
        vpshufb 384(%rax), %ymm3, %ymm3
        vmovdqu %ymm3, 6728+352(%rsp)
        vmovdqu 6728+384(%rsp), %ymm0
        vmovdqu 6728+416(%rsp), %ymm1
        vmovdqu 6728+448(%rsp), %ymm2
        vmovdqu 6728+480(%rsp), %ymm3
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
        vpshufb 384(%rax), %ymm0, %ymm0
        vmovdqu %ymm0, 6728+384(%rsp)
        vpshufb 384(%rax), %ymm1, %ymm1
        vmovdqu %ymm1, 6728+416(%rsp)
        vpshufb 384(%rax), %ymm2, %ymm2
        vmovdqu %ymm2, 6728+448(%rsp)
        vpshufb 384(%rax), %ymm3, %ymm3
        vmovdqu %ymm3, 6728+480(%rsp)
        vmovdqu 6728(%rsp), %ymm0
        vmovdqu 6728+128(%rsp), %ymm1
        vmovdqu 6728+256(%rsp), %ymm2
        vmovdqu 6728+384(%rsp), %ymm3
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
        vextracti128 $1, %ymm0, 72(%rdi)
        vmovdqu %xmm1, 144(%rdi)
        vextracti128 $1, %ymm1, 216(%rdi)
        vmovdqu %xmm2, 288(%rdi)
        vextracti128 $1, %ymm2, 360(%rdi)
        vmovdqu %xmm3, 432(%rdi)
        vextracti128 $1, %ymm3, 504(%rdi)
        vmovdqu 6728+32(%rsp), %ymm0
        vmovdqu 6728+160(%rsp), %ymm1
        vmovdqu 6728+288(%rsp), %ymm2
        vmovdqu 6728+416(%rsp), %ymm3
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
        vmovdqu %xmm0, 576(%rdi)
        vextracti128 $1, %ymm0, 648(%rdi)
        vmovdqu %xmm1, 720(%rdi)
        vextracti128 $1, %ymm1, 792(%rdi)
        vmovdqu %xmm2, 864(%rdi)
        vextracti128 $1, %ymm2, 936(%rdi)
        vmovdqu %xmm3, 1008(%rdi)
        vextracti128 $1, %ymm3, 1080(%rdi)
        vmovdqu 6728+64(%rsp), %ymm0
        vmovdqu 6728+192(%rsp), %ymm1
        vmovdqu 6728+320(%rsp), %ymm2
        vmovdqu 6728+448(%rsp), %ymm3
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
        vextracti128 $1, %ymm0, 1224(%rdi)
        vmovdqu %xmm1, 1296(%rdi)
        vextracti128 $1, %ymm1, 1368(%rdi)
        vmovdqu %xmm2, 1440(%rdi)
        vextracti128 $1, %ymm2, 1512(%rdi)
        vmovdqu %xmm3, 1584(%rdi)
        vextracti128 $1, %ymm3, 1656(%rdi)
        vmovdqu 6728+96(%rsp), %ymm0
        vmovdqu 6728+224(%rsp), %ymm1
        vmovdqu 6728+352(%rsp), %ymm2
        vmovdqu 6728+480(%rsp), %ymm3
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
        vmovdqu %xmm0, 1728(%rdi)
        vextracti128 $1, %ymm0, 1800(%rdi)
        vmovdqu %xmm1, 1872(%rdi)
        vextracti128 $1, %ymm1, 1944(%rdi)
        vmovdqu %xmm2, 2016(%rdi)
        vextracti128 $1, %ymm2, 2088(%rdi)
        vmovdqu %xmm3, 2160(%rdi)
        vextracti128 $1, %ymm3, 2232(%rdi)
        addq    $16, %rdi
        addl    $16, %r11d
        cmpl    $64, %r11d
        jne     Lp521_jscalarmulbase_pass256_16_block
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_pass256_16)

// ****************************************************************************
// Local routine: z := (2 * x - y) mod p_521.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_dsub_p521)

Lp521_jscalarmulbase_dsub_p521:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%r12)
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %r8
        movq    0x18(%rsi), %r9
        movq    0x20(%rsi), %r10
        movq    0x28(%rsi), %r11
        movq    0x30(%rsi), %r12
        movq    0x38(%rsi), %rbx
        movq    0x40(%rsi), %rsi
        btq     $8, %rsi
        adcq    %rax, %rax
        adcq    %rcx, %rcx
        adcq    %r8, %r8
        adcq    %r9, %r9
        adcq    %r10, %r10
        adcq    %r11, %r11
        adcq    %r12, %r12
        adcq    %rbx, %rbx
        adcq    %rsi, %rsi
        andq    $0x1FF, %rsi
        subq    (%rdx), %rax
        sbbq    0x8(%rdx), %rcx
        sbbq    0x10(%rdx), %r8
        sbbq    0x18(%rdx), %r9
        sbbq    0x20(%rdx), %r10
        sbbq    0x28(%rdx), %r11
        sbbq    0x30(%rdx), %r12
        sbbq    0x38(%rdx), %rbx
        sbbq    0x40(%rdx), %rsi
        sbbq    $0, %rax
        movq    %rax, (%rdi)
        sbbq    $0, %rcx
        movq    %rcx, 0x8(%rdi)
        sbbq    $0, %r8
        movq    %r8, 0x10(%rdi)
        sbbq    $0, %r9
        movq    %r9, 0x18(%rdi)
        sbbq    $0, %r10
        movq    %r10, 0x20(%rdi)
        sbbq    $0, %r11
        movq    %r11, 0x28(%rdi)
        sbbq    $0, %r12
        movq    %r12, 0x30(%rdi)
        sbbq    $0, %rbx
        movq    %rbx, 0x38(%rdi)
        sbbq    $0, %rsi
        andq    $0x1FF, %rsi
        movq    %rsi, 0x40(%rdi)
        CFI_POP(%r12)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_dsub_p521)

// ****************************************************************************
// Local routine: z := (4 * x) mod p_521.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_quad_p521)

Lp521_jscalarmulbase_quad_p521:
        CFI_START
        movq    0x40(%rsi), %rax
        movq    %rax, %rcx
        shrq    $7, %rcx
        movq    0x38(%rsi), %r8
        shldq   $2, %r8, %rax
        andq    $0x1FF, %rax
        movq    %rax, 0x40(%rdi)
        movq    0x30(%rsi), %rdx
        shldq   $2, %rdx, %r8
        movq    %r8, 0x38(%rdi)
        movq    0x28(%rsi), %r8
        shldq   $2, %r8, %rdx
        movq    %rdx, 0x30(%rdi)
        movq    0x20(%rsi), %rdx
        shldq   $2, %rdx, %r8
        movq    %r8, 0x28(%rdi)
        movq    0x18(%rsi), %r8
        shldq   $2, %r8, %rdx
        movq    %rdx, 0x20(%rdi)
        movq    0x10(%rsi), %rdx
        shldq   $2, %rdx, %r8
        movq    %r8, 0x18(%rdi)
        movq    0x8(%rsi), %r8
        shldq   $2, %r8, %rdx
        movq    %rdx, 0x10(%rdi)
        movq    (%rsi), %rdx
        shldq   $2, %rdx, %r8
        movq    %r8, 0x8(%rdi)
        shlq    $2, %rdx
        orq     %rcx, %rdx
        movq    %rdx, (%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_quad_p521)

// ****************************************************************************
// Local copy of bignum_mul_p521.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_bignum_mul_p521)

Lp521_jscalarmulbase_bignum_mul_p521:
        CFI_START
        CFI_PUSH(%rbp)
        CFI_PUSH(%rbx)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(64)
        movq    %rdx, %rcx
        xorl    %ebp, %ebp
        movq    (%rcx), %rdx
        mulxq   (%rsi), %r8, %r9
        movq    %r8, (%rsp)
        mulxq   0x8(%rsi), %rbx, %r10
        adcq    %rbx, %r9
        mulxq   0x10(%rsi), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   0x18(%rsi), %rbx, %r12
        adcq    %rbx, %r11
        mulxq   0x20(%rsi), %rbx, %r13
        adcq    %rbx, %r12
        mulxq   0x28(%rsi), %rbx, %r14
        adcq    %rbx, %r13
        mulxq   0x30(%rsi), %rbx, %r15
        adcq    %rbx, %r14
        mulxq   0x38(%rsi), %rbx, %r8
        adcq    %rbx, %r15
        adcq    %rbp, %r8
        movq    0x8(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        movq    %r9, 0x8(%rsp)
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x28(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x30(%rsi), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        mulxq   0x38(%rsi), %rax, %r9
        adcxq   %rax, %r8
        adoxq   %rbp, %r9
        adcq    %rbp, %r9
        movq    0x10(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    %r10, 0x10(%rsp)
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x28(%rsi), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        mulxq   0x30(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0x38(%rsi), %rax, %r10
        adcxq   %rax, %r9
        adoxq   %rbp, %r10
        adcq    %rbp, %r10
        movq    0x18(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    %r11, 0x18(%rsp)
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        mulxq   0x28(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0x30(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0x38(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %rbp, %r11
        adcq    %rbp, %r11
        movq    0x20(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    %r12, 0x20(%rsp)
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0x28(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0x30(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x38(%rsi), %rax, %r12
        adcxq   %rax, %r11
        adoxq   %rbp, %r12
        adcq    %rbp, %r12
        movq    0x28(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        movq    %r13, 0x28(%rsp)
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0x28(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x30(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x38(%rsi), %rax, %r13
        adcxq   %rax, %r12
        adoxq   %rbp, %r13
        adcq    %rbp, %r13
        movq    0x30(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        movq    %r14, 0x30(%rsp)
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x28(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x30(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x38(%rsi), %rax, %r14
        adcxq   %rax, %r13
        adoxq   %rbp, %r14
        adcq    %rbp, %r14
        movq    0x38(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        movq    %r15, 0x38(%rsp)
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x28(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x30(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x38(%rsi), %rax, %r15
        adcxq   %rax, %r14
        adoxq   %rbp, %r15
        adcq    %rbp, %r15
        movq    0x40(%rsi), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rcx), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0x8(%rcx), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0x10(%rcx), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x18(%rcx), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x20(%rcx), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x28(%rcx), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x30(%rcx), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x38(%rcx), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbp, %rbx
        adcq    %rbx, %rbp
        movq    0x40(%rcx), %rdx
        xorl    %eax, %eax
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x28(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x30(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x38(%rsi), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %rbp
        mulxq   0x40(%rsi), %rax, %rbx
        adcq    %rax, %rbp
        movq    %r8, %rax
        andq    $0x1FF, %rax
        shrdq   $9, %r9, %r8
        shrdq   $9, %r10, %r9
        shrdq   $9, %r11, %r10
        shrdq   $9, %r12, %r11
        shrdq   $9, %r13, %r12
        shrdq   $9, %r14, %r13
        shrdq   $9, %r15, %r14
        shrdq   $9, %rbp, %r15
        shrq    $9, %rbp
        addq    %rax, %rbp
        stc
        adcq    (%rsp), %r8
        adcq    0x8(%rsp), %r9
        adcq    0x10(%rsp), %r10
        adcq    0x18(%rsp), %r11
        adcq    0x20(%rsp), %r12
        adcq    0x28(%rsp), %r13
        adcq    0x30(%rsp), %r14
        adcq    0x38(%rsp), %r15
        adcq    $~0x1FF, %rbp
        cmc
        sbbq    $0, %r8
        movq    %r8, (%rdi)
        sbbq    $0, %r9
        movq    %r9, 0x8(%rdi)
        sbbq    $0, %r10
        movq    %r10, 0x10(%rdi)
        sbbq    $0, %r11
        movq    %r11, 0x18(%rdi)
        sbbq    $0, %r12
        movq    %r12, 0x20(%rdi)
        sbbq    $0, %r13
        movq    %r13, 0x28(%rdi)
        sbbq    $0, %r14
        movq    %r14, 0x30(%rdi)
        sbbq    $0, %r15
        movq    %r15, 0x38(%rdi)
        sbbq    $0, %rbp
        andq    $0x1FF, %rbp
        movq    %rbp, 0x40(%rdi)
        CFI_INC_RSP(64)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbx)
        CFI_POP(%rbp)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_bignum_mul_p521)

// ****************************************************************************
// Local copy of bignum_sqr_p521.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_bignum_sqr_p521)

Lp521_jscalarmulbase_bignum_sqr_p521:
        CFI_START
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(64)
        xorl    %ebp, %ebp
        movq    (%rsi), %rdx
        mulxq   0x8(%rsi), %r9, %rax
        movq    %r9, 0x8(%rsp)
        mulxq   0x10(%rsi), %r10, %rcx
        adcxq   %rax, %r10
        movq    %r10, 0x10(%rsp)
        mulxq   0x18(%rsi), %r11, %rax
        adcxq   %rcx, %r11
        mulxq   0x20(%rsi), %r12, %rcx
        adcxq   %rax, %r12
        mulxq   0x28(%rsi), %r13, %rax
        adcxq   %rcx, %r13
        mulxq   0x30(%rsi), %r14, %rcx
        adcxq   %rax, %r14
        mulxq   0x38(%rsi), %r15, %r8
        adcxq   %rcx, %r15
        adcxq   %rbp, %r8
        xorl    %ebp, %ebp
        movq    0x8(%rsi), %rdx
        mulxq   0x10(%rsi), %rax, %rcx
        adcxq   %rax, %r11
        adoxq   %rcx, %r12
        movq    %r11, 0x18(%rsp)
        mulxq   0x18(%rsi), %rax, %rcx
        adcxq   %rax, %r12
        adoxq   %rcx, %r13
        movq    %r12, 0x20(%rsp)
        mulxq   0x20(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r14
        mulxq   0x28(%rsi), %rax, %rcx
        adcxq   %rax, %r14
        adoxq   %rcx, %r15
        mulxq   0x30(%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r8
        mulxq   0x38(%rsi), %rax, %r9
        adcxq   %rax, %r8
        adoxq   %rbp, %r9
        movq    0x20(%rsi), %rdx
        mulxq   0x28(%rsi), %rax, %r10
        adcxq   %rax, %r9
        adoxq   %rbp, %r10
        adcxq   %rbp, %r10
        xorl    %ebp, %ebp
        movq    0x10(%rsi), %rdx
        mulxq   0x18(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r14
        movq    %r13, 0x28(%rsp)
        mulxq   0x20(%rsi), %rax, %rcx
        adcxq   %rax, %r14
        adoxq   %rcx, %r15
        movq    %r14, 0x30(%rsp)
        mulxq   0x28(%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r8
        mulxq   0x30(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        mulxq   0x38(%rsi), %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        movq    0x30(%rsi), %rdx
        mulxq   0x20(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %rbp, %r11
        mulxq   0x28(%rsi), %rax, %r12
        adcxq   %rax, %r11
        adoxq   %rbp, %r12
        adcxq   %rbp, %r12
        xorl    %ebp, %ebp
        movq    0x18(%rsi), %rdx
        mulxq   0x20(%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r8
        movq    %r15, 0x38(%rsp)
        mulxq   0x28(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        mulxq   0x30(%rsi), %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        mulxq   0x38(%rsi), %rax, %rcx
        adcxq   %rax, %r10
        adoxq   %rcx, %r11
        movq    0x38(%rsi), %rdx
        mulxq   0x20(%rsi), %rax, %rcx
        adcxq   %rax, %r11
        adoxq   %rcx, %r12
        mulxq   0x28(%rsi), %rax, %r13
        adcxq   %rax, %r12
        adoxq   %rbp, %r13
        mulxq   0x30(%rsi), %rax, %r14
        adcxq   %rax, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        xorl    %ebp, %ebp
        movq    (%rsi), %rdx
        mulxq   %rdx, %rax, %rcx
        movq    %rax, (%rsp)
        movq    0x8(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rcx, %rax
        movq    %rax, 0x8(%rsp)
        movq    0x10(%rsp), %rax
        movq    0x8(%rsi), %rdx
        mulxq   %rdx, %rdx, %rcx
        adcxq   %rax, %rax
        adoxq   %rdx, %rax
        movq    %rax, 0x10(%rsp)
        movq    0x18(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rcx, %rax
        movq    %rax, 0x18(%rsp)
        movq    0x20(%rsp), %rax
        movq    0x10(%rsi), %rdx
        mulxq   %rdx, %rdx, %rcx
        adcxq   %rax, %rax
        adoxq   %rdx, %rax
        movq    %rax, 0x20(%rsp)
        movq    0x28(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rcx, %rax
        movq    %rax, 0x28(%rsp)
        movq    0x30(%rsp), %rax
        movq    0x18(%rsi), %rdx
        mulxq   %rdx, %rdx, %rcx
        adcxq   %rax, %rax
        adoxq   %rdx, %rax
        movq    %rax, 0x30(%rsp)
        movq    0x38(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rcx, %rax
        movq    %rax, 0x38(%rsp)
        movq    0x20(%rsi), %rdx
        mulxq   %rdx, %rdx, %rcx
        adcxq   %r8, %r8
        adoxq   %rdx, %r8
        adcxq   %r9, %r9
        adoxq   %rcx, %r9
        movq    0x28(%rsi), %rdx
        mulxq   %rdx, %rdx, %rcx
        adcxq   %r10, %r10
        adoxq   %rdx, %r10
        adcxq   %r11, %r11
        adoxq   %rcx, %r11
        movq    0x30(%rsi), %rdx
        mulxq   %rdx, %rdx, %rcx
        adcxq   %r12, %r12
        adoxq   %rdx, %r12
        adcxq   %r13, %r13
        adoxq   %rcx, %r13
        movq    0x38(%rsi), %rdx
        mulxq   %rdx, %rdx, %r15
        adcxq   %r14, %r14
        adoxq   %rdx, %r14
        adcxq   %rbp, %r15
        adoxq   %rbp, %r15
        movq    0x40(%rsi), %rdx
        movq    %rdx, %rbp
        imulq   %rbp, %rbp
        addq    %rdx, %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        mulxq   0x8(%rsi), %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        mulxq   0x10(%rsi), %rax, %rcx
        adcxq   %rax, %r10
        adoxq   %rcx, %r11
        mulxq   0x18(%rsi), %rax, %rcx
        adcxq   %rax, %r11
        adoxq   %rcx, %r12
        mulxq   0x20(%rsi), %rax, %rcx
        adcxq   %rax, %r12
        adoxq   %rcx, %r13
        mulxq   0x28(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r14
        mulxq   0x30(%rsi), %rax, %rcx
        adcxq   %rax, %r14
        adoxq   %rcx, %r15
        mulxq   0x38(%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %rbp
        adcq    $0, %rbp
        movq    %r8, %rax
        andq    $0x1FF, %rax
        shrdq   $9, %r9, %r8
        shrdq   $9, %r10, %r9
        shrdq   $9, %r11, %r10
        shrdq   $9, %r12, %r11
        shrdq   $9, %r13, %r12
        shrdq   $9, %r14, %r13
        shrdq   $9, %r15, %r14
        shrdq   $9, %rbp, %r15
        shrq    $9, %rbp
        addq    %rax, %rbp
        stc
        adcq    (%rsp), %r8
        adcq    0x8(%rsp), %r9
        adcq    0x10(%rsp), %r10
        adcq    0x18(%rsp), %r11
        adcq    0x20(%rsp), %r12
        adcq    0x28(%rsp), %r13
        adcq    0x30(%rsp), %r14
        adcq    0x38(%rsp), %r15
        adcq    $~0x1FF, %rbp
        cmc
        sbbq    $0, %r8
        movq    %r8, (%rdi)
        sbbq    $0, %r9
        movq    %r9, 0x8(%rdi)
        sbbq    $0, %r10
        movq    %r10, 0x10(%rdi)
        sbbq    $0, %r11
        movq    %r11, 0x18(%rdi)
        sbbq    $0, %r12
        movq    %r12, 0x20(%rdi)
        sbbq    $0, %r13
        movq    %r13, 0x28(%rdi)
        sbbq    $0, %r14
        movq    %r14, 0x30(%rdi)
        sbbq    $0, %r15
        movq    %r15, 0x38(%rdi)
        sbbq    $0, %rbp
        andq    $0x1FF, %rbp
        movq    %rbp, 0x40(%rdi)
        CFI_INC_RSP(64)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_bignum_sqr_p521)

// ****************************************************************************
// Local copy of bignum_add_p521.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_bignum_add_p521)

Lp521_jscalarmulbase_bignum_add_p521:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%r12)
        stc
        movq    (%rsi), %rax
        adcq    (%rdx), %rax
        movq    0x8(%rsi), %rcx
        adcq    0x8(%rdx), %rcx
        movq    0x10(%rsi), %r8
        adcq    0x10(%rdx), %r8
        movq    0x18(%rsi), %r9
        adcq    0x18(%rdx), %r9
        movq    0x20(%rsi), %r10
        adcq    0x20(%rdx), %r10
        movq    0x28(%rsi), %r11
        adcq    0x28(%rdx), %r11
        movq    0x30(%rsi), %r12
        adcq    0x30(%rdx), %r12
        movq    0x38(%rsi), %rbx
        adcq    0x38(%rdx), %rbx
        movq    0x40(%rsi), %rsi
        adcq    0x40(%rdx), %rsi
        movq    $512, %rdx
        andq    %rsi, %rdx
        cmpq    $512, %rdx
        sbbq    $0, %rax
        movq    %rax, (%rdi)
        sbbq    $0, %rcx
        movq    %rcx, 0x8(%rdi)
        sbbq    $0, %r8
        movq    %r8, 0x10(%rdi)
        sbbq    $0, %r9
        movq    %r9, 0x18(%rdi)
        sbbq    $0, %r10
        movq    %r10, 0x20(%rdi)
        sbbq    $0, %r11
        movq    %r11, 0x28(%rdi)
        sbbq    $0, %r12
        movq    %r12, 0x30(%rdi)
        sbbq    $0, %rbx
        movq    %rbx, 0x38(%rdi)
        sbbq    %rdx, %rsi
        movq    %rsi, 0x40(%rdi)
        CFI_POP(%r12)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_bignum_add_p521)

// ****************************************************************************
// Local copy of bignum_sub_p521.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_bignum_sub_p521)

Lp521_jscalarmulbase_bignum_sub_p521:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%r12)
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    0x8(%rsi), %rcx
        sbbq    0x8(%rdx), %rcx
        movq    0x10(%rsi), %r8
        sbbq    0x10(%rdx), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x18(%rdx), %r9
        movq    0x20(%rsi), %r10
        sbbq    0x20(%rdx), %r10
        movq    0x28(%rsi), %r11
        sbbq    0x28(%rdx), %r11
        movq    0x30(%rsi), %r12
        sbbq    0x30(%rdx), %r12
        movq    0x38(%rsi), %rbx
        sbbq    0x38(%rdx), %rbx
        movq    0x40(%rsi), %rsi
        sbbq    0x40(%rdx), %rsi
        sbbq    $0, %rax
        movq    %rax, (%rdi)
        sbbq    $0, %rcx
        movq    %rcx, 0x8(%rdi)
        sbbq    $0, %r8
        movq    %r8, 0x10(%rdi)
        sbbq    $0, %r9
        movq    %r9, 0x18(%rdi)
        sbbq    $0, %r10
        movq    %r10, 0x20(%rdi)
        sbbq    $0, %r11
        movq    %r11, 0x28(%rdi)
        sbbq    $0, %r12
        movq    %r12, 0x30(%rdi)
        sbbq    $0, %rbx
        movq    %rbx, 0x38(%rdi)
        sbbq    $0, %rsi
        andq    $0x1FF, %rsi
        movq    %rsi, 0x40(%rdi)
        CFI_POP(%r12)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_bignum_sub_p521)

// ****************************************************************************
// Local copy of bignum_double_p521.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_bignum_double_p521)

Lp521_jscalarmulbase_bignum_double_p521:
        CFI_START
        movq    0x40(%rsi), %rcx
        btq     $8, %rcx
        movq    (%rsi), %rax
        adcq    %rax, %rax
        movq    %rax, (%rdi)
        movq    0x8(%rsi), %rax
        adcq    %rax, %rax
        movq    %rax, 0x8(%rdi)
        movq    0x10(%rsi), %rax
        adcq    %rax, %rax
        movq    %rax, 0x10(%rdi)
        movq    0x18(%rsi), %rax
        adcq    %rax, %rax
        movq    %rax, 0x18(%rdi)
        movq    0x20(%rsi), %rax
        adcq    %rax, %rax
        movq    %rax, 0x20(%rdi)
        movq    0x28(%rsi), %rax
        adcq    %rax, %rax
        movq    %rax, 0x28(%rdi)
        movq    0x30(%rsi), %rax
        adcq    %rax, %rax
        movq    %rax, 0x30(%rdi)
        movq    0x38(%rsi), %rax
        adcq    %rax, %rax
        movq    %rax, 0x38(%rdi)
        adcq    %rcx, %rcx
        andq    $0x1FF, %rcx
        movq    %rcx, 0x40(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_bignum_double_p521)

// ****************************************************************************
// Local copy of bignum_mod_n521_9.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmulbase_bignum_mod_n521_9)

Lp521_jscalarmulbase_bignum_mod_n521_9:
        CFI_START
        movq    0x40(%rsi), %rdx
        movq    $~0x1FF, %rax
        orq     %rdx, %rax
        movq    %rax, 0x40(%rdi)
        shrq    $9, %rdx
        addq    $1, %rdx
        movq    $0x449048e16ec79bf7, %r9
        mulxq   %r9, %rax, %rcx
        adcxq   (%rsi), %rax
        movq    %rax, (%rdi)
        movq    $0xc44a36477663b851, %r10
        mulxq   %r10, %rax, %r8
        adcxq   0x8(%rsi), %rax
        adoxq   %rcx, %rax
        movq    %rax, 0x8(%rdi)
        movq    $0x8033feb708f65a2f, %r11
        mulxq   %r11, %rax, %rcx
        adcxq   0x10(%rsi), %rax
        adoxq   %r8, %rax
        movq    %rax, 0x10(%rdi)
        movq    $0xae79787c40d06994, %rax
        mulxq   %rax, %rax, %r8
        adcxq   0x18(%rsi), %rax
        adoxq   %rcx, %rax
        movq    %rax, 0x18(%rdi)
        movl    $5, %eax
        mulxq   %rax, %rax, %rcx
        adcxq   0x20(%rsi), %rax
        adoxq   %r8, %rax
        movq    %rax, 0x20(%rdi)
        movq    %rcx, %rax
        adoxq   %rcx, %rcx
        adcq    0x28(%rsi), %rcx
        movq    %rcx, 0x28(%rdi)
        movq    0x30(%rsi), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0x30(%rdi)
        movq    0x38(%rsi), %rcx
        adcq    %rax, %rcx
        movq    %rcx, 0x38(%rdi)
        movq    0x40(%rdi), %rcx
        adcq    %rax, %rcx
        cmc
        sbbq    %rdx, %rdx
        andq    %rdx, %r9
        andq    %rdx, %r10
        andq    %rdx, %r11
        movq    $0xae79787c40d06994, %r8
        andq    %rdx, %r8
        andl    $5, %edx
        subq    %r9, (%rdi)
        sbbq    %r10, 0x8(%rdi)
        sbbq    %r11, 0x10(%rdi)
        sbbq    %r8, 0x18(%rdi)
        sbbq    %rdx, 0x20(%rdi)
        sbbq    %rax, 0x28(%rdi)
        sbbq    %rax, 0x30(%rdi)
        sbbq    %rax, 0x38(%rdi)
        sbbl    %eax, %ecx
        andl    $0x1FF, %ecx
        movq    %rcx, 0x40(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmulbase_bignum_mod_n521_9)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The precomputed table (read-only): the 640 affine points of the four
// tables in byte-plane form, then the constants of the lookup passes.
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p521_jscalarmulbase_table), %object
.size S2N_BN_SYMBOL(p521_jscalarmulbase_table), 84896
#elif defined(__APPLE__)
.const_data
#endif

        .balign 64
S2N_BN_SYMBOL(p521_jscalarmulbase_table):
        .quad   0xe92fb261c7a8e366, 0x90565c32232415fc, 0x1fa0fb61d15f44ad
        .quad   0xcfd872cce3c0b719, 0x431e1af8e785bbac, 0x9eb306281a184ea3
        .quad   0xcf846acf7add02cc, 0x64892506200d158d, 0xbf56ed550adeaeca
        .quad   0x5aa3cf6239f5c43b, 0xec0a0d4248505048, 0x08808fcdd4edc2ea
        .quad   0xe90d8faa8fb6589b, 0x0d0c60e32341ec04, 0xdcff3fa96c1dd3e8
        .quad   0x4feb5a0bf1b6b840, 0x0100010100000000, 0x0001010000000001
        .quad   0x0000010000010101, 0x0000010100010000, 0x0001010000010000
        .quad   0x0101000101010100, 0x0000000101010000, 0x0001010100000101
        .quad   0x0101010101010000, 0x0100010001000100, 0x0100010101010000
        .quad   0x0001010001000101, 0x0001010001000101, 0x0001010001000001
        .quad   0x0000000101000100, 0x0000000101000001, 0x1f9290faff6624ed
        .quad   0xbec7b21e69c9617b, 0xea6008565223add4, 0x0597e2ebabfe562d
        .quad   0x657dadadff3b21ec, 0x0a0a0f05288f5a4e, 0x437c19430448ade5
        .quad   0x78b6e9e5f44731a7, 0xce9d4326d8a5200f, 0x7012a5c697a9fb76
        .quad   0x85a9ddd5594f39be, 0x65ffefd923be711a, 0xd06f0e6539fc360e
        .quad   0xc301582c8840d8f7, 0x1fe07354891e307b, 0x6b7b3de3ea7d6dce
        .quad   0x0001010101000100, 0x0100000000000100, 0x0100010100010000
        .quad   0x0101010001010100, 0x0100000000010001, 0x0100000001000100
        .quad   0x0000010001010101, 0x0001000001000001, 0x0000010101010101
        .quad   0x0100010001010101, 0x0000010101010001, 0x0101000001000001
        .quad   0x0001010100000100, 0x0000010101010101, 0x0100000001010001
        .quad   0x0000000100010101, 0x79c343aae02e28e7, 0xdb422833cd55599b
        .quad   0x8168d051e54bc9b6, 0x441de7dd457c5290, 0x4a551a51dd2837d3
        .quad   0x9322eeb515fed7e6, 0x3d902712385d7760, 0x6deb1707838973d2
        .quad   0x6222097c5db7508e, 0x71badf5a0a58f9df, 0x15fa7e695ec46ef6
        .quad   0xaccd5174043cd91e, 0x118a800cf84adeea, 0x7fcb114df6578112
        .quad   0x6032c99fe6f7c9ab, 0xd0fcef945e95392b, 0x48bed6a78589f9af
        .quad   0x77a128c4feddbde6, 0x0750b2e14a3620d9, 0x11438c2402498198
        .quad   0xe9acc123eeb503f8, 0xeb96fa11a23131bc, 0x24b3dab7cc32e353
        .quad   0x4372e7a72f0339ac, 0x0bd3087ff8555cb7, 0x3b978e584344000f
        .quad   0x486af4a368ae95d1, 0xc4f36ca6206fa9ed, 0x58dad9b2d387b46f
        .quad   0xaf2c3cea5f34c72f, 0x8fb27d4a94b63eb8, 0x720bf669c8b72753
        .quad   0xc7cc0503fbbb9da9, 0xd9b7e5066417e1c9, 0x85e2f29846b840c6
        .quad   0x8c8fc4b73609fbc6, 0x924df48706b1672a, 0x38553dbfd00d0011
        .quad   0x2c76f40ea6b2382f, 0x762627d85f551aff, 0xc57c61f6046788f8
        .quad   0xc1e3c6c4ce4d69e7, 0xca3dedaeb32355fb, 0x7763819b859447ae
        .quad   0x140dc06506b399f2, 0xf57e03e770b16663, 0xfc2d989e2c7b3884
        .quad   0xfca195142669d2a9, 0xa3fe002c23a1da77, 0x0b1eca533542ba45
        .quad   0xb40061bb9fe33e30, 0xe0d363312cf3230b, 0x1ab7da9a2f67bd29
        .quad   0x2c8704a9c9469a92, 0xf32f12da3d76ef13, 0xb68f852a2399cacd
        .quad   0x5f6253cdaa4ed4d7, 0x422d09dd8fc32f6f, 0xacd6b28db467a643
        .quad   0x7a33cf903c7c6425, 0xc4d58455fd539cca, 0xedc7cf75363087d5
        .quad   0x3818e2dae2ba5f4c, 0xe4032ef0270c842c, 0xe3e1f50024af77de
        .quad   0x43a082c9243298d3, 0xd9794a724d3d75fc, 0x48b6fd5b1d9a0b0b
        .quad   0xf9fcebaff3ce7ae9, 0x8ebeb8e8c2a383b9, 0x0095f9ecc727e1b9
        .quad   0x7a5478a2ad513706, 0xcadf57190d455990, 0x7dc5aedb12b95dac
        .quad   0x424dae4a99305096, 0xc935f10fd9685359, 0xfe7a0a1908d3b86a
        .quad   0x5b478af39400ff64, 0x86752fab20714f87, 0x5e78ffdc4c9e830e
        .quad   0x1f64e9f2dacdc06b, 0x5018f33f07a7e6fd, 0x150ed1727113350e
        .quad   0x5dc233878f4f4e3a, 0x4d56ea67dd781233, 0x219ab36706f577ac
        .quad   0xe9449ef41bea1808, 0x6cb5b50e9cb7416d, 0x9bd730b8620c2987
        .quad   0x282af4673fa7786c, 0xe48b58e9a4c6092b, 0xd8899ea843ec8f81
        .quad   0xb40f51507be9f9fb, 0x3eaa162121f448f0, 0x8b81d08c93fb3654
        .quad   0x5c20ecaa563b6654, 0x3b153167bd2f4386, 0x145d84decfed91cd
        .quad   0xf60a6fd2c41944f6, 0x517e4b7a84b596da, 0x0d95289f7791ce36
        .quad   0x1fd39b19d2aa4e9b, 0x38e6fd3f7434cc25, 0x7b6619cc6c81432e
        .quad   0xd35c19e2cd7622cb, 0x078c913f474ea1de, 0xd3c18685e8943d4c
        .quad   0xa26ee2503ebbbf37, 0x21c0d97a82fdc134, 0x96385a1b71c84c1d
        .quad   0x2264f29243439f7d, 0x3298962429165592, 0x5cf3356a8b0dc9ad
        .quad   0x95178bf3eefbdcb6, 0x225c910c019cbcc8, 0xface32d79bbc8943
        .quad   0x0d33fa13994103bb, 0x9d9d9bfab7003c3d, 0x68a38211501b3e6e
        .quad   0x5b21c47403a572ff, 0x85f6d1b91ec0e13d, 0x36dd5d30c8c04ae9
        .quad   0x4b1c33f899ee8200, 0x11c63dda66194093, 0x04d7ec21452ab3d1
        .quad   0x647f3bee0b6287fa, 0x51077f679cba063c, 0x5b60c1d06fd8e974
        .quad   0x61b0c64ef25cff06, 0x53838bdc8393f76a, 0x250c29e9c6ce7fcf
        .quad   0xec7d23e4839fafa0, 0x8a6bed1feaadc3a2, 0x90cbb9a5bb7a049f
        .quad   0xf1a8dacda5c95e14, 0x4da05c9d39ea1d68, 0x83815067147c3c32
        .quad   0x073f3e4856094471, 0x0ff3cab1ba20924d, 0x7972b28b4aabac41
        .quad   0x926ef90338ff3ab0, 0x5c7b55b0555ad91c, 0x2a61784d9abcc639
        .quad   0x18e507c5dad66ddd, 0x3c7fc215c7557acd, 0xf70e72562bf56809
        .quad   0x74ab6d0de8236fab, 0x336f96259482f631, 0xfcba356c5663f5ce
        .quad   0x28a44b21c7f5755b, 0x5c8a5132d0d25721, 0x8b318d3440994fc3
        .quad   0x5896f139d6bb35c4, 0x689431c43bdaf5ab, 0x9ff22503effd5437
        .quad   0x28c16f99861ca31a, 0x2e32b8bad6ca51a2, 0x2c5ead86833c0eab
        .quad   0x8ef735ad96088c06, 0x11c7eaecdb7a106f, 0x0867552a4161872b
        .quad   0x3675388b6a5fceb4, 0x5bcecc903d77fbbc, 0xfd2d6aff25cd8d64
        .quad   0xa1e05ba37543dd30, 0xa35d32da65ae1331, 0xbf47aa2a2214a239
        .quad   0xa41edb5cda3fe906, 0x395c9b86ebeb24cc, 0x624d3dbf9971aee2
        .quad   0x77b6b7f41731a98a, 0xec6692f365bac2b2, 0x57c282cfa1a19bfa
        .quad   0xd8490b8938a4c243, 0x27177c7603637226, 0x96517c49832386c5
        .quad   0x7584bd92fc235add, 0xf3499e864f6c4edc, 0x52dd02549ace8f04
        .quad   0x4d4e5b3b8b367d08, 0x9a6c26dbd9f95192, 0x103efa4692444e44
        .quad   0x44ea2a9b3bb0d3b9, 0x577421e6f7a1f8ff, 0xe05b170fae110e55
        .quad   0x839bc14451dbbb4b, 0xe9bb92281333ec19, 0x15aa8dc77145f4b4
        .quad   0x76748a4d7fb7eeb4, 0x70fd221ef8dd0e08, 0x8879a792e1ce716f
        .quad   0x956d5b55536af037, 0x327f9470f74cf87d, 0xb48d12373127b338
        .quad   0x9e373134f46c3239, 0x13dbdb723ea0d791, 0xac1397acab212267
        .quad   0x1ad937d6142932c6, 0x8f6ec789334acd4d, 0x27783b48c0703e25
        .quad   0x0935e1bb4edeab42, 0x85fbe199e95dedd9, 0x6bf72237388636ed
        .quad   0x1afb0ac58bcf8a9e, 0xd53f97bc261e92d8, 0x02b966aeba5a9588
        .quad   0x959f0620ca20822f, 0x1e906aa86d2d1434, 0x19cd7e61e6724eee
        .quad   0xc5810481a407b7a5, 0x4ec9a328f84b2caf, 0x6c17ffab3b92c254
        .quad   0xddfa929149cbfeba, 0xc53e385f4c9c9207, 0x4368a60e27ddfb1e
        .quad   0x0d6969d083dd3517, 0x641c2c693f4138c6, 0x60828e738f3b9b29
        .quad   0xee0f0757f25eaa47, 0x81248c922eff57ef, 0x0ad069a74563ec09
        .quad   0xcc43a7f4b38c62b0, 0x99a83ea67f212f28, 0x395a9888caa8871b
        .quad   0xe95c030102d5ca93, 0x9758dc581fa0453e, 0x57993a92769e86e9
        .quad   0xeb108c164012d837, 0x3aa415b2f4f903d3, 0xfa1e5f9f2a611e8e
        .quad   0x5248857c6af2e4e5, 0xb30448b54a15abe6, 0x4b758fcfeee91e1c
        .quad   0xfa229220c85dd726, 0xffbaaa59dc02a356, 0xd5fc134c966965b0
        .quad   0xa9d1b2e40d70301c, 0x6c7a50d38258210d, 0xac7829363dc8b71a
        .quad   0xfd502bad1a06b3f8, 0xb4d0715732694649, 0xa4da249766a4e6a4
        .quad   0xfd81a1e8f741a078, 0x7cce976b435b6f80, 0x7d1726334c749a17
        .quad   0x916133e330b22e46, 0x10adbf3b2c657c04, 0x5fc0a1604f920501
        .quad   0x22ddff66c7d4c6c8, 0xef4c62e53e679307, 0x6254782b997c9373
        .quad   0x2102025d168e4ca7, 0xf9aca6bfc39688e1, 0xd3346f850252b782
        .quad   0x7b6fee3d9d3894eb, 0x40ab2ab6c673c6d6, 0x39598db8aa5b9a47
        .quad   0xccafc1fe5384e6b1, 0xd25fc24420df9ba8, 0x1226bc603ac03f21
        .quad   0xac99c26bb178e5b6, 0x0a8b8e0d562fcb22, 0x3fb25d2cf78102fc
        .quad   0x87b2dbbd4757f966, 0x0d8cf1a0cf01bd38, 0x712f32074c9a73c7
        .quad   0xcb8cbc276b939157, 0xd965a9f4d7099859, 0x2387c17a56d6ff9e
        .quad   0x553fd360428a5fb3, 0x0e1eae2da6a38bdf, 0x487306febc4addf7
        .quad   0x60cce3acdd8dcbc6, 0xa5240219cc309593, 0xe6bf41e7d3fab145
        .quad   0x5706c7f72624d9fc, 0xe08141333d959b04, 0x7ab4856623562630
        .quad   0xd505607c52231b22, 0x08ebe79d576448c9, 0xddaeed46154e6b78
        .quad   0xc0da2a76f17c8cb6, 0xd031132d0f18e95b, 0x73c3852b9640de63
        .quad   0xa7b9eb611d0e9776, 0xada0d1623c866af3, 0xf420e959502deb39
        .quad   0xfb36f6caf031954f, 0x71de1f250667378c, 0x8b2713001bbda509
        .quad   0xf7c30ddc3af408da, 0xc4772f4f57cf6241, 0xe2bee3f62c7e12d6
        .quad   0xf143dacde825b9e6, 0xaf50d06b73c74d74, 0x19d148fa5bdcfe71
        .quad   0x05e81eb9110f6861, 0x8aa890c7efa0081a, 0x1023151790c8e8f6
        .quad   0x45e39ec97115cddc, 0xb893a14607857bfc, 0x84be469f5c3a4ae4
        .quad   0xe3da8b66f05747dc, 0xc15ae602923c9603, 0xb07432045b1b3f4d
        .quad   0x07719c8bf6601ddd, 0x5c5659f6e97bdf1d, 0xa73791cf56715019
        .quad   0xf247f8ad857ba8d1, 0x4589c67133137014, 0xe439cf40a0329216
        .quad   0x2f30f9dda08e2a6d, 0x1931381f6a553627, 0x6c3007791020939a
        .quad   0xe470fcef01d70bcf, 0xf76e93db4f2d67bb, 0xd085661f8a138d66
        .quad   0xbcd911bbce5522bb, 0x102e059af8dcb490, 0x2189387eb74c1dea
        .quad   0x8b6a33a8591ded01, 0x2a84cbf6e3b41ac3, 0xd903a6baaba00653
        .quad   0x83895b53f45366f4, 0x03cfa56289487316, 0xc528bb3a133930b4
        .quad   0x0ab852cf4b04844a, 0x3008e39474dcaf18, 0x1ab0b7895115a670
        .quad   0x90e03c2973e00e7e, 0x32ade78adc2af8e1, 0x66135da2e57c9285
        .quad   0xb8a05eacd9ac78cd, 0x17667cf5afd15975, 0x99a2c70bd946e0e6
        .quad   0x62f0d3eece6a53d6, 0xf76bc7fc3423700a, 0xc4e4bbe2c573bf65
        .quad   0x3aea2e0b5455c579, 0x21a4618c9fd0d5b4, 0x2369b0192e3b6da6
        .quad   0xd9653eea5b5f1a3a, 0x09b6474b5061ef68, 0x5585a4d6cea2bb3b
        .quad   0x14b1d38d9ef93e8c, 0xb3395ae4c0801b05, 0xf0d35cda1892d03b
        .quad   0x92fd48dc6e86e19a, 0x375b36e7df9139c1, 0xb32237c05ceeaf5e
        .quad   0xaf3851eb9fc0f2bf, 0x9a325b5931653fb5, 0xcb683718437fa068
        .quad   0x2e2d9a941ea31ef8, 0x3c75af01bb534323, 0xa51b4e252a819383
        .quad   0xcc5e028f68de4113, 0xf13c89648927b029, 0x1c3c7830738dd0b8
        .quad   0x4abacc3e8d05bd2e, 0xd42a3639d1ef2fe4, 0x8f7d413f8c23647f
        .quad   0x896b60f2b6524019, 0x047e0bdbc64ce5d1, 0x31b12e4fbf29ad4b
        .quad   0xef7de93fb6c72103, 0xc0cba7a8ac2a81d9, 0x83e8a8d02ca4dbca
        .quad   0x15c022bdd570bd32, 0xcd8fa92d57745b39, 0x78bd2dff6b23b4fd
        .quad   0xbb0ec7c815054f7c, 0x05536abcb6b5952c, 0x6dff300f20ca59c5
        .quad   0x7237992b17d037b7, 0xf1cbac312c63e475, 0xc9ba85662ffdd5d3
        .quad   0x6108fa3137b3fa4f, 0x6114e26869d831fb, 0x56103886a07e08d3
        .quad   0xf72ddf82ff267a99, 0x04b18d3303197de2, 0xaa10f3c7c862645f
        .quad   0x9bc5a5da4b02241d, 0x72eb398d3031a3c7, 0x1d7170f3166589d9
        .quad   0xfd008396a54084ad, 0x94d201160978692b, 0xac0467617d45a9f8
        .quad   0x0479721aa67d3895, 0xafc66a93a848c2d3, 0xc2a7f1c5a135d3a7
        .quad   0xfbbb979236dbab89, 0x60f05ef210448161, 0x5db80d403e648f6a
        .quad   0xa43ae8f29923affb, 0x91de9d7a582a7f53, 0xdbe42eca8137a2ac
        .quad   0x1263a4e259f17521, 0x68ae8d9cfe469e88, 0xc5899c4ce2d680bf
        .quad   0x3afe158d899ba0ac, 0x721bde507bd5a584, 0xca2f9828052cd908
        .quad   0x3dbdb1f547bed9a6, 0xada3c5023a24f63d, 0xd79d2bca3e9ea635
        .quad   0x8907ed98cad75362, 0x991697fa8260233d, 0xd3ea736acb83f0eb
        .quad   0x2814e974e87f1748, 0x1f82e4a6d0b4e52c, 0x2ea7a737985246ac
        .quad   0x39833bd6d7658b2a, 0xa1adf5bb75cba427, 0x0595c7a8fd09aff7
        .quad   0x72237dd38fd78ab6, 0x8fdeefda4eeba0cc, 0xec411531ef162bba
        .quad   0x94efa70ed54423a0, 0xf92d6e86d4e01331, 0x69589b723176d50a
        .quad   0x10e10a8cdc2e7030, 0x05a54d9102e23a0c, 0xfff9e75c3dc50107
        .quad   0x56ae8e438c3a5dbd, 0xee9b63ddd68bd930, 0xc29dbb94117e39f2
        .quad   0x90edbd951c4c1b4e, 0x86e05891fd1f043b, 0xe6a4bc108b3643f2
        .quad   0x9267826c1014a521, 0x89d7617d4431a7ef, 0x937be6daff78dd81
        .quad   0xfcea59cdc5e07cc7, 0x070247a0c454f817, 0xa344cead861dd9d2
        .quad   0xabf1afc25269b590, 0xf296999e0b07dd3f, 0xd87cf9284648e3d2
        .quad   0x3879ddd2eb062792, 0xc6d584b7447091c1, 0xd7f6a0653500203e
        .quad   0x5ccc8b36da2fce47, 0x544559e95f8e1f3c, 0x897c8ef958fffde7
        .quad   0x355b72831de7c1da, 0x3080ce5a7b878b61, 0x927a25da4702773b
        .quad   0x2de34a3b4f5d6009, 0x3db29d469e5eaf35, 0xf40f52d5f7b43aec
        .quad   0x238dc9102806bc48, 0x22a94fe7e1176f24, 0xf248a2735be7d10c
        .quad   0x9cb3d686bb412bbd, 0x3a4296694d1f54b8, 0xcac025efe54f6d2a
        .quad   0x187bab4af78160ea, 0x2124bd456d092854, 0x3d0174dd42f5dad0
        .quad   0x4e58d4060923d9ed, 0x64b7846018cabeb5, 0x43ce8a77bde0ba10
        .quad   0x6d3067154585869d, 0x250b92445a89dc27, 0x47cdee34585e1aa7
        .quad   0xe2554912ae53eef3, 0x443fa2730a2f567e, 0x25400c4e2374285b
        .quad   0x7301574d639f8061, 0x7be8c083f3344ba7, 0xdd1b25f84c1af6f8
        .quad   0x8a69796194723281, 0xa0eb5cf8d9839ba3, 0x7967740c417e2f1f
        .quad   0x5a45cdc35aa6ec24, 0x677167d4a2f3cef1, 0xae8512bcaaab9146
        .quad   0xf00eab63cf9265e0, 0x4bde5990c0898ff7, 0x12412e40170e61f0
        .quad   0xc852d57f95d2cc65, 0x4404b0278b8f3920, 0x4ef9709d1f959833
        .quad   0x36c119d1e096d772, 0x35488602fec8eabf, 0xf99e90fa08f13410
        .quad   0xf95b71f01e2c6502, 0x2d76a5e859a2b52c, 0xb9e719d6cf37dfe8
        .quad   0xb8d73ed126b4ea27, 0x3b12f32bf794f347, 0x2b082387d182a03e
        .quad   0x48a1729d204cae12, 0x2db1fa174685133b, 0xa8a59f2cd0869793
        .quad   0x270907e4b843f588, 0x189441f1f11f5a16, 0x031dba0bd814b3b3
        .quad   0xfbcb745999493f6a, 0xb02bf5b93aad5440, 0x50e2134fd1c74b2e
        .quad   0x1a81da69c6ad1c4a, 0x126ebd6f7b409ff2, 0xa117cc1fc5b5f4ef
        .quad   0xdcd3a94bf3f2ec9b, 0xe27e74e7546db299, 0x347092fc3b847888
        .quad   0xe9a046267908efd9, 0xf59127f5cce8d89e, 0xd232146038f5012d
        .quad   0x3a01caded1c9b574, 0xc0879ba43405d50f, 0xf8c7f7bcee588793
        .quad   0x22b421ad6809b65c, 0xb8245cef0481e9de, 0xa7c9f174e407ff94
        .quad   0x257641d185373933, 0x084f412d73a2ac50, 0xadabb30962407260
        .quad   0xb826934d415e2fb8, 0x38e57cc6cbc80276, 0x110157fa8ea22fde
        .quad   0x66f09dd1c516c2e7, 0x6ede38505ce37871, 0x270f8cf61b936e79
        .quad   0x6948a804b5b2b5de, 0xa0b92a164716deea, 0x8d58abc73b8f82ee
        .quad   0x43a1962472bc0b6b, 0x6402ee12edeccfd8, 0xc95bb6b4f07dac5e
        .quad   0x6ef5c48d8d8ddf4d, 0xaddc3fcbae57f049, 0xa8570a2d2213329f
        .quad   0x958774291e0dad57, 0xc12e644c80885c51, 0xe5aeb47041957c25
        .quad   0xf5a67c090a3de22c, 0xbe50b32068dff9e8, 0x695a5afbef2ca55c
        .quad   0x03beb5c2e18f43f6, 0x0db0cea59702ff9b, 0x64af254c7d9dd9ed
        .quad   0x945cde6f230eff62, 0x5db82d2e48b4c063, 0x69099d78bd45752c
        .quad   0xa075a64e8ea3ab93, 0xd7d6df410f6a1e80, 0x42e559a6ba77f88e
        .quad   0xf3e85d602ed93ca4, 0x348e016149f0391f, 0xb911866cf3744b22
        .quad   0x4936b92d8fdd8c1e, 0x5b2e7678d10e8c43, 0x1b382617e0a7fa77
        .quad   0x1549da6845007c9f, 0x26368f3584d96fb2, 0xb3dc06e98e15e309
        .quad   0xec15e40016bb6c31, 0xcb379d95e060a283, 0xc4ca3d830dde0242
        .quad   0x270c4d73f61a4522, 0xda2c2fccdc7e3284, 0xdf8dcba8e33f78a1
        .quad   0x2c5bb9df5fab6923, 0x07815b445ef204ab, 0x16365bd370e38066
        .quad   0xa75c828489a5a0b5, 0x05edd4c1abc61cf7, 0xb46e6f615ffc1840
        .quad   0xe41d6746c4dc217c, 0xb3d70aa3419ec845, 0x039b43cad147dc55
        .quad   0xc2a969151f9387e9, 0x7e9f6a31505a8056, 0xd4b9ce0e3b9cd875
        .quad   0x5867343c29bcdaef, 0x48626f8dbf0565b6, 0xcb5ccd393fc3f3b4
        .quad   0x7b4bf3b9df561d47, 0xbd6e6ee3f42b2bda, 0x2f977294b88850ef
        .quad   0x76ed81916d93a075, 0x0d81f01759172410, 0x86397cf53c9eba2a
        .quad   0x1c51d2d598251983, 0x3d87bcefb22b58b9, 0x3966679354e248be
        .quad   0x908ad4608063e4fd, 0x398a8048a5d3d5e2, 0x517998023d2bd23e
        .quad   0x340eb9862d150d6d, 0x3cb720f65a9272fe, 0xd2d96773efea2fc3
        .quad   0xe66302bc3b25d808, 0x1d7f4e2703179e3b, 0xa35b4228b1bb7abd
        .quad   0x10919b99af0a01e1, 0xb12113c54a9e389b, 0x9a9d6df24022d8c6
        .quad   0x01b475eb023f6930, 0x716d9a761c309495, 0xaf59ba9bc8fef48f
        .quad   0xd63dbac903ef5946, 0x81801145182ff819, 0x9b7d421665bf5c10
        .quad   0x5e1910e1e7321700, 0x1830d91869678f69, 0x00795f95e0a37665
        .quad   0x5dcf961448f314e0, 0x7959ad85a3a0276d, 0xdd5a38b8cbbfebdb
        .quad   0xb4255eb37f025e4d, 0xb964561f9f045fd8, 0x9fa5ca657dbd98d2
        .quad   0x97f67f49853ea3a6, 0x7fdc540f3eb65481, 0x75e4d853d5abee95
        .quad   0xc3dc189b848bc1cc, 0x54b4b4c926f566a2, 0x279b77ade0c4b678
        .quad   0x1616ce118e2a0ce8, 0x6f85e916169bf3c1, 0x55fcb4f5869fd3ba
        .quad   0xda3acbf39efdca23, 0xe6f607ad0c70af4c, 0x99af17948c0d178a
        .quad   0x3957ff2aba555e13, 0x4a38b1fba1323dc7, 0xd4fb8cff423b0156
        .quad   0xda69ee0ef7e290c1, 0xe69615d7e2377d21, 0x8f0f23af62566554
        .quad   0x1f764a1b0ccd9e0a, 0x99bca24624b0be65, 0xcbe1e18a1396eaf2
        .quad   0x77100583138898ea, 0xa72571a94b235303, 0x45c715dd9bf43c90
        .quad   0xf71d8a8c5b4adfbc, 0x2b077ee2ee5dd898, 0x2046cd4a70a850cf
        .quad   0x301a550384fda91e, 0x4e4f82055bad980f, 0x75e7f32b1a86c4d2
        .quad   0xcec3c08dbfba47ab, 0x54b245e64e8e458b, 0x98d04e3c9b6cb792
        .quad   0x98723bf2802393c6, 0xc60324bcb73fbbb5, 0xe99981f0d93f7840
        .quad   0x683a7e40e390f04f, 0xaa5878929e993047, 0x3dfa9f383d9b6411
        .quad   0xfa684aabcb3bd484, 0xdae9bd5fc8bc4a1f, 0x2174d308c3f542ec
        .quad   0x038d0336c32f0868, 0xbb29fc8fa482db34, 0xf77158c551921c1b
        .quad   0x82efa08b7549be98, 0x9472e8d90d3cfc0e, 0x351b535255ec5ea9
        .quad   0x3079b3974d8bf106, 0xff6a49a3ab287dd9, 0x094cd85d34dd8539
        .quad   0x8e78eb1e0c0719b6, 0x6e046f2af48028d4, 0xd3c625c35d0f400f
        .quad   0xa89890fcbf0369d7, 0xc9b87117076e69c7, 0xcc9d50a142e5a7a1
        .quad   0xb1afef4fad9503b0, 0x4fe756fab226f0a8, 0x400762a15e626721
        .quad   0x6e67323818b10f91, 0x0053a0b225326874, 0x89a872f20bd6c970
        .quad   0x1cde549d21fca436, 0xf53fa8b8a297ae0c, 0x2939fad5959360cd
        .quad   0x579d35bcf30e7307, 0x8f5d008a84c5c9d2, 0x19e1c23b34b5dca7
        .quad   0x47d9d27deafdb3dc, 0xe2575254c3fc5851, 0x43317325344d57bf
        .quad   0x98c99108c2b855fb, 0xdf34d3943f0b8f49, 0x2715f2767391f975
        .quad   0x4e95e4c0ee04c0fc, 0x0ec43323be8c8f44, 0x9a8a57e5b0320d14
        .quad   0xa26c4ea6fa0b0306, 0x4929426dfea3a0a1, 0x3baa8fd65780b424
        .quad   0x9db657f4adb36d7c, 0xa7e0ff385732906d, 0xbefc31ffeb4da848
        .quad   0x19d7de34fe768269, 0xa2b2e0716b8d39f1, 0x1dadf95af7fac409
        .quad   0xfcf71603e63d0477, 0x534f3e9b2dd39701, 0x31e169d9727985ad
        .quad   0xe084ea81e1723786, 0xcc9701fbd6c033e0, 0x4c507b16bf6bf9ad
        .quad   0xb06e7b55a68360e8, 0xe1d6703ce5e37105, 0x6d3e1b1ef37687a9
        .quad   0xa1cdc0090ad16539, 0xe8a392af517fda84, 0x93775e5924cf7f33
        .quad   0x2a8bdeb93c979cc1, 0xa8d22ae812c90b8b, 0xc7f8dd7f9ab93262
        .quad   0x45f255acfc16d896, 0x24253a92473f97de, 0x612d449ed1d02559
        .quad   0x2797448ed9758585, 0xa6c39fc2a92b2e97, 0xaf3aac07cc7e3bee
        .quad   0xf6d09fae56da263c, 0xffad8f4fc4ed122a, 0x987a780ab50936f5
        .quad   0x256000bd95a28d83, 0x742de32a1c85afea, 0x14393e472686c10c
        .quad   0xd660df767b3eee66, 0x9723a9304e662317, 0x81313f3622b4617f
        .quad   0x244bd00a9278de78, 0xf9c3e955f94fddae, 0x743445c402539756
        .quad   0x541e54418e1bb17f, 0xd98a5e54b056f87a, 0xee19a85beed05584
        .quad   0x17e6707a0d8eb17d, 0xbab90ad10fd1c44a, 0xf8ebd5619b7eba3d
        .quad   0xb80e8c6c20705239, 0x666c9a8cef018627, 0x7ffe86ad595edb12
        .quad   0x3cb5a34c1bbbce98, 0xab7dc7665f67715c, 0xe7dba6e3f591d6a0
        .quad   0x9283e9dde754baac, 0xc1d97d9627e1aecb, 0xecdc491468ef2164
        .quad   0x88878b63829efa00, 0x4b3445573f5f193c, 0x527fee15bd239f24
        .quad   0x7b5b3b3db228e838, 0x16eccd5ea1cd9719, 0x6bfeab65bcd353f6
        .quad   0x969351045a26fe62, 0x6f0358ee4c35d966, 0x7a037f14e30875f8
        .quad   0x24f0078c1734dffa, 0x1903d8ba235701cf, 0x6942e5e594aa5848
        .quad   0x3e300494e0004c0d, 0x6a412cb5d17c679d, 0x5f032409612e422d
        .quad   0xff7ec84d19a37639, 0x7f1b021946644f46, 0x58a371a9bdf8ea7f
        .quad   0xe5d06cb2d3552f3c, 0x184e3052379761a2, 0x71e135741a44be63
        .quad   0xdfc99a438d268641, 0xe8c025d30b9e0946, 0x5b122d48152fdab9
        .quad   0xf76e7218cc47a90e, 0x80975541373b8bf3, 0xb5b29e90e5a056cb
        .quad   0x84bcb5533657f3f2, 0xa028f6c8656fd577, 0xb5ddedacd43d728d
        .quad   0x07ac11f09c8fc050, 0xda5327153e2e9af3, 0xc495d8c5600639e2
        .quad   0xcdc5e4f3ef004246, 0xd8deeacabd31d898, 0x28794afd0a94c1ff
        .quad   0x77cc27a025c8b26a, 0xc7c253367b22dc6f, 0xe426c8dcd080c416
        .quad   0x5fb4949946621361, 0x7ff4007156b97185, 0xd43eec191b89f5a4
        .quad   0xcf5e535c50f17e74, 0x37f9560855cb17a2, 0xd797d4d882616952
        .quad   0x0ed4cd81735e279f, 0x3ecb79bd58ba76c4, 0xf347b9aada213fed
        .quad   0x9226e058d428994d, 0xc07339f05ea326b5, 0x22493029675eccd7
        .quad   0xff70bb3b95d0e65c, 0x641e9005f0258b62, 0xd724cf3690f5fa10
        .quad   0xf7d68f558479fbdb, 0x62fa0219aa88dc99, 0x536bbccaf4be2900
        .quad   0x60fad6c5bb80b107, 0x74d46d07aa77caa1, 0x1146cbf901850f0d
        .quad   0xfaeb76c62c4f29f4, 0xbd53a1d708adeb98, 0x5a3a5b05f4ffa247
        .quad   0xd4f2496e76155ca9, 0x9357e46280f46596, 0x41c83c809a5c7f86
        .quad   0x8cb6c6528a9e0147, 0xa0bb271ae3820bc6, 0x395ecaebb5c6b3b0
        .quad   0x1ce3f89a5df982a6, 0x637962b3367a61af, 0x34017ba6a7b632ab
        .quad   0x0afcb0ffef38949d, 0x7f2f141c45053a32, 0x922edb8b5639085d
        .quad   0xe1646e9d1462ddc6, 0xa31aec39cda7c67f, 0xe11f2aa0e06bd1ca
        .quad   0x93d633c233b907c9, 0xf5f0e9671d3cb451, 0xe3e6eb1fd3ae3989
        .quad   0xddd14774048a88b5, 0xcc94741611d16215, 0xc37ecc5afd21a8f3
        .quad   0x498f55c3c208c887, 0x6ce7d7d1bbd7b216, 0x562ac1559169f27e
        .quad   0x503e2f57b701fa2b, 0x28cc4c745510fbbd, 0xb578f590dadf0061
        .quad   0xd09ef18f5b652040, 0xf7af5bc319d928ea, 0x5fb5679bc19aa956
        .quad   0xf4eacf6a6c5e5807, 0xbf9941844589677f, 0xa7807c4b026e5892
        .quad   0xaacf515fc443e7ca, 0xbdcfd589e77567e8, 0xa001cecf020b6115
        .quad   0x8211d547116274ac, 0xa80992caa05ed6d5, 0x41edaccb01d1655f
        .quad   0xd0a3f505f2dd278b, 0x795db4f95574820c, 0xfcb1495fb98b2d10
        .quad   0xd12a4d483a06226a, 0x70be6e2b7e35688d, 0xc1213482c11d3705
        .quad   0x366de35816d78929, 0x5bb0a094f13c6e28, 0x3f8147b889bc2f36
        .quad   0xeacf3dacc602c91d, 0xc09046ab0fb07fed, 0xad9bc144cb39df39
        .quad   0x6625c9e332e2fb5b, 0xfd80ccb7ba6fe270, 0xf30e8a1f2fd3df36
        .quad   0x1033ec528d1e4f6c, 0xc2a95bb7394008d6, 0xc29a7aebef81ad7a
        .quad   0x7402411b0d81003d, 0x89f7c8830c498025, 0xaaa041bd08757f22
        .quad   0x2721ea03ca1c6a8e, 0x9dbbbb467c0d8f60, 0x4bc9e6c59ed655fc
        .quad   0xc6a1193795b304f8, 0xfe4106de3a96cf94, 0x3919d5c97319efc7
        .quad   0x74326fb1881bec05, 0xd7140262adabdfc8, 0xcdb7995374f7f1c6
        .quad   0x08a7bcfdfaa6175c, 0xed7dd6eaa086bd16, 0x116b62eda98af95e
        .quad   0xed7d45db1a395029, 0x3d5f436fa959d193, 0xb45e0e6d1390a03f
        .quad   0x3469901e6d37ed5a, 0x7f743ca56615971b, 0x419b97b3d3619ffd
        .quad   0x95d769beefdf6f3f, 0x5f1d1d8e931ce1e5, 0x7e2d7f95b516a41b
        .quad   0x38f67f139d1920ba, 0xd3a5636e82e234cb, 0x53a04f1b8bb28b5b
        .quad   0x33b4f55010ef3f34, 0xd15e88311f0245ec, 0x7c25a4284e255419
        .quad   0x1f5d7e20c1bc1458, 0x7527e8c64a83d324, 0xddea15eb401b2f62
        .quad   0xdf3e2ed3e576cbc3, 0x4ce98ffc88c067b0, 0xbbca7e441c8050f0
        .quad   0xb257c4d673a0352c, 0x9018a6ad6414a36a, 0xf5edb24016a53351
        .quad   0x3096e25c23d7996b, 0x81ad4cfd0e04e709, 0x0441add3c6b931a8
        .quad   0x141827efceec8245, 0xbf0d857425c91f2e, 0xbb40011705ef06d3
        .quad   0x19a3650da7149189, 0x1618340d1b0ada27, 0x4bc7ca0d0149aeea
        .quad   0xa5134477029cfeb1, 0x1d9f07ed09cb66b1, 0x3d28f701c1f5088f
        .quad   0x4734727addfc168d, 0x15a4c220adb661a9, 0x2e2a27738b906727
        .quad   0x173fa2916d6ffb7d, 0x5c7399bbe35d002d, 0x1d898721030099f3
        .quad   0xd3d3cbf0bf068d14, 0xbf9b50d3a5912edf, 0x65352c549d02864d
        .quad   0x5f7379de4e94ba47, 0xcbc31deda94a8d2b, 0x67787f237536d410
        .quad   0xe7e2db9c1d000171, 0xe1d3c0ea5d22bcd5, 0xa940373a123d7d6c
        .quad   0xa4d93947c9d12a87, 0x4d31e344eaafc844, 0x0534bd172d35898a
        .quad   0xa335492984fb5a8e, 0x2296afdaf4a8a8e1, 0x1dc1c22c62b5e9b0
        .quad   0x65ceb046c16c9a97, 0xc186e795b81fbf4e, 0xc25085f67e68cef5
        .quad   0x1d4a0db91609d2cd, 0x4b8e2feb532575ba, 0xe1162596403e0794
        .quad   0xd8bc142ad1d51c64, 0x4de55487fd902f2d, 0xa0aed8594ca02e7a
        .quad   0x79293c0a1a736ab6, 0x7bb7ae15cf9be282, 0xf599639bf7b2c553
        .quad   0x48a9e98c0e92fdcf, 0xfa4dd562d91c2aaf, 0x7f20839ee0501161
        .quad   0xfca0208e2235ff2e, 0x9c752b22c9336f77, 0xe7ba03a229c5f70d
        .quad   0x6c1235de71ea986a, 0x8681ef2ae578be5e, 0xd5da99ed4fef8034
        .quad   0xa45053a9724f794d, 0x38a5af8747b40ad5, 0xa4a4beb37e29e8e5
        .quad   0x0a57c7ad7bc8e88f, 0xb13bb510e5b2ef2b, 0x88236641abed044f
        .quad   0xc52ab55b2d7d3a05, 0x80280db716576054, 0x477012706e627d98
        .quad   0x62b5e1af5df62dca, 0xa0a9a37c0b78d57a, 0xc133ee5c0610fad6
        .quad   0xaf34fc5266c367df, 0xb2dda943f9c3dc37, 0xe43c8970597ec56a
        .quad   0x070c9e42b2335331, 0x3c054c75cd750bb7, 0x091b84ddedda2164
        .quad   0xc80d5e411a0d098c, 0x104677c0f7b8916c, 0x7fbcdca08fcefdf1
        .quad   0x846da430ee2f2e23, 0xb12a6290c9ffe42e, 0xceb88058b186eb8c
        .quad   0x8270a81c2333d819, 0xf6afa7e0e0741d97, 0x24b0bf4ef0618d80
        .quad   0x37ed668e94e36baf, 0x27b8e2f74cd70d71, 0x5da81624b49c36bb
        .quad   0xa66b27e1df3b45d0, 0x7d47c4d56dd9b200, 0xbfecc3eed0d4aceb
        .quad   0x5fdb2078b9a89356, 0xaf96e45e40737dce, 0xce0e6914044f9248
        .quad   0x6e70cc3756a8db26, 0xc532f83c50bf9bce, 0x584dfe409635feb8
        .quad   0xd19f3da30c5f8d01, 0xc1c2bc846871f6c7, 0x6641763960256487
        .quad   0x35e58ab8424af04b, 0x834c83c543d762e0, 0xf4dd8fe53b81ba61
        .quad   0x9dd84c79f18ccea4, 0xd222cb95d1825d62, 0xfef730ed5d856ba6
        .quad   0xb31e8b84b2a0e147, 0xf0b057eef8900c56, 0x081cb0ec7724bdb0
        .quad   0x47a12d968cd96e14, 0xbe1b747e759e8887, 0xbc974eab5bc5b4ce
        .quad   0xd96ddc24aeb1ef43, 0xa6826bf319cb827a, 0x342f607954a882d4
        .quad   0xd0db0ac3137f0b82, 0x32c541264e6b5f03, 0x41b8da88bf22867d
        .quad   0xda4ed5898c144683, 0xf72cb38e144b706e, 0x7042a4f8e011261e
        .quad   0x0ae40436c32f1d58, 0x34f7779c124f2a3b, 0x06b9d0f69a8f60bf
        .quad   0xae5946f95470149c, 0x59a62771cdae8308, 0xc40bad9934764863
        .quad   0xcb879980fb260f11, 0x273328ad382debdc, 0x5cbc8ccdaeb257d1
        .quad   0xc4840922101df515, 0x6be065ad67d04a13, 0x94b8d7e163bf8b20
        .quad   0x3cc5aceb438f0cf2, 0x4407351f5fd2dc47, 0x6d10680048960677
        .quad   0x37e215550ae5604b, 0x115f3eced3e7e854, 0x66bb0762e99515e3
        .quad   0x5853b767b0cf328f, 0x8b8bef4677d19be7, 0x303a14701f70deec
        .quad   0xa6a7ab46929a6b39, 0xceb04095487b3b4e, 0x6ece45257305fb20
        .quad   0x133f0f08b1e8d8c0, 0x23732515bdd9a35c, 0x0a59d63e3ad0fb30
        .quad   0x5c526e19fbc03486, 0x4e859186c59767b5, 0xad91d072ecc4a54f
        .quad   0xe2a1e23eb9661e05, 0xf95f2a3dd3ddd4f8, 0x10009abf318eb768
        .quad   0xd27e93454a3416b4, 0x05763613e7ee301a, 0x1846a13590c542f7
        .quad   0x8ca8250d938fe423, 0x15f2ea50c42bf0a4, 0xd44520d679b0d42d
        .quad   0x5655d5e3a7849a85, 0x149e939033cd6ce1, 0x40c772d499ac0c07
        .quad   0xf7885efef37333f9, 0x529d04a11c226df3, 0x9e94d0df07c7a2b1
        .quad   0xa4ffcf544db94d00, 0xa3608d979c690f37, 0x6b829622211af1a1
        .quad   0x1227b64b3ebebbcc, 0x8f47a74bc5994491, 0x630dc23a02fc55cd
        .quad   0xca9c6e18d744c8c1, 0x3d0847660193def0, 0xb2a21328a5a6e605
        .quad   0xbdf77652f1333fa0, 0xd8608755cc19f941, 0x42691cc266f2c343
        .quad   0x53668c5ba054d2eb, 0xc7cc01294d92cb1d, 0x8370e0154687ecbb
        .quad   0xb2cb36843ace66c5, 0x088f699056ad9138, 0x31cdbf8b9f9f7067
        .quad   0xe0d1336342802917, 0x6c2354a479ae4992, 0xe1b932329293fd9d
        .quad   0x3493f059d1dc3f45, 0x34cf1e05a323b0e5, 0xaa3e4f132c854e66
        .quad   0x1da660e3f2ff9e95, 0x06da46a8ad8c187e, 0x92b13acd8e4350f3
        .quad   0x82b326b27f8e93ac, 0xf973bf3a773473b1, 0x9510451a1cb73bea
        .quad   0x7cbf6b997a4d9f78, 0x1e23b01dbad9c8f2, 0x643847cd957a86b3
        .quad   0xa7e169a744983a0f, 0x51933ac931ce7a76, 0x715cfee2d622196e
        .quad   0x2ae50d6b3583c62c, 0x4422e3a631c3fd38, 0x109669298024cb9e
        .quad   0x3bc1b08c901be63f, 0xb4ed0f46fa652eb9, 0xcc83b6717473df1e
        .quad   0x72871266c7087ba5, 0x424eaea900f5c61f, 0xece9a34b22c46928
        .quad   0x467916df69f7d362, 0x5f31c3adf1205aca, 0x9a3c73831ad8c553
        .quad   0x065469eb5381e64d, 0x6d3fbacdfe3ebeb6, 0xd1ec1d894697a9d9
        .quad   0x77a9a3d5aebb6fee, 0x7d3b3703bfda02e1, 0x35c793d980fd31f1
        .quad   0x268a8588c5f005c8, 0x84de3cfcb0687332, 0x6961a1e0f33df7aa
        .quad   0xfd241ac2d7f61c5b, 0x9084aba2f9541f9e, 0x6364f2abc6e2314b
        .quad   0x8436af818fb21b65, 0x4b5ef5d7fa7890ee, 0x9da25c82548fedf7
        .quad   0x81830d6abb8e47df, 0x617d1b179240b8ca, 0x7962e58f814cd4d8
        .quad   0x1db454f4fad86bef, 0x3c825cb2ba2fbba6, 0x3b844ddd229a8071
        .quad   0x357dc9d72871382a, 0xca3bb883ee7db21b, 0x790ed62e989616bd
        .quad   0x74bf80e32e1ae518, 0x20043a873c690afb, 0xb2e3ab0d3d2d7845
        .quad   0x451cdc46d873b326, 0x27e142d4abf7e2ed, 0xdd1cd9463761dbf2
        .quad   0x64fd7555d3e68ce2, 0x64e0e9cfae794a37, 0x98db89cbcb5fbb12
        .quad   0x3f4cd72d5d5f4896, 0x8fd4d1bf3ecb5dfa, 0xcab800656cb95713
        .quad   0x8b52ab6df1a97f69, 0x52763b26d2320472, 0x294ec5a937c9d0c9
        .quad   0xcb14c93e5546a32d, 0xe53d8698bf287aba, 0xcd79b01018af7ced
        .quad   0x0ae532d0c12fbec4, 0xfccfbc5d40911f52, 0x2c3b30eb7f0a16ae
        .quad   0x8f55c8ec006ffe74, 0x230cd110a53f69d0, 0x5cfd93a2bbab0e79
        .quad   0x91a9973914e536e7, 0x5762006232daf63a, 0xad7364a3fe135abb
        .quad   0x2a895039fe3d2bcb, 0x10aac8a0c2e38329, 0x90a2be6504e0ee8f
        .quad   0x3440e2033af538d4, 0x9fcdfafb3e23ee60, 0x63286e59b0c7b6f1
        .quad   0xea9980bf553de3a3, 0xe59ec532a51fa0d8, 0x900b7a1a26cf0408
        .quad   0xc63a1367af305369, 0xf5ff73bbf8aba17f, 0xc6318246e6d2def1
        .quad   0x20b1cec96f82f060, 0x189de87ff6e8cdc4, 0xde865bd8c6bef0ec
        .quad   0x5560250c4b1ca3e6, 0xf77b4ea52711e6f5, 0xb313f7b8db98043a
        .quad   0xe3ef2e0e92e40343, 0xaf3c8412ff53dd02, 0x98876d2f6cf82a7d
        .quad   0x3ed19998754202e1, 0x30ec7b8284ffeb2a, 0xbba16798be247146
        .quad   0x3660707437613d5a, 0x30c1d5ba36793f22, 0x296af20cae7e19d3
        .quad   0x3407b18ca3851a94, 0x1db4a68c1cfc1947, 0x54afad11f8d7d8dd
        .quad   0xc247a9161864c43b, 0x6004c4155d97bb04, 0xcace157c33ea1c97
        .quad   0xbf97ba42289f64c9, 0xb83375c5be6cec2d, 0xa61b9c0b0631fe7d
        .quad   0xea22ed349e2e3072, 0x95ce04c629928d6b, 0x243ac882b4994514
        .quad   0xc95694f307f9b2d1, 0x0c0c46c8b17b0829, 0xaf2bed529f61a003
        .quad   0x6db7a68088bdbae0, 0x55e3c929d39843a7, 0xbf1ecb0f781fdd86
        .quad   0x1647468efd012dbb, 0x938f77332e0950ce, 0x9b24a2081a6a8c8d
        .quad   0x94472d383858bb11, 0x32df23562c20369a, 0xcc31f752546cc3ca
        .quad   0xf1f4cfa92035da76, 0x3e274e44b9e28d74, 0x38312e6fa6996a3f
        .quad   0xcb7c3e1bb888efc1, 0x135cf28997d698c8, 0x571959030a0d8087
        .quad   0x3673de14b1c8a283, 0x2654af9ac49357d4, 0x6260b027046f4309
        .quad   0xdd01eb5a77d6d125, 0xf2982f4d7ca63fd7, 0x464fc1f5274be4d7
        .quad   0x7dc4596b3736eb7c, 0xc0c8a6143a539fbd, 0x51386a82f82e0ff4
        .quad   0x583fe158d1307051, 0x1db08c8dd1ab918e, 0xfc31e6e3215c75d3
        .quad   0x111c4dd35db254a6, 0x2ba69dd4820c857d, 0xfb253d76825d73f6
        .quad   0x2170d630a6261a49, 0x7b075b40e7a24e29, 0xd6d1e528190e9fe7
        .quad   0x074087ec805f042d, 0xf7bb5bc28f3aa68f, 0xc5a61dc0b1eeac12
        .quad   0x4ed0063e913d1e3b, 0xc8045136faff8138, 0x08d16a73cbbf44be
        .quad   0x2c2ea0497d74f620, 0x213dab11f64cf007, 0x9f1204dc5248a044
        .quad   0x7a78791a37256e00, 0xfecc533b04b8c4ba, 0x33d19d046e991115
        .quad   0x0be8930599605609, 0xbfde99a270257d87, 0xd4551568cc704c42
        .quad   0xca63777e62716e7f, 0x2d5694d9097026f2, 0xd2e09a5bcae087a5
        .quad   0xdda4ba2ba420b614, 0xb6f1b44499276b82, 0x2893df32b1fd34da
        .quad   0xb2a8b84a43e192bd, 0x99d0770789445df6, 0x1f23549d40818cb0
        .quad   0x66322fc2aea398b0, 0xbb62e65558e946d1, 0xac5487b02ddd7897
        .quad   0xc1e0e2805acb9724, 0x218c859d8b63bf26, 0xec668bedbbcff8c6
        .quad   0x6a3620ff0d2da683, 0x135c145040b01ca2, 0xccd66ba19fd981f4
        .quad   0x8e33ffa463f0ba33, 0x1f6ea8b5795cebbe, 0xa426186e470cf43b
        .quad   0x59d954c057d75637, 0x2c97fab2d3dc0e6c, 0x085dae8fc76b9d7e
        .quad   0xb551467202444401, 0xc2ea12b14da7becd, 0x51840bf882e686a1
        .quad   0x5463c851fab3f841, 0x5877e9dcf2741747, 0xb74fdb92ee61b764
        .quad   0xf11673e2baadc75f, 0x707244c99da30b36, 0xbde26be6b36dfaf4
        .quad   0x71369ca6714a3bac, 0x6d1526f19094f946, 0x9890b203fa2c1d7b
        .quad   0x521c5da09fbf2b8c, 0x094a0e44eeaa6d5e, 0x65e40a13eb74d3dd
        .quad   0x9406d75844792707, 0x11e5a3091e44835c, 0x1d75b490dc1f63b5
        .quad   0xcd593b788bc399c4, 0x5b3011f3894132e6, 0xcfd9fc9c2f06901a
        .quad   0xe18defa38931e2d7, 0x87412ec514c89c48, 0x4db899a7cf2502cd
        .quad   0x1f61f1177cf89dd9, 0xaf2f8e3eb1628228, 0xd0f0250c0e04b249
        .quad   0x45da67817823ab34, 0xfa36ffa32f83c280, 0x47213154d642716d
        .quad   0xd5f9459258ab419b, 0x30344e4089cef1b6, 0x31c5d3758f657153
        .quad   0x625c924c1eb5e22e, 0xf5f1ff3c8b4ea53a, 0xe453d64a9e57fb33
        .quad   0xc9ac9c1499140182, 0x256da4f09059218e, 0x72ba311b6cedcf55
        .quad   0xbfa8d3be9f5ed1b9, 0x9cee1ceaef40a102, 0xcc653fc9c4b9b039
        .quad   0x077a5074e93d9256, 0x5f8a19c3170c9b52, 0x28a2098ea9964621
        .quad   0xf5034e2df2bc4b2d, 0xdd3dd1434cd379ab, 0xaa08fd222587a85c
        .quad   0x260c8216e6d9b9c3, 0xdaf4fa8a047fbc74, 0x177491f028957be1
        .quad   0x9319030d28f4f521, 0x8d86f129a22ea0ba, 0xf3464546cfaa7a74
        .quad   0x883271764003f4c8, 0x0ea0a797cc31f175, 0xa0052b0b5718c7aa
        .quad   0x1c3431980e5f9b8d, 0x287ce06068235151, 0xb7751f1246764259
        .quad   0xf3c111e146c5e279, 0x61c1dd43a8dd3546, 0x77145ba663838b3f
        .quad   0x4ca7e5239a5e2bdc, 0x0e5ac9afb8d9fb0b, 0xb0bfc826851afc21
        .quad   0x27818acb3debd3e5, 0xffb8e91e9f4689e9, 0x002f31e19c628cb0
        .quad   0x5301ccd13adbfa10, 0x480162568b4d0b5c, 0x8a4af63e7ad29cc7
        .quad   0xf057cd304cd4df81, 0xb563e1a3d71648c3, 0x83ac81c2ba89add6
        .quad   0x4d0f390d6915c758, 0x63864ccef1eaba00, 0xd891401672702b25
        .quad   0x4541136dea7f4a64, 0x7a4f222e4ff70407, 0x10783507a540dbd9
        .quad   0x8ad91145711bcef2, 0xdc77a7b70d23459f, 0x47286879d5717476
        .quad   0xb01ca485b4d8f53c, 0xb4b159c34486b183, 0x9acd501369b0f86e
        .quad   0xa4dfdd80346ccd18, 0x7a984cd8b3be92fb, 0xfdfcf702fb56e387
        .quad   0xc504db0e9e5dff79, 0xdea234fc31f2659f, 0xb5c90f99e91b691e
        .quad   0x79994c5d6993c861, 0x85cd91364297c745, 0xcee8bae2731e0235
        .quad   0xd5c1c5bd6978444c, 0x271d5c6fe2a20a12, 0x9b9caf210cdbcbfe
        .quad   0xc1bb7c8d7b9dc6ae, 0x0fef53397a134af2, 0xaf0aa525b7b12b95
        .quad   0x1fc02394b28a006a, 0x69cbad77a60b3675, 0xc0922557ae6e0b44
        .quad   0xccd6707ee5caeb19, 0x5f662c6cd8a8a0e9, 0x2b86ea6e7099b770
        .quad   0x27e575325ecd436a, 0xad77502446aabdf7, 0x956616393f95bb13
        .quad   0x39900431a553925a, 0xe0d1d9c0bb9ac25f, 0x1c3d3418a3cd3091
        .quad   0x17fe3251147451cb, 0xb2014652f4b8f859, 0x3d3eea8d49dcdee5
        .quad   0xc095200026fbf11e, 0x1f95a33446297629, 0xa5007c4d9e05d043
        .quad   0x97f9ea91b8005d08, 0x7ea14113fa8054ab, 0xf21d94af7fe68f20
        .quad   0xc6ec9d51bfe85073, 0xfa4c2445d4049882, 0xa84d30e98a2b8849
        .quad   0x5db7eb799aec3f41, 0x72006da7e403cc3c, 0x82a4470a3ccd46fc
        .quad   0x8bfa936ab60e3f54, 0xb595a9cc0eeb5b11, 0x00752d33138249b4
        .quad   0x8321535df3bcde74, 0xcc64c78b5350cfef, 0xc073c6da28c9cab3
        .quad   0xddeed4c8f531b6f2, 0x72038604d8d5ef4f, 0x8424205dc9ff2341
        .quad   0x03f93e8d1324f8a7, 0x7d041499ea1caba8, 0x582b4fd6d451ac05
        .quad   0x4d93c7c121bcd06a, 0x834b04b24b9c3c2f, 0xfe4e874ebf1e0275
        .quad   0xa46235d4e5d18ab0, 0x4db88047a88dffc7, 0xb2edc48f56a929cd
        .quad   0x0f8a2f763f135885, 0x94e70be5cefb3183, 0xc84cffa390bec278
        .quad   0x3f606b2ee825c79f, 0xd75ff323a4017eed, 0xf67da22008cf6de7
        .quad   0x74c1ec0e1a971684, 0x16497c0731e9d732, 0x26d7f373bfb3a1fa
        .quad   0xd7823eb128402275, 0x80ff3a7fb87ae4f4, 0x512888538ada3a33
        .quad   0xd5a11002ff1059b0, 0x8491d74c668d926e, 0xd00f7e7faab08882
        .quad   0xee1c812f5091da23, 0xd7991afa0c82cf3e, 0x47b90cf3b592994b
        .quad   0x523d8477fedda5bb, 0x6e6e021073009799, 0x0af868c16a148c5c
        .quad   0x8065a03399eadb87, 0x75b357128a2196bc, 0x7fe1f90bc45d0157
        .quad   0xc70f19e19e26651f, 0xa5d1aca112059041, 0xa4b0b10979d7c5c8
        .quad   0xe3eb621406dee6c4, 0xa9b36c0555d1b7ca, 0x97004f7616e1bc48
        .quad   0x587781fc258bb1bf, 0xefe8926d4ea96ad1, 0x0c989232e97e293b
        .quad   0x206819318670329b, 0x2182d0a240302923, 0x09da83a0fffd13a2
        .quad   0xe34cc4107cd879a8, 0x0de053ca062bf0dc, 0xd6fe4eaebd5f4e1b
        .quad   0x4a68101a1d8ff633, 0x0e1de35d1db1ac0e, 0xe163161362fcfe2f
        .quad   0xce43a119bc3e06eb, 0xad7b6d352c029e70, 0xfcb71e5fe67aac9b
        .quad   0xc0aa02ba6d525979, 0x2a3d439bfa8c1e3b, 0x2ac347fc10fe8a6f
        .quad   0x1b7206d30ab35f48, 0xba2d77342cb324b6, 0x14e44a8b13ae284d
        .quad   0xedb0cb29b8fc1add, 0x9a5000d9cc4febba, 0xf9c0548e7876b74d
        .quad   0xcd0326c733abbb3b, 0x5ae6a6ffd77f4668, 0x81841d5360ce8ae4
        .quad   0x9a81e5f5efa0af63, 0xbd87c060861cb06e, 0x542e4509f06abca3
        .quad   0x1e785cf276b89c9b, 0x65c9089bceedd9e3, 0x3a827d1c68eaa81c
        .quad   0xc31e53049dcf17e1, 0xe0934728dca1c5a0, 0x591434e1db9e49e4
        .quad   0x42f2f876264e7769, 0xca5f7e12767f54d2, 0x533536c67cb11298
        .quad   0x679233c0344c70ef, 0xaa1e53a4549c9207, 0xcb386c16ed7dab90
        .quad   0x83b441d22df492b3, 0xfcb0504b841245b9, 0x7a84c0c7890b15d2
        .quad   0x195b693beaa473ca, 0xbf8dbe31f70aef9f, 0xc87ecd3106f6f689
        .quad   0x6f3aa79409384f07, 0xf3532f44ab3e2189, 0xf996b56cd0f6fd7f
        .quad   0xe8183098e7a1ce9d, 0xfb8c93bcf284a66b, 0x1ddceba3ce00dce9
        .quad   0xd2221e9c090f5dc3, 0x558efd45c4210ff0, 0xd3e9d854a287d084
        .quad   0x720a28c0eb0b277a, 0xdc308ee647978c85, 0x8be929e369270d9e
        .quad   0xbdee39873f674afb, 0x97406c6a63321c53, 0x586c113b355f0756
        .quad   0xf3ef8fcf237a2e87, 0x1a9fab3835517d10, 0xfc54216b32f10de8
        .quad   0x7d46d1a6c03dc7e9, 0x08790f043d71bd45, 0xae5b829842d76593
        .quad   0xcdbed545e057724c, 0x88fea49e5dbdd69e, 0x18f37b65d41f2b52
        .quad   0xfc9e194af962596b, 0x8d1053efb0e41193, 0x079868ce67403937
        .quad   0x3375872666a3c858, 0xf81e6385f8656858, 0x9ca0e19910692744
        .quad   0xbb31af4ba4605887, 0x8f681c2275e8f6e0, 0xe8e56894263012c1
        .quad   0x1cb66266122f2b96, 0xb5f42adddbfdbd29, 0x89b0b4ee04bef656
        .quad   0x71c62b30cf9b8099, 0x8df6073753dfe758, 0xe6d6e01c233e4808
        .quad   0xdd876ebadafcbbeb, 0xc66e4d215fd4afcc, 0x284c2410e766b369
        .quad   0xdcc822ec28cfe100, 0xd5baab4b12c28621, 0x2be1da941b28528b
        .quad   0xfebeefbdc6ee6687, 0x56340e8156f341cb, 0xe14c56445734e805
        .quad   0x7fb3ba5102cc77fd, 0xa49cf21dd7f5c5aa, 0xed01a2ad55a7f06f
        .quad   0xc09437b6251c3d9c, 0x87d4055ba643af42, 0x1b1a91463dc31f0c
        .quad   0x28f49413e22012c5, 0x62c50f9ad4361048, 0xb78d2bdeb2d9dd7e
        .quad   0x259d331a5d1ded65, 0x9bf9aa1f2c8f1e17, 0xe5f6fc343510517e
        .quad   0x08ed65e773a6ebe8, 0x7c2f49c94260ada5, 0x0ecfa4f506a50e48
        .quad   0x41769d7def07ed26, 0xa0db121436543a20, 0x37779f93fa5cb4f6
        .quad   0xe882e659266ec305, 0x914c6713bea36484, 0xce7e4995802b1687
        .quad   0x4575f7d17b954a97, 0x314b57ee739cc75e, 0x6f57007dee8561e8
        .quad   0x80149af7ee7f9bda, 0xfac3c69d01eb960d, 0xe8c2d25c6c643177
        .quad   0x037c2697ece268fe, 0x8a50e79474ead94c, 0xfd26316b15a20f0d
        .quad   0x4a4e101ee19d21b7, 0x94f2bbb63a14138c, 0xb786293102217e05
        .quad   0x1a123fa0c648e3e7, 0x25750f371680bb2a, 0x2f9109257f363f9a
        .quad   0xccea148215bc8378, 0xe746febf006fe9a4, 0x000e3133aac01e02
        .quad   0x3ddb9de4be85f0bd, 0xdc9fae3cf2ebe178, 0x44d102bd0db78aa7
        .quad   0x6890c1e3eab0b5cb, 0xa69a3e3ca868dc40, 0x506011489f2de07e
        .quad   0x5d28edd60a8a37a5, 0xaa1cbd748e834471, 0x6767f9ee4105fa8b
        .quad   0xa44fb76619f9d6e6, 0x3b4afad70ea281b2, 0x3265c055dd53655b
        .quad   0x3d9d2908cfa43082, 0x983f12874e43db6d, 0x18fb3483fb684eaf
        .quad   0xbbf45235e23ec205, 0x28c1e324ffd14045, 0x0c18d8ed318e6327
        .quad   0x06bf35c70cc8c465, 0x089318c864fb409c, 0xb510771064ee210e
        .quad   0xc05a81168c1bc582, 0xbe55c290e921b9c4, 0xbb6e0176fe516136
        .quad   0x4653c5f6dfafd535, 0xd7d998c05cbb706a, 0x270191f9db1022e3
        .quad   0x5e8f25826dec0c3d, 0x61c53395192a5d52, 0x6d2b32eacb371f89
        .quad   0x255f396cd6ebbca7, 0x34878897cbcacdbf, 0x1cfe240383d45f81
        .quad   0x769fd75203c33605, 0xba62ab8f25892454, 0x9a2d78523931c816
        .quad   0xaca6c6936bc15094, 0x189c5b140f3ae12c, 0xa068076569ed9772
        .quad   0xab69969bf1977d53, 0x51b4449cad6ad1f6, 0xc5de55f253776c30
        .quad   0xe2f563d68145442d, 0xeafd315d8907a297, 0xbe4ff01dd7aae9db
        .quad   0xcf012d39b844fb8b, 0x6f558e306d8d4659, 0x8a439d93ac79d647
        .quad   0x065be252e3c41e74, 0xe68bcd45b73c2298, 0x0f062a3e34f6a5af
        .quad   0xec8b8ba500c0843e, 0x2a1657624c730b49, 0xea198222b3acbb3a
        .quad   0x4f4c00a533716cae, 0xce25b28c5f75eba2, 0x3c614d52032fce5d
        .quad   0xa3918c569661bc5a, 0x4dbe3739acdb957c, 0x42544f8405f93fee
        .quad   0xb669567815d9428d, 0x276571ed0a906149, 0xc19a4e58e0db6111
        .quad   0xc2c2ff1177f2b3b3, 0x31f7cb9446428840, 0x297646b24317026f
        .quad   0xcf421549cca713fa, 0x2aa55381d0bc965b, 0xa93c6c838a1020b3
        .quad   0xfaef09fae67ff9d5, 0xefad563f0d705ed9, 0x3c181f364c24ad4c
        .quad   0x2efa2aa233dd4911, 0x8d306fe08f3f0460, 0x9354683c6fad108d
        .quad   0xa48d4878cd5ce9da, 0xbf08926c1636f93d, 0x2aa2a937df6a69d4
        .quad   0xbdfea04621ff5bc6, 0x3c7745c73b777c27, 0x09c8f5deb13d55ae
        .quad   0xc59fbefb85c97b63, 0xf9c2d8c54c4f6906, 0xaef6e9f0ec7e1403
        .quad   0x4f499141d50d60a5, 0x512d874bc1bfa735, 0x5baa0de6df4d8a9f
        .quad   0xafae67c7035e8c3b, 0xc1fc0ff33e4f382d, 0x643e2ed638e19423
        .quad   0x2d37d37000cf479e, 0xbf825584e3acb706, 0xd6f33102faf5cca6
        .quad   0x133cdbb582e3f6f8, 0x97d95c76aff1face, 0xfb6ed58f453049e8
        .quad   0x8184f98964a35011, 0xa12946f7a4ef09f4, 0x6949b2a77c1908df
        .quad   0x3195f67cea4ffe53, 0xb363350996a4c418, 0xec789e609bb3abb0
        .quad   0x282fae257bfb890a, 0xcc948eb3c55caa9e, 0x21770de3e28d2e29
        .quad   0xa2533975d75ddaec, 0xdeef4b851ecf6efd, 0xc60485f43613f29a
        .quad   0xf17515f5a4b9e1ed, 0xe86844754d53e14e, 0x4828dcba8014e87b
        .quad   0x642833c6e7910156, 0x68610c43f7000a10, 0xf28c028dadeaf74d
        .quad   0x0de4369708a0073b, 0x8bb573bf7b57d052, 0xb24320793312c295
        .quad   0xe52da9abd347e155, 0x623f8b7b1670629e, 0x15bb58764160c6eb
        .quad   0xed482530003edc81, 0x373ff503a7c17ef9, 0x7b2e71c7ad905932
        .quad   0x101a49f29a4a55f5, 0x8711e8332b2c18a3, 0x93b3c127a8617f5d
        .quad   0x6671967676cfc461, 0x47d8d17d405a234e, 0x3b52b326376b0057
        .quad   0x64afc81eaf3c5764, 0x8c9c36f5d060395d, 0x30d8a2d74ccbc12c
        .quad   0xc4214792482f431d, 0xdc7d9d5b4eb8637c, 0x18c52d24c031f40e
        .quad   0x57014cb3de3defa4, 0x5be288b077d9ef1f, 0xb82deba168cbe770
        .quad   0x3e9a316d611eddff, 0xa10408b9b7844f43, 0xfccf2f6efed922b7
        .quad   0x9cf939c62e1cc209, 0xbe8e474084a48a51, 0xfb170063384ff82f
        .quad   0xa7643e454cf2d893, 0x63217f0e0b0332e0, 0x3108cd36751d7575
        .quad   0x9feacfe70d4065f6, 0x00613489e6dd4877, 0xf236a7d05c824b6f
        .quad   0x42e9d240a70f9e13, 0xb18d3756187183c5, 0xd90706155b897fc6
        .quad   0x8e1092f0938cc956, 0x6a5bc5c000af6bc9, 0x628f830edc1ed2a6
        .quad   0xd788a6e4e9744fcb, 0x999f354eb3bc9007, 0xa4580b03060b4ae4
        .quad   0x89296f25411e06f5, 0x972a076506d9a7f4, 0x939b5bf4062fa7eb
        .quad   0xf2163be2359fe274, 0x28774a92f8492ff5, 0x31852c3402b26af2
        .quad   0x30de6d791dc17034, 0x60bd7bffbad1d99e, 0xbfb250e9333ee314
        .quad   0x0f9e23dd6e64a391, 0xcd31fc860a1bc8e1, 0x95d0c0e6e7ec02fe
        .quad   0xe7b410a8964a0699, 0x8a6ba748086a643d, 0x20b57cb177db0355
        .quad   0x84e10736ea873425, 0x06a98bdbc0be68b2, 0xb4fa377639f67134
        .quad   0x00dd3fb5cfd60cef, 0x3cdb8ba322a77a58, 0xfa14a0c3affdff38
        .quad   0xf2e031449ff02e3b, 0x9fba287849d02f93, 0xeef7e86a48fe7c98
        .quad   0xcc04dd92635829c8, 0x0d02c7058f5150a4, 0xa752e38f48e08c42
        .quad   0xcdae29bd58d55e38, 0x5dd36102baaa053b, 0x0f9f24406889d905
        .quad   0xda0f8ffd4a48ca63, 0x3378ab9f9dd63a08, 0x0a25c8878ef46399
        .quad   0xbf51f6924a9cfad8, 0x1e5533c0136d6644, 0x42f8fe127e59cfb7
        .quad   0x5b1cbba0fec1d71e, 0x3c76df82bf2556f9, 0x77d0643484a08860
        .quad   0xbd453259aba9f688, 0x2fce3f53e9070894, 0x05e7bbfeaa68eb34
        .quad   0xb944d5dc3285cc61, 0x21c4840b18563fd8, 0x741da760dbba4a62
        .quad   0x994cba00cfc4ac67, 0xcf65fac03fbe073f, 0x3048fa74672fdb61
        .quad   0x6df00df760bc5aad, 0xe38e4935f7521532, 0xbecd55d92ffc75d8
        .quad   0x7c8e747c7e199c6e, 0x22e5d7a3282114ed, 0xe34b2e88a97b4741
        .quad   0x34a68b4b0ca7fcc6, 0x3bb960d814416dfe, 0x6bc041ef11238061
        .quad   0x0b183ea55cfaaf42, 0x0e4800044e857787, 0x8477f56db6914e61
        .quad   0x42ad09edd076e69f, 0x0832ddb5953ed8e0, 0xdc6ead855739ca76
        .quad   0xbc47699a09ba533d, 0x24038b6ba445907d, 0xf13cb5ec1c6343b0
        .quad   0xb05e24782c492924, 0x5f5a039a352324ee, 0x30b2409fe334957f
        .quad   0xfafa4ccad14442a1, 0x2ade75e38e58c457, 0x4826894853740f5b
        .quad   0xd13e37077c8caf91, 0x7855783ddc24a30e, 0x1e53ee64e8c6e0db
        .quad   0x96669aca310528e2, 0x84473eb6fc9d4e47, 0x5e05cd54dcc45e34
        .quad   0x8d1ac77b1f7e5693, 0x3e177290a8eabdf7, 0x0c6c9b3c034123e5
        .quad   0x9596b996e06a4563, 0x11d390a226ccf7c1, 0xfe3abcda2bf7adbd
        .quad   0xc3c81ebade46884c, 0x8ca5d068b5407cc0, 0xe6e552f382c9fcba
        .quad   0xdadba21dd45ede9e, 0x4825629adfca55d9, 0xce61b9ab794beda2
        .quad   0x5d60c8be5e74e487, 0xa1a522b07228f52f, 0xec457652401f980e
        .quad   0x97fcbbbb43e587dc, 0x03cd5980003fa64a, 0x43a84f9bd38eb297
        .quad   0x78ec94f04b130ac9, 0x2464e2fa4ac435ab, 0x67ddddce26ed19c1
        .quad   0xa0fd1005eaf50c1f, 0x11249396cf71e131, 0x5bf0abcf3a584d31
        .quad   0x3f6e7a03b1e08f39, 0x0c3ec55cd2a9edc8, 0xa058664d8a244e2c
        .quad   0x4b32ded4dab0507e, 0x2ebebc637426b7e2, 0x1046924ad013be22
        .quad   0xe0fb7a4e88fa25ff, 0x261a51a94a84d002, 0x07cefc0e4eb5f918
        .quad   0xf4c1a6911d364289, 0x810704e13837c587, 0x4a590ae1d343bd2b
        .quad   0x3951edb0f81dc62e, 0xd75ec755aebc2456, 0x3ca7904717d9af3b
        .quad   0xed6a91e4e35f2e5e, 0x6365f85d208873d4, 0x734de932bd0fb083
        .quad   0xd4a92c1ebbb8918b, 0x123ade5db618875b, 0xa8e68e9461cb9b8a
        .quad   0x90852703ed22e0d4, 0xec617806d686bce6, 0x61a3d69741c5cfee
        .quad   0x6cb917f1fc864e9c, 0xab7531f3ae6f0be0, 0x2c001ca671830608
        .quad   0x1badbe45b5a5a64e, 0x85a81341e21dfa71, 0x2f3d381574ff1b83
        .quad   0xb507d61e6d620c41, 0xc3e303987ed0c3b1, 0x1e5d72951719690a
        .quad   0x5f431aeb58c24b03, 0x1f291d450494e512, 0x0975b4001ebe186b
        .quad   0x8ce15c0621ddb4f5, 0x88cad9d8483b5112, 0x10c885b88054e309
        .quad   0x458303f8716be9ec, 0xcc97fb23df957d62, 0x242ee419bed098c0
        .quad   0xbcc1feea358f9217, 0x23907ab21b4fc21a, 0x67ad1084ae7ff8fe
        .quad   0x9ff244bd7d26d0a2, 0xc26a7ce5aff8e4f5, 0x7b9f40e840b523f1
        .quad   0xefe34207fb5e3d49, 0xc16205fe7c9a6637, 0x76c6faef161d78f4
        .quad   0xdf41195d6c0141c5, 0x791f82b7211d654a, 0x2671699fdad1731e
        .quad   0x05a54dba1e21e574, 0xf9a7126f44a56e90, 0xc469c3e407dd7c34
        .quad   0x84b934536c1b973a, 0x532291bc4fb75a3c, 0xca73676722bfd919
        .quad   0x3bf0addd5795490a, 0xbb96b1fd1d3cd11d, 0x032e48f629bb190d
        .quad   0x8b53736170b3b0de, 0x9db56e63bed7ee95, 0x7e94121e58a253ab
        .quad   0xc6f76b12985c72ff, 0xe5d8d29745c753d8, 0x5bef98b433106124
        .quad   0x609da4aa73bf42ea, 0xea67029d16cc4e4c, 0xa9b03ed7922e61c5
        .quad   0x2260efe730a46e6e, 0x0d124d08a51f5a4d, 0x705aef9f111398fc
        .quad   0x2d428c7a222bf5eb, 0x558e7378b07b9736, 0x0159d595f9e9d6b9
        .quad   0x96561a2bd541d5a1, 0x4a691f4b854da87f, 0x0242be31645786ab
        .quad   0xaf299c9bac0316fc, 0x01a45f6494a57bf5, 0xae55f4c5647e6e1a
        .quad   0x8404363d4360ea16, 0xcb220f8f600d2fad, 0x98cdd3f4d57195a6
        .quad   0x722945e06b96e69a, 0x03e2c4def297e287, 0xec88cecbf64b0279
        .quad   0x838b3a7988d3b935, 0x5c6176c9590e88c6, 0x96bbc866faa4d1f9
        .quad   0x51e96379ec722712, 0x8c21bcc2d08402a2, 0x9ce868ff4ef97979
        .quad   0xc8010fb6f3302eab, 0x05d809fd30e90191, 0x179e15b417a08503
        .quad   0x5a991d3388fbf615, 0xa333e30292fb398e, 0x034c0ca785e2da2f
        .quad   0x25a0cdf2f8894b45, 0xcb0b663c71aefb9b, 0x37e6d6168d400da7
        .quad   0xbd1a4c3857f5b86a, 0x268c637b187620ee, 0xd2fca47d1dadc16f
        .quad   0x3e8f644bcbded91b, 0x5628f1922414138c, 0x261be11a537698e5
        .quad   0x8a09775fee1ba4b9, 0xe1f2028b54cb2ca5, 0x408e2e3539256209
        .quad   0x26e2a37edfcdb842, 0x0836ddff5b56afc0, 0x671fb8f32ddf98a3
        .quad   0x6326d566d335aef3, 0x53297c2622346d94, 0xf9912d0e742bdcef
        .quad   0x0bce8f3825a036bc, 0xdd7f11ee6193dac5, 0x213d9ceb11b01848
        .quad   0xa8f91d5da28605f6, 0x2974d5ed0a2e614f, 0x5683202030327e34
        .quad   0x931d627624eec9e2, 0xac44b89a29312de2, 0xd6cccc2713f7240f
        .quad   0x26573bdae04e2d42, 0x99bde3985b2b4db4, 0x16dc4317623c1ec9
        .quad   0xf2f3a5dabec2387b, 0x1178b37cd406c53d, 0x4919c4ee0154fc25
        .quad   0x29ab79ae8113bfd7, 0x2b81ecd91095ce57, 0x03537b5fdf6ce1e6
        .quad   0xfbb0a0f5e55e7e93, 0x8eb318a4b055d853, 0xfa7b454fdef9bba8
        .quad   0x17ef73fb0f17afdc, 0xf5fb7d0a52df53cf, 0x78472c6eacc27904
        .quad   0x1a3db72df6555ca9, 0xd325e358a9eea4de, 0x8bf79ce05020441c
        .quad   0x33193659ffc8d8e5, 0x52df2e6492358b89, 0xb50168cab0e282c1
        .quad   0x123f71fa4dc93596, 0x3cf35018c5bb82f5, 0x30fb738ae46fdc28
        .quad   0xe51bc91ca878224c, 0x3a5462b656fd9d26, 0x5748659ab8ede9b2
        .quad   0x211e7005efafcf82, 0x1b463622a6e6a4ee, 0x63baf0f103bef940
        .quad   0x63c406f0d1bb7613, 0x475fca403d2c98f7, 0xbaa876b366faf9aa
        .quad   0xcd1a70601153141e, 0x1622dd723f595fb8, 0x8b4ddab9742c019c
        .quad   0xd54e270c0e143e43, 0xbcd1790fae0d2d5a, 0x814a43294286f0c5
        .quad   0x07e170faaa202b54, 0x4889ab9195016463, 0xf6df14d3e49d8a2b
        .quad   0x61f667f438cb8a77, 0x09d31e3ed4bb9331, 0x51194619e5d460dd
        .quad   0x494be23ec90197d8, 0xf21bf971040699a4, 0xe0fa896539830dfa
        .quad   0xf4d1046df58d7a6e, 0x6df4a177547a3c08, 0x8b75a011207f3788
        .quad   0x1bf9424615f7ed25, 0xf441e0a647c8626d, 0x8b36cf00f159f382
        .quad   0x402aa2b8fe2e17b7, 0xcc69a9de6efaa4f6, 0x8bbcbfa0586228ed
        .quad   0xf2214d9ff3576914, 0xf42a46836a5bf31e, 0x2063c415ae3752bb
        .quad   0x8663988175942fe5, 0xe21f79bf6a16a338, 0x980476a0171b9ad4
        .quad   0x44e6415811d22c68, 0x23f2f7643e608ba6, 0xb72c6fbc4aa5dd04
        .quad   0x1e6a8855f1c667a8, 0xedef1b44f6ce9c11, 0xbab0949d94fde3e7
        .quad   0x4cdf0a70b815b08f, 0xcf656f50cd3c3a55, 0x7fc0e9f6b120e251
        .quad   0x4fd4c245a88f00de, 0xe99543158a966af7, 0xc6241193894f573d
        .quad   0x6f381e62345588de, 0x0000010100010000, 0x0101010001010101
        .quad   0x0100000100010000, 0x0100010101010100, 0x0000000001000101
        .quad   0x0100010000000001, 0x0000000101000101, 0x0101010000000101
        .quad   0x0100000000000001, 0x0001010101000101, 0x0001010100000101
        .quad   0x0001000100010100, 0x0100000000000001, 0x0100000001000000
        .quad   0x0000010101000101, 0x0000010100010100, 0x0989212421effa4f
        .quad   0xb11af09680a5bd7f, 0x43ec62c37a62e03a, 0x3260e452f1e46fa5
        .quad   0x6b9bd4562630b2d9, 0xac187b9ce5177d9f, 0x919b1581dfdaabf9
        .quad   0x436453a075b9d6b0, 0x1b7b7d66ab30b79c, 0xa0d0d165b8d957de
        .quad   0xc08941ac72b2a510, 0xe86f4e712f5be4b1, 0x91be23bf0600fa48
        .quad   0xa02acd8d86b315fa, 0x62e8388272e1fa49, 0x29ff7174a4689630
        .quad   0x0001010101000000, 0x0101010101000101, 0x0000000000000100
        .quad   0x0101010101010100, 0x0101000101010100, 0x0101010000000101
        .quad   0x0001000001010100, 0x0001010100010100, 0x0000000001000101
        .quad   0x0001000100000100, 0x0001000101010001, 0x0001000000010000
        .quad   0x0001000000000101, 0x0001000000010100, 0x0000010100000100
        .quad   0x0101000100010100, 0x4e3d947ad0ed3aad, 0xab801247fe9f145d
        .quad   0x622ae9800119f40f, 0x53608bdc9128a4be, 0x8777ea1c22019cf9
        .quad   0xddedf81934d7b9bb, 0x1f707cb2e70fc581, 0xe286872187277b53
        .quad   0xceb07fc3b1ecd7b7, 0x5633256a36966cbb, 0x319150efa3481873
        .quad   0x89fe2970b532c56a, 0x991cd1ef198b2cef, 0xb6007fa23e8e4460
        .quad   0x779a4de0e9a5737f, 0x9861842917256cc6, 0x7ba570ef6b7493e8
        .quad   0x0d5a065becaf5e5d, 0x424d691ddcfa5fc0, 0x8a4cd384535a371f
        .quad   0x81a08c816140a78e, 0x1147a5affcc9d20a, 0xc72f12a2382f7e39
        .quad   0xaec468cf7f933e1f, 0xca6de9438a8cf0bd, 0x141f2aa648f23ba7
        .quad   0x5a73838c8e208b90, 0x558e4fc738297d1f, 0x380fc1c46eac31ce
        .quad   0x4df64fdd2863da86, 0x3e58c71f8ab80e1f, 0x5271081718199631
        .quad   0x1caadb42eebb2bce, 0x4242d541e3a2524e, 0xcf2c655d1dbb5c1d
        .quad   0x46fff56230826983, 0x0e5ac3214e5ae2e0, 0x182532f7fbca9764
        .quad   0xfc091908cbde6f78, 0x5264e488b64e5aea, 0x365758ce1ac5d56d
        .quad   0x6af7c596141387e6, 0xe40a810d7897a500, 0xebea620d680b0aec
        .quad   0x58e78df1c10b3074, 0xe71a97ef5c2de539, 0xc59132673665dff7
        .quad   0x38c10c0a19ab15e5, 0x934485b49b276860, 0x41509438259047bd
        .quad   0x5006b82fcacb8159, 0x633416416ea7e35f, 0x4ad0b2e79af905df
        .quad   0xbaa9884e71ab3787, 0x050555c32e83ea7a, 0x93af5e6304c94534
        .quad   0x2f62bb024ab89388, 0x36de6ae7435afc52, 0xbc97ede9e947aa37
        .quad   0x538ee4e8771c4b03, 0x5a7b758cf83adc35, 0x958650b27acececd
        .quad   0xabc8e993292a3e61, 0x51faaa0758e6edd9, 0x4a6daad4e7f5a460
        .quad   0x37d56fe43464335d, 0xe19b3b6e50a3cbbb, 0x13616087a0362fe2
        .quad   0xbc0325026e769615, 0x413e15a2bdb5267e, 0xe9685225ef53dfdb
        .quad   0x74b34f1a10265d10, 0x58c3fca23639c912, 0xbd12c53e05b10e79
        .quad   0x787d87cc72a1909c, 0x54ae5165f2ade547, 0xba660813ad44269a
        .quad   0xc16c89b4600ea804, 0x3e82997a93753b08, 0xaad66242596df1ca
        .quad   0x2aa86c2aa36d93d7, 0xa21bde0b03ec31d2, 0xaec2bbf0d0a39f74
        .quad   0x6567f44987752a53, 0x505ed479d1fc605e, 0xf227b0ca69e64a25
        .quad   0x2e4385acdaf20b4a, 0x0088bc7e6609b0cf, 0xb598d29a49495fef
        .quad   0x2a539c2bf60ed467, 0xd4be35a1722a1dd3, 0x27083331ccf83382
        .quad   0xd2726f31fadcf081, 0xe232b872c0748c84, 0x3cd310b6b122b28e
        .quad   0xbae41c13bf107b3c, 0x567797ea3121c1ff, 0xfdf4ba6ad7a9eea5
        .quad   0xcd73811c7ecd188f, 0xbb2ee056e2467be2, 0x8f7f8aede946f2bc
        .quad   0xe3649f725ee71737, 0xce11d1d6707242be, 0x16e310f28fbae378
        .quad   0x6e7528fdcbc5c856, 0xea83da966fad01d9, 0xce2906e845e822d4
        .quad   0x7bcb540a21ff42b2, 0x2d522b44a8e7cd94, 0x39af85e947fcc508
        .quad   0x2b5d9cbe0d2a26d0, 0x48566323d008f9cb, 0x853e3782c33e8daa
        .quad   0x5e8f6289c64b9d37, 0x2383e5b753d21d08, 0xb6c720a042da7a31
        .quad   0x2948bf1ca183551a, 0x2949a65bd3e95592, 0x5ce6f41c4ac373d7
        .quad   0x3784cb2da2434dfa, 0xa47a5c11d7db4161, 0xb2b170e2050141d3
        .quad   0x8889805d051e72a6, 0xc7dbaaf357298f3a, 0x7e2c7efacb47e26d
        .quad   0xc06463d799d0384f, 0x1b78495a9f67bc39, 0x7de88a4b1704aeda
        .quad   0x54e109b260747ff8, 0xec4e8651914d6763, 0x657d801c6dadf58e
        .quad   0x01e0f7887f993768, 0xa32999b1a84003cc, 0xbdca3a2c061876cf
        .quad   0x001c8d78b606a834, 0x472a7b872ec2d10b, 0x5d7f720ef3b1ad16
        .quad   0x65c2a9b5b87ca736, 0x579f9e8d0b4443c3, 0x05e62adc28240fe4
        .quad   0xac8995557fddecfd, 0x16e75152841ee5e7, 0xb6270f4056494f60
        .quad   0x1b9d24a78be778f9, 0x34a546465eee3fe7, 0x53dba0ae98b8f42d
        .quad   0x37166a320ea52678, 0x522d190fff204dde, 0x06f6b35677957637
        .quad   0xefd67b179c59027e, 0x694d4ebafd3affc4, 0x42a3d904cf9e6f57
        .quad   0x2069ea0d753480fd, 0x1aa650fee2d339ab, 0x9ecdc159869b981b
        .quad   0x1666c279d36607a9, 0x795eae94cb45be69, 0x0287410f35b6c759
        .quad   0x2b75cd77c60ee625, 0x292f6b0122e3c7f6, 0x0265a460a4f1012a
        .quad   0x6f89ba2d95f60f91, 0xdc2b0aaeabed0960, 0x75b510a1debe5d62
        .quad   0x8cd11388e5a39134, 0x12cad6e5b9884023, 0x3666ef4728e54989
        .quad   0xc5e2f92d754580df, 0xa5fb2fa5f3388abd, 0x5736dc672705dc05
        .quad   0x166b800d075d17a6, 0x67319b3d3fcd4ebd, 0xdb7ea94215331831
        .quad   0x41d8d80eb8d3fb7c, 0x9e1e3d23a090701d, 0xc8038904316560f2
        .quad   0x638a9dcf25c2a067, 0xcc1aeb7384a0cc1a, 0xad56100140e5b8a6
        .quad   0x6c85dcfab22ce045, 0x84736f18087067e7, 0x734a1b6af8c1f6fa
        .quad   0xed29701dcbfe8bea, 0x4aab7ea4011b4c3f, 0xfa3935e53913de3b
        .quad   0x39819e543567a0e8, 0xc513270bc0419749, 0x8b8badb522dc354a
        .quad   0x329d025e86e65914, 0xbad901aa2af3f7d5, 0x2c60965a6aeee663
        .quad   0x865a13da3b2072bc, 0x9eff15f40a623580, 0x3fe2f9b8052c569b
        .quad   0xeca4bad249cd7735, 0x468bbc50ea8c31d0, 0xdb65f173b1218d25
        .quad   0x591187c663c020ac, 0x0d6fd22d25e9d3f7, 0xc8407ee7c90be4a2
        .quad   0xbd2443b7c874d616, 0x884c7cb3b02401ff, 0xfbdc2022fd1b9412
        .quad   0xd2b3a7d9a5816474, 0x362bde402834a775, 0xbae27e39a0e54d51
        .quad   0xe60973355fb2b99b, 0xd553a45466a72ea8, 0xd4b86a9e34467ecc
        .quad   0x2ece101b06b46e45, 0x1ea11b4d11e637ad, 0x1d353014338eaf70
        .quad   0x47ae519da5da24fc, 0x3c190ecd33213558, 0x35751a535d004dc7
        .quad   0x953e5482d4d9d8a0, 0x39aebf63904798d5, 0xc7b5bcdb59e80dac
        .quad   0xbdf956d738c6b3f9, 0x4ad2a2110d59f36c, 0x3942e3da1218e999
        .quad   0x0f36688f25046ab6, 0xabaf57e5da2fccbc, 0x49aaae3d21036df9
        .quad   0xe380b2b47dfa112a, 0x4a12d49eb2df3294, 0x6b07f404ba4a1de5
        .quad   0x1f2d1761dea0f07a, 0xd2e608a364b67ea5, 0xa3c8cef55041ee39
        .quad   0x13f334f45828024b, 0xecbae504e3ae11f0, 0x9f080fbb405c1b88
        .quad   0xa41e0b6ca22cdef1, 0x76ecd3b086a5ff8e, 0x2e302571bd1a3800
        .quad   0xb2e19314efda4127, 0x42ec7695a7a60a1b, 0xe0cc86db10c47637
        .quad   0x51d15bd848afff8a, 0xd00a5ba4b2b07f4e, 0xeac22887f07e8596
        .quad   0x8518cca16d63b70c, 0x3ff2dc2d64c56c33, 0x7e781a6832f3fa2d
        .quad   0x49b864dc82ecbc5a, 0x8927529044a90b9e, 0x843565c7c754cda4
        .quad   0xa7790dd41a1504ac, 0x275ac894d5738fd9, 0xec04d7db2ba2c66a
        .quad   0xfecfafcea7086f52, 0x4a84d8080d7c9ee4, 0xd8d856499e248e63
        .quad   0x950aac4d787c442e, 0xa6f03c85a47043eb, 0xbebd8f545024f784
        .quad   0xbe747f1873c0c729, 0xfd2c1992842b5886, 0x3404c79e440aae8c
        .quad   0xd8d23af91334d951, 0x3ad9b0ccd24ff345, 0x4d81268f017bd808
        .quad   0xdb78edfe7b479e4f, 0x58a2d409f9449027, 0xa66ca1d0273483e4
        .quad   0x5de9945de33aa285, 0x3293633d6f9140b7, 0x80fe21c2f6675435
        .quad   0xc8133f3b5dc4bcae, 0xddeed72eab1bef26, 0xe133d27fecf2bd69
        .quad   0x59f979f9402f861a, 0xe0d229be7724a063, 0x0181f49afe161245
        .quad   0x20472cc9912b91a3, 0xab141f5d13c4959c, 0xd19fa0cd0498a7b5
        .quad   0x36f60cbd608e5c3d, 0x4d5dedbed9a4ff5e, 0xf196204a47ff234a
        .quad   0xacee4e6ab79a8d9b, 0x8d140cbcdade3b94, 0x3bea3de2f76effc2
        .quad   0xb7d9c86a7024a8da, 0x88fef6e309a30d4e, 0xc9d3f7ecb3941a37
        .quad   0xc45b99ea28f5c403, 0xbab730441e3b5246, 0xbdf361d3b90d2459
        .quad   0xfa90f358e762bbaf, 0x78f2a7f2ff8cf8d8, 0x3f9aa2bd377078be
        .quad   0xe04be99a7b17fbad, 0xd675122529a31207, 0x76e2e877e2b9c387
        .quad   0xbdccdb2d340c43a2, 0xd000c1503f6ead03, 0x3d177a1f8615c561
        .quad   0x847096aab01680bd, 0xe7d3468de34aaf81, 0x5acb263e60dafeb4
        .quad   0x8cdb2dc1c9a69c3c, 0x83631fbfa0d5e477, 0xf5d09c49e7ec6091
        .quad   0xa25f9aa7e67cc844, 0x3e431867f16117d7, 0xdfbba92709430df6
        .quad   0x1b8c603d8828fcaf, 0xa451e6ea3db86336, 0xb497f9c6e468b88d
        .quad   0x526b067faf6ef5b1, 0x4933a29c14110694, 0xb6fa36fe9efaba99
        .quad   0x94dca38891003aa6, 0xba73051a504d1c13, 0xa6ce367ed6d1e2fd
        .quad   0xa1c0f0327975dcc6, 0x7242016f11b0a36f, 0xd2bc4424494ae7ba
        .quad   0xf274d310501a5e08, 0xd5afd2420eeb0e41, 0x7cd6e3e2bc97b108
        .quad   0xa6d10c6c2f9729a3, 0x0c06998c4910bed5, 0xef812f58fbf06052
        .quad   0xc0d1b48800e29398, 0x6b3a4c8bada5108f, 0x9e5214b4b69e5b5d
        .quad   0xa1d97368a83ebcab, 0xae5b57d43d7a1487, 0x6d22844ad9ac82b7
        .quad   0xc661be55f4935c68, 0x7f8cc1f933a4b0c2, 0x9232486b6c4a221f
        .quad   0x1fb3d29412552c2b, 0x6f98ebadc0ce1fa9, 0xd20b3067025dbf47
        .quad   0xadae565c65edc61f, 0x1a4991f6c2ae4989, 0xfc94089caf3fe4cd
        .quad   0x916d65f138712b5c, 0x78acc36f5630ce80, 0x996890037427d853
        .quad   0xba764d965db5e5bf, 0x660a494579dc966d, 0x01ec63612c5a6b09
        .quad   0x3f64982fe7339503, 0xb3ce3bc5ecb372b0, 0x4c59e26f27e3ea60
        .quad   0x1b4dc5146811c328, 0xc17a5fd5eb00ca55, 0xb1b4f5556ed6d266
        .quad   0x21cab013a4e74c71, 0x66e96b0811174fdd, 0x4739e51b0646403f
        .quad   0x1a984b1ffa191f58, 0xf30a049052bcc181, 0xf30ffb277b3e226c
        .quad   0xb0e7adfad0a6a295, 0xe43be3242ae3bb64, 0xb593cd7840384331
        .quad   0x3b81ba28ace6691b, 0x5b87bdade06e21bc, 0x1974218aa6c78f64
        .quad   0x36bc5434838ec8ae, 0x0765b3e6c3eda22c, 0x663ed368a6b6a084
        .quad   0x22a530a3424a1207, 0x5ee1a106ec61b9d9, 0xd318db68ab73e36d
        .quad   0x60f7f123a60acd3d, 0x3df194c78414d607, 0xda187d65145ac17f
        .quad   0x63a5d884b0edbec8, 0x7c85b9bf1d461bb1, 0xffe7566c7f55d656
        .quad   0x2b48a7596797ab13, 0x92dedb4c8e4dc2f6, 0x2af9a2ab81eebd67
        .quad   0xa04faf38cc09b881, 0x86cb4fc0684f2e7c, 0x830e349ad8af311e
        .quad   0x14e69bdee1a697b1, 0xf6b1ef49fb2c3348, 0xf69b8b63623340ef
        .quad   0xef5c98097c2e3ca5, 0x0ab215743d092331, 0x1502348dfe62d3b9
        .quad   0x1b1d1aa582409b94, 0xd614ff50335c7b96, 0xd63fd3f1248b7def
        .quad   0xdc2a57bcf9aff667, 0x4ebffa45aa39c4b1, 0xb1bff2253a048179
        .quad   0xed1b0ff794fca62b, 0xb93edd1209e3e160, 0x071464cf08fde73d
        .quad   0xf56676f780b8824b, 0xe237b92c59564f88, 0x6c4aab09aac8e7da
        .quad   0x778c022e2ef88d3d, 0xb7783ad2515b9cff, 0xf32709546ce316ab
        .quad   0xca037c581556a2a6, 0xad5f54526eeb3b7f, 0xce84c3af1d61ba35
        .quad   0xbf85f326f3a5776f, 0x7bcde953c84ba711, 0xf9dbe35690b1f873
        .quad   0x3a30b8928649acb3, 0x9f865de663afaa58, 0x2aa2de0282bd4580
        .quad   0xdc6bec1cadf4de4f, 0x6465c9658295f5b0, 0x2200914428b73489
        .quad   0x3ad1d5a2b4ecbd71, 0xce9cabeca12af897, 0xca7b6ce7edaaf908
        .quad   0x68f4c35b6a9de01c, 0xef902f77fd76d3a1, 0x08dc991cbf47f155
        .quad   0x7096d5cb340eb9a1, 0x20b3c343e08dad31, 0x07a021e1e39df7b5
        .quad   0xd72dd54539f4773b, 0x1657898e6365be2c, 0x0d6b5241841b5fd9
        .quad   0x18b548915b785cb7, 0x66f53194ef15fa8e, 0x096e31b7558d3e1c
        .quad   0x6f93631ba62e764e, 0xd136d7b10a1b0096, 0x6d5948399e669bf0
        .quad   0x3ffcb2e6504b65ba, 0x9ffdb2da7ecebee4, 0x22855e6a11234999
        .quad   0x4c908d78e32eb269, 0x95f43aa639d4853e, 0x2a32d4e9bd521aae
        .quad   0x5a1917afca229038, 0xe353950962959d22, 0x48c5158875e432d4
        .quad   0x4da908bb3c87fde5, 0xded0a09f597ffdc1, 0x8cd8583b1f73b49e
        .quad   0x2553b4a35a304e94, 0x68f7eb38f17bf9b6, 0xf8d1b769f81465dd
        .quad   0x340d43f6354674e1, 0xc868f80d8ae6f072, 0xb7fc4105cf0d2c08
        .quad   0xe624d06174c4b0a2, 0xd2d5e65829e7b86e, 0x7c29b416420f4649
        .quad   0x11d15ef3e3f0b128, 0x6906f873b9965991, 0x5b6ed261b323dc8c
        .quad   0x40664cf32ed94b81, 0x7158745e29275f53, 0xc0e4f687532b6be3
        .quad   0xcc010ba224dd31f4, 0x7287d5fea59751a0, 0xacb8717481c71870
        .quad   0x037a51b2633b8cf6, 0x1a547e3db4fe40d4, 0x72f4f77013e1845d
        .quad   0x2ec826f3692b63e1, 0xd4808a9beee76605, 0xc193476819b88a62
        .quad   0xe788a247deddf8f6, 0x5f0d7f24e88e212f, 0x9a12dd39ec9e5f82
        .quad   0x309ffb60aa3f8703, 0x466dc52c943e23d6, 0xc3c365601eaed851
        .quad   0x0359fd6c67a25098, 0x4c80b7f736cec669, 0x28b990cb571b8df1
        .quad   0xf563128f12168172, 0xa402ffa98caab575, 0x7bc44ff9c20d1411
        .quad   0x9625456e2b5351f2, 0x832b1ede2c8a5c00, 0x12657772dfd4fc1d
        .quad   0xd8c4c12634ef1b07, 0x00a7f463ef1e205b, 0xb0525e59ce40fee6
        .quad   0xd844f5bd703f4086, 0x8cd4257ee0691470, 0xf9b97ce0295b0d1c
        .quad   0x6e28a5b3fec43ae3, 0x9ce6057c8795344e, 0x7803b4cce03e7454
        .quad   0x57201013167ccdb1, 0x9eed550cc29f56bb, 0x92a4627ed816c640
        .quad   0x217abaff69aaeb3e, 0xc058947393875e19, 0xd08c8a7f15ccb7dd
        .quad   0xcb71fbb9610ec36a, 0xa2768f9ce90e44e8, 0xa4d5ddb0cde3006c
        .quad   0x788321b4baceabb9, 0x6ba6c1cc2974237c, 0xc2e4070c70c1bddc
        .quad   0x30cec3a17abbaf8f, 0x6ed120a12e14e713, 0x13469fe5e1b49d42
        .quad   0x08f5d55270c30cfd, 0x0fb4b44e84e04078, 0x853c7e22bb8e368b
        .quad   0xe963d74cb6e66c42, 0x8b685f9d033c4076, 0xbb38b139bb78d218
        .quad   0x3115e42b71fa715e, 0xc2c60756b40696fc, 0xae838020a727f09a
        .quad   0x99b4845136c6a2c6, 0x6f01ae971c1a4656, 0x78cb27902511f927
        .quad   0x53128995fdb889b1, 0xd78960134b44f95a, 0xfe8b4dab2b32059b
        .quad   0x483a80bc892c44ea, 0x01c7962d4bd8df4f, 0x26daf78183daf6d1
        .quad   0x88d955ee92c319ac, 0xd9a7a3c90c322bfd, 0xb5d0bfd3a0b7a64d
        .quad   0xb1214f3b22d38dd5, 0x3394481488af8c40, 0xc24815b0cb3e8bb0
        .quad   0x111fb9f2e6fb5a81, 0x1d7cf9bf796f631b, 0x3ba00949718f96fa
        .quad   0x7333486d87394997, 0x083e4276c27a58fb, 0x459e8e00365076f7
        .quad   0x1e51203acf961139, 0xe9532f572b2fa34b, 0xdf12b3641ced0204
        .quad   0x1562b4165917c0fc, 0x6ffd8e3a6f480721, 0x395df39c388fcd1a
        .quad   0x33e735b1f7a72eac, 0xa11fb6a669494746, 0x3e08498ff9a9a4fa
        .quad   0xd26f49c700742cb3, 0x82ed62d34f3d9258, 0x58968436292e1919
        .quad   0xb34290717c86bf30, 0x5a247652925b296d, 0xedf3c81f489434c6
        .quad   0x2c3d07a0824072d8, 0x8ade71b5caa3d2d8, 0xabaa13b3944ee064
        .quad   0xe1251028514fc017, 0x0a33b680dba3fbf8, 0x982d799ea750ddb1
        .quad   0xa89fc4c65a175cdd, 0xcb0048f63be8b82d, 0xa044c194a3a0a8dd
        .quad   0xe1ebf4c0d64d3f77, 0xc2c83e20c97110c0, 0x54a79e51b050f875
        .quad   0x2857e63da5a74758, 0x738e3651258627c8, 0x477cd30ca0ec0002
        .quad   0xbbee9f7f8d8032c6, 0xdc2dd5d6f09d1e3f, 0xa2001fbfde68c5a8
        .quad   0xd472532f3c9d99f4, 0x11658870b467bae0, 0xa6e7d7e7d99ff8dd
        .quad   0xddaad1a029417602, 0x44a8c1c3b6d49eee, 0x96bf7a2bf233963a
        .quad   0x414f771da6c03a24, 0x60516bb8b98e0d6c, 0x7d83d8dc39c83a8b
        .quad   0x02ac2ff8c7e64e8a, 0x908ba12640105925, 0xc7b9ff42e3aa94c0
        .quad   0x8bd81865c8eadf27, 0x5c3cd598c4056e6d, 0x3b27cd02d79e171d
        .quad   0x0a638008ddfb594f, 0x6607bcbb67a106b6, 0xe70b6e89bf6c7f50
        .quad   0x5f05bd386bfd61dd, 0xe866659642493fa4, 0x8fa1f10049cfb025
        .quad   0x2f2ae7a38482bf39, 0x5fb8b26b37bc3a0e, 0x7e1075fe4f9fcdc9
        .quad   0x7f71647e777fecba, 0xfe0003f2b81cc4f3, 0x727625982b0b9241
        .quad   0x18ea1c7c8d899032, 0x27776737a74452b4, 0x6ca451f5ce8fbb6b
        .quad   0xedda14c285ebb576, 0xea55be3b1c0b9360, 0xbdcdd2c4418b6425
        .quad   0x4163be018d44260b, 0x41cfb66bcf233ccf, 0x41ef92ba0613c848
        .quad   0x833e732c70b69923, 0x3eec767aa164461e, 0x487c7f6bfa8ada89
        .quad   0x64ad9ca216be30f6, 0xda5bb6f8abeed4be, 0xc4fd81df97666dfd
        .quad   0x94ab39a189eea757, 0x39741d97ad56036f, 0x68b9a72628ed0181
        .quad   0xed0d3e5f85b5d029, 0xd689f3c6a44771e2, 0x788d9c95584f72fd
        .quad   0xdd0cfd6f448b681f, 0x376367c577312e4c, 0xff343470111833c7
        .quad   0x85a5af352f5c6ce6, 0x55668087e47500ff, 0x1e4218351ec62f9d
        .quad   0x828384ceb3694ee7, 0x7b8669597e384918, 0x9edd8f03e87bee19
        .quad   0xb96e624ac4a3ffbf, 0x13a1bb95060e285b, 0x4486f6e8cfc28481
        .quad   0x81dd78fde5ece9d7, 0x811a1a57e989c4ba, 0x4e77a1903ef72ff1
        .quad   0x15f970f50c5bf303, 0xa4eeaf686f63f1a0, 0xcc0257319abe8c5e
        .quad   0x807d7a58bf98c8fd, 0x656fd0436880534b, 0x037362b8f6af1264
        .quad   0xbe6cce8f09c749bf, 0x2383956080f9086e, 0xfadb25c982a6832b
        .quad   0x26471fa493b26cc8, 0xc112079f0c55bc7e, 0x3ddd3735044727a3
        .quad   0x103953adea2f6975, 0x54f3c68dc0ae1cec, 0x40ee9616a1e9e325
        .quad   0x511d4c989eb6e2d1, 0x4359963486ef7fd9, 0x7c232a8748c782b1
        .quad   0x67ef9528c64d13da, 0x2012f1469cef9fa1, 0x2de169e0a3315199
        .quad   0xe8de71d6280a0625, 0x804a06c6d6253433, 0x2d9b411380805e23
        .quad   0x99174ec7b2a3fe20, 0xebb3381fa7c4a88d, 0x790db1e900a8fbd9
        .quad   0xfe2a5e603ce57775, 0xc0c200e1ff4802dc, 0x5b993e279afeca03
        .quad   0x00a8882fb90d9737, 0xb4af2aae15ee18fa, 0x574458b286f19ad6
        .quad   0x58227355f320a851, 0xdb59680cfd89e936, 0xd52aae6f32f68678
        .quad   0x397ef72761c32b98, 0x66679ed877fc2327, 0xb39a4b236c753850
        .quad   0xa34e515d31f71a5d, 0xf55845939a6cb947, 0x30b0f2b06bfed15a
        .quad   0x8b114b0d23bf1f98, 0x2379b77d1fab3118, 0xbda191662577117d
        .quad   0xfb76d725db9f96fc, 0x4c0579ae0c1120a0, 0x909921f9f818dd72
        .quad   0xbfca3ee0bfd1e86e, 0x31c74467fbaf51e4, 0xc96d8cf682bcb77d
        .quad   0x57a182a9725fb773, 0x9b20bd14aee28d06, 0x216f8e5e8a872dc8
        .quad   0x4cb6218006d4da67, 0xa87f8b8a9ffb1cfa, 0x13c148aaa5eafbeb
        .quad   0x241c01f1e55c4c54, 0x1aa8752647d5b95b, 0xebc598330087af15
        .quad   0xf42d1ff3dd7e35d9, 0xd0abc3c55fcba5ce, 0x0d43f6aec7bf4583
        .quad   0x78b8d804d07ceeae, 0xb0e92359346bb6d8, 0x142c2b0e39dfcb03
        .quad   0x052397d3edcbef5e, 0xa635d18ccb2e49d0, 0xdf50a6cc7631e29e
        .quad   0x85616d98d433dde1, 0x98fdbb63a45f65b1, 0x2192c2643c7d6172
        .quad   0x465d8da468ee589f, 0x13e0bc8add251d8c, 0xa8dd4df8c6152087
        .quad   0x1bfbf0f86ab5de88, 0x55ce4d0118595ad1, 0x2f64dc594ded07f1
        .quad   0x84debd19dbe98798, 0xdafaea61979fc277, 0x77229faa9328954f
        .quad   0xbe6ec2cafe16cc12, 0xcfcb9d774350130f, 0x01ac13dd7d4876ee
        .quad   0x1a1867ebc45a06b3, 0xe2af4af25e823c73, 0xed312eafb2899966
        .quad   0x7a5906a06023aed9, 0x9b1ca53941aac20e, 0x78b184f3d39a6a3e
        .quad   0xdb3002d59a533b1f, 0xaf92b3410cdb2f57, 0x30afc90d8cece243
        .quad   0x579cfd5b380e4d35, 0x999cfa9cd72d0cf7, 0xc6c31e679de5d8d6
        .quad   0xd14d8446aaf1775f, 0x3a62505f98b8d7d1, 0x44aff1b722ad6bc9
        .quad   0x102198e231ee873a, 0x13c115a7ae3e13c6, 0x01add0b44704d10c
        .quad   0x4f059b9edff37fd1, 0x03155891a322c237, 0xecf1ae9b96345fa7
        .quad   0xebd30deb939207f1, 0xe4df262eb3a26b19, 0xcb121f19131241ed
        .quad   0x1638de7566c8ff4c, 0x034f1f97ffb71716, 0xaa4549e162fe14da
        .quad   0xc1bb9ef7a3d7c6b6, 0x11ed1813be862f72, 0x03158d573c7daa01
        .quad   0x58eda29b933f22c5, 0x1c328ee6dda0d060, 0x539ea2e9390d4299
        .quad   0x2ccd83710720f641, 0xa7df1968b0e43244, 0x92bba8fbc411bb1c
        .quad   0x10bdcac83cd29748, 0x0c903b57da0c47f3, 0x654767b7b569b5d7
        .quad   0xce3b96985ef0350d, 0xc92400d34398f666, 0x210ab3a39b1f7de1
        .quad   0xafe1aeb50f6b5cf2, 0xa893a942057a7d65, 0xe91e5898b4ac1f66
        .quad   0x3eecb0013bd75601, 0x4a77e92d9dd0c221, 0x1af0a486c0a6abce
        .quad   0xdd61399deed44e6c, 0xfca1defa2b6c251b, 0xf3e0364ae1d86fa8
        .quad   0x5651f0c768235d84, 0x1db88270a7d0eaa1, 0xfa1b66797357aafc
        .quad   0x53172af994050324, 0x0d601fb7768801ee, 0x50c60664ec930846
        .quad   0xd3d1456d29a7cd88, 0xcec344ee932175fe, 0x268dd3e89f5c2b20
        .quad   0x9d2409ff4b876c48, 0xcd0cbb0fcf23f480, 0xb71773ac8af569b6
        .quad   0x256b187b265463bf, 0x1cade29117b268f8, 0x0428f0271e308242
        .quad   0x89e7369840f6c1d1, 0x0ecf80e6f09d7d16, 0xa60ce96bc7a45a9f
        .quad   0xb591adcd74479ad4, 0x9bd75656f66ddce1, 0x03f393bd999a4820
        .quad   0x14f0f2542d9829b6, 0x1ab3a328c5780e05, 0xc9aaea42cab192ff
        .quad   0x97fe5cfa1546dfa0, 0xe7eab0beb3b244d6, 0x1aeb111eb55d33f2
        .quad   0xd7325db366e80f96, 0x8a22363a7691cb8b, 0xc6d0e2ecc4369945
        .quad   0xc3b965afacfe1990, 0x733557eace0fbe22, 0x5f20c8afdd05783d
        .quad   0x3ccfda428d562712, 0x4ac4a4f6db296c21, 0xcd5e436e3a4c3983
        .quad   0xbd727b6798fbd9aa, 0xedd9ebd8bf5e355a, 0x5c1751b66a7d2441
        .quad   0xddef6d1d3b4e9475, 0xfefe78478a49dba1, 0xa64c925bc7378e53
        .quad   0x8282eeb0501e6700, 0x56c1d735cbda6c69, 0xfed3c4b20eb9af27
        .quad   0xc29a11843e619b4c, 0x59ed8ffa93c8358c, 0xd50f29765fb13ffd
        .quad   0x06de0398a5700bd9, 0xd39131f660fb8be7, 0x92c3e2685b89c06a
        .quad   0x6164f48452796e0a, 0xe9986bc59f849432, 0x88292e045b20bbf5
        .quad   0x4729bc3ec6765e22, 0x2c0c5b67495052ef, 0x49c55375fc5d5ab9
        .quad   0x2f00a11e7568004c, 0x02d42bdbefd2b55d, 0x1a3315bef04cf068
        .quad   0x3d23060159775230, 0x73781af3052d5aed, 0xe51993bfe6c37864
        .quad   0x936cbbba436c67e0, 0x0d67bd28cff346cc, 0x950b9dd65fb40483
        .quad   0xa362667ada8e5670, 0x6e1b8cb1e28ee1a6, 0xb6ba6ab363e7e53a
        .quad   0x22943bd31287e068, 0x96019ad74da09d03, 0x72115f6488713b49
        .quad   0x958eb7341abca44a, 0x8deb1bcb778f6953, 0xda426e1c8a5b581e
        .quad   0x90603017dbc65fa5, 0x66b3dad1e5cb2489, 0xd8247319089bd202
        .quad   0x997022de1163e3fa, 0x52346a082d9b0bde, 0x4d652dd33a87840b
        .quad   0x71228f77670189bf, 0x119a3d3257a3f181, 0x09adcb5093f8121b
        .quad   0x5ada37d253cb7c38, 0xfbfe4400be31c0ef, 0x89e06be7ee9ffe93
        .quad   0x090ded4c1c529ac9, 0x9f4a21877b32cbfa, 0x72bbd3d884a9362e
        .quad   0xe9f8cf14b9f2ffe3, 0xf52f9e19fe4c6ba3, 0xa81ebea7239bc71b
        .quad   0xf16bd4b79a60f556, 0xe38c8b674f554dd0, 0xf1f991d1e076c085
        .quad   0x24075005a3feeddc, 0xbd8a2bf858c007bb, 0x7683b6662c12f39b
        .quad   0xfde0f8016edbdb6f, 0x38dfadc6299e7fd0, 0x4c5bb18b1d2828f0
        .quad   0xb68730e386c41d7d, 0xbd907ecd287bf8db, 0x7567cdc88b2c5598
        .quad   0xb51d7a1878f7ebbd, 0xe78cfc53cdd78638, 0xbcc1954b4ee7d200
        .quad   0x89aa72dc51bfce7f, 0xa03c91f5b515acba, 0x46151ea5d777f67f
        .quad   0xb289e9e24144afbe, 0xda4805723caad657, 0x7c607c02b8bfe974
        .quad   0x45e3367f92d22096, 0xc6830bd448d04224, 0x5c091ba86538840a
        .quad   0x1f534e46da6043cb, 0x6f0fe318c4b1bd6e, 0x9e685a3230bde6c6
        .quad   0x6ef359f45ac0c78b, 0xdb45a0d9dc433271, 0x051f722de3412a2e
        .quad   0x2e605cee8d4e6c76, 0xd9ae6484e1dbee16, 0xdc36a1fefbaf9650
        .quad   0xbf9ed329134e6c02, 0x608571b45b80ad92, 0x0bd48a2c408c10a0
        .quad   0x6fcebf512bdb5f3d, 0xd616075044c42092, 0x103531d227c02c72
        .quad   0xa94db1ffa66025a7, 0x53a63f848fc9c051, 0x9785f6d81bbc3f1f
        .quad   0x3ea8c368f953a6b7, 0x48c3a86550dd6317, 0xc3cf7e1f1ca8767a
        .quad   0x12b65e0fe23810b6, 0xde6b7ea944cec41a, 0xa7113cde9233b83d
        .quad   0x5cefcf470e4a0f0c, 0x9bab4058a5ef0f84, 0x09dfe2f2893b3f72
        .quad   0xe9582846d4989591, 0xda4491b9c60da3fe, 0x1f7c387a8db2f194
        .quad   0xe3e2b7e7c50097e9, 0x804505e47d41616d, 0x73e1c97b9406af88
        .quad   0xab2a7d74f51fd21f, 0x434baa2de33d5ec2, 0x45bffce9d08bba9e
        .quad   0xc290cb2b7a3b0597, 0x8309e947d335ce8c, 0x6156e7505829ae65
        .quad   0x27d0b3b5869c9d27, 0x29fceac46b6ad833, 0xfeaa63ef55f418cc
        .quad   0x9dce03cc9bd0d95c, 0xb06583912a050dc6, 0xc0ebf062f9b349b7
        .quad   0xc3641db4a2618b1e, 0x30658c74d6a030b5, 0xc72c43e922c34ab8
        .quad   0x2c873713b51226cc, 0xa126c11445c0ec92, 0x8f85dd4b8076b96a
        .quad   0xdb363c49f073b47f, 0xbd07dd9e8d4e2a65, 0xcffedd69f029fbb0
        .quad   0x28ba00997e0fae8e, 0x5f6354cce2e0281b, 0xf8dc8281951e6714
        .quad   0x63b07a8e0fa579a6, 0xa459a5e05807ca23, 0x3b95b2f5ffc88ec7
        .quad   0x6726bc04ba424480, 0x2b360f75fd328121, 0xeea4ca4d8fc7cc6e
        .quad   0x0b6763a9d1161abd, 0xbd249f96a6fe1a2c, 0x8db7cba7b9debb50
        .quad   0xf6dcb30878993d99, 0x4654037c12908e38, 0xac17d43f5c1ece64
        .quad   0x94abb94cd3066d8c, 0xf3a6310419738aad, 0xd10d5cbe99ed09e7
        .quad   0x8793ddfb22b43e80, 0x17a159f0d6d5578d, 0xb2d233390119c687
        .quad   0x04ba6151a3b27b34, 0xe16be071321e86e9, 0x4f61b0dd12452013
        .quad   0x714394cb612dffed, 0x983dc7f53685ebdb, 0xfc00e1917460188b
        .quad   0x430c32337d441a5e, 0xd1c780df01e0be1c, 0xe0d0f831490efe6c
        .quad   0xddd1f3d66d55d5b5, 0x5487b5ef493bc633, 0xad331c7f2aa83827
        .quad   0xdebceeb33ddd6a0d, 0x83ee428fe0966216, 0xe66968e9809304a5
        .quad   0x4e484397405c0c23, 0x438c5b2535b4b075, 0x12dd7e9aaee6f864
        .quad   0x1206d3edd7f8e278, 0x11063bd288c1010f, 0xdd5a25c95510e179
        .quad   0x03b62af3b26c5fad, 0xd5f2034622914c61, 0x2a82952e3f668fc2
        .quad   0xff449e9acd1e9c6f, 0x539c436c1b119f1f, 0x9bae76c3b13e15ec
        .quad   0x09dbb85cb86a29ba, 0x5d141cd2eadfe5c0, 0x6f2a94e82dae5e7c
        .quad   0x95e1ad0b2965b8b5, 0x813902bdfe5a5427, 0xb8d98d376e59aac3
        .quad   0x9bca18dcf572a990, 0x4eb2781f9c2718bf, 0x5650009297bae56e
        .quad   0x41ccd06843473cdb, 0x59ac97721f40bd63, 0x8a69b13e34d64f5f
        .quad   0xa6c1bf06a3d39c95, 0x2e377500d9f58c12, 0x03f554aeaecff286
        .quad   0xaec802552570f550, 0xf6dc2cdaf09f82ac, 0x12e41fef20820e38
        .quad   0xdcfbabe7c647c0c0, 0xe20ad84c717ad327, 0x2a3b15d0e186475b
        .quad   0x44ad7af4cf73daec, 0x696426661e32c562, 0x7d2b2598638be306
        .quad   0x97b48b4d7fe8b91d, 0x8e9234769b7a6e71, 0x59e2cc06b81be941
        .quad   0xa55e7cc9edc616fe, 0xf6ca258d9ae63a91, 0x9ead19f11bdfd8b2
        .quad   0x89134c04283c8ada, 0x628f8366f6fa269d, 0xae0724da78066292
        .quad   0x6d1b848c46a3bf27, 0x2103b428d3566432, 0xad28acb094b289e1
        .quad   0x4624dd793572292a, 0x0551fc39302c4864, 0x928d5be88cecf1df
        .quad   0x74530c9dcbbb961d, 0x30894ca2713cad64, 0xaac6e0103488b6df
        .quad   0x9648b49716297dd0, 0x27f216103d68a386, 0xe88c9953e28977f8
        .quad   0x62cf70773b170d46, 0x42b8a68d9a618369, 0xd8f0fb194f3df802
        .quad   0x1e8af0baafac0e3b, 0x93d6c7144d664825, 0xaff0abec37e94efc
        .quad   0x5b9271084e7527ae, 0xa149266d89db428c, 0xa19b12bc58193cf6
        .quad   0xf013f4e617843080, 0xf8fb8161890d0115, 0xa657abfdea5fa7ff
        .quad   0x4fa1fee4dd0b6cf1, 0xee1765f54c7ed4e0, 0xa48f92bcb08ef5f0
        .quad   0x3c25ce1ea5a5c4a4, 0x11ec2b4330459269, 0xf3fc5a9545336897
        .quad   0x8246e02db2f096d7, 0x68cc055dec25fee6, 0x9db8bcc68ecebf5a
        .quad   0xe92f4721092e3d67, 0x3b5caa41cb7c8210, 0x01fd0e1b4de9c137
        .quad   0x967242fb5bd42399, 0x33ff67c62b6a84cb, 0xab3ca3c30331a77c
        .quad   0x98325808fea2be77, 0x0dc7dc312f6b90f0, 0x51639c176acc3e22
        .quad   0x636f8c93811e611a, 0x3afa74a2dc96d527, 0x45bbc7b6837dee28
        .quad   0xe647c63bc868b74e, 0xcb7cb352d8446f18, 0xbab2ba14666d6115
        .quad   0xea4677a17e7eac1a, 0x64a8baf544d9546c, 0x37b5eba9dad83d13
        .quad   0x76487cc633085298, 0x638af3dfd52d0f32, 0xcecdc496b79a5c16
        .quad   0xb74e001f84b4fd0a, 0x1be2ad371c297012, 0x6ccbd70e39ec49bb
        .quad   0xf6f469d58ea4879b, 0xcec71d7a7b071828, 0x60d987fbb2f28a05
        .quad   0x063f45d41076c6df, 0xdc9d8fffa64c54b9, 0x258ee1d897c82b00
        .quad   0x395482c4537d5961, 0xae102c8795f0436e, 0x16716192ff6415d1
        .quad   0x29ac416a6d664c0c, 0x6b074765a2a855e3, 0xafac7b44a073fba3
        .quad   0x8e534e23c667e26a, 0x4d965a707214c483, 0x9deed6fdcf39a358
        .quad   0xfd3231a637779c06, 0xe8150ca6288b45fe, 0xa5adda398124c237
        .quad   0x3a7561ca64754861, 0xbaf4b35c4e442a81, 0xa52ec6c4bf19bb30
        .quad   0x69edcdbefff8e958, 0xb86cc340bd548461, 0x1efc5adf86ff7db2
        .quad   0x0450f98cff895ae4, 0x16bc705ca2297d92, 0x37bc4bccc891fc48
        .quad   0x0d525f44debe404c, 0xaadd409b21a17632, 0x1e31332be71ef3cc
        .quad   0x77d156860485ac8c, 0x61ae3f29cf1ef88b, 0xf6ecceb1768ff743
        .quad   0xbf6fb4d9924b3838, 0xc2dcd99d988edf2a, 0xfb062ac7826229b0
        .quad   0x1a5fc950924f65fa, 0x4d9447c0ef021589, 0xad62e1ac461ac8e4
        .quad   0xd9c8635ec79de7bd, 0x0dc50869b56e40f0, 0x250174487b3860b1
        .quad   0x033feab89c9c2f5e, 0x6f50d0ebb599ebcf, 0xf2e35ea2a011d981
        .quad   0xec2a547989281fda, 0x1ee89e809302d33e, 0x2885d06b63baa4aa
        .quad   0x9d246aac94f4f42a, 0x75e1b283398e021c, 0xcb28d07c7867316f
        .quad   0xe9e94fba87d39ab0, 0x2543760525eecef3, 0x0cb05826ce8d96ac
        .quad   0xc8ec577ed3333ed3, 0xb7407bab3d07f1a6, 0x9cd97a4e47ba68e4
        .quad   0x199e93bbfe7f845a, 0xc7110a43a80a290e, 0x0c9fabf13845cd71
        .quad   0xdbc428786edf47d3, 0x29488755a772c706, 0x67248b0d3a01220e
        .quad   0xf2a8b1f771710d70, 0x987bb83d8f8be579, 0xf3c75ac6068edfe5
        .quad   0x8dd3c637ac848148, 0xf26957a4d3133b8f, 0x7fde51db60bb53f5
        .quad   0x5668b2ffb837c1b4, 0x0800e89eab0dd445, 0xb01d1446c2d48e77
        .quad   0xbed5623bf08a1d4f, 0x44fe9f1e1ef84b8e, 0x4d34a1bc3207a9dd
        .quad   0xba2819f121e97a88, 0xd0108dc4fb25e11d, 0xa697481f3a36972b
        .quad   0xafe3545f077f2bff, 0x15744b64544f1ad9, 0x3a7e26f0fd80399b
        .quad   0x62719aae3c291061, 0x60180cd7a39b490c, 0x12963e9fefe424d9
        .quad   0x59e3e812e99232b0, 0x75a9538fb304d4d8, 0x18716f50f4dd3315
        .quad   0x91aab4fad5011295, 0x10bc44f7cc5a2fd5, 0xd149c407905d8168
        .quad   0x4842780d8e760819, 0x47f0bfc7d37d42fd, 0xd91800e2225ea03d
        .quad   0x658639228b028523, 0xe3a1ca45fd4bfc38, 0x59fe592856b17442
        .quad   0x7e5647fc2d8808fe, 0x9fc068f01a3be85e, 0x8bb82feeb6555c5d
        .quad   0xdeb4bfa60063c1bc, 0x2789979d07895bfa, 0xe8afcc81edf30633
        .quad   0x7657e35221610ed8, 0xa2b4638428dd60bd, 0x684a5bfeb153ab97
        .quad   0x199b5ee7bd5a5ba9, 0xe78b2d24cf63abbe, 0x7e9ea6211eae3857
        .quad   0x89362431574ae2ab, 0xafbcc5075fd55833, 0x848945ec62e5b70e
        .quad   0x8f31f0cc2b670129, 0x39735834ee4f1ed8, 0xeb8b7fae0bfaad95
        .quad   0x9c2ed8828d5766e7, 0x162c7283053b3b83, 0x1680d837804bb66a
        .quad   0x595aa67e2cdd2a55, 0x95d94e3768ee4f80, 0xb8c7bec016bed9b1
        .quad   0x3370845cb45b6728, 0xf62ee778813e9cde, 0x72b661ba23dbd177
        .quad   0x1544bb8905a8e285, 0xcf30fec38517937a, 0xaf85a2dfa3d0f4f0
        .quad   0x7ae7a6bd46d6e8bf, 0xa7e9b2d5dbb44aba, 0xd7bcfdd0d775d443
        .quad   0x383c83d07203e159, 0xc28a351bf3013b0a, 0x3f47196b150e470e
        .quad   0x8989dd06284cad3a, 0x09015c3cbd51c0d3, 0xfd23340e450c7009
        .quad   0x427876aafc9ebe6c, 0x057c940c84765098, 0x740e5d8135801775
        .quad   0x6ae4ecbb37cd5422, 0xa763a566c34a7330, 0x018422fe9984e350
        .quad   0x36b3757eae21e9fe, 0x16ef748d0638143d, 0xf3489f0b57d653f1
        .quad   0x89a69ba62b95c2d0, 0x481641e80fe7be82, 0x2c0e04506eef206b
        .quad   0xd3953d8775f52182, 0xb81323428a3a925e, 0xb75eaba0e70720ad
        .quad   0xe1a1cf8a0cdf01da, 0x1e28f40ddb5d4f8a, 0xed7989aca9eada51
        .quad   0x01a9eb38b3737141, 0xc23772777fdfca8f, 0xb28c308d07b2529f
        .quad   0x5be95540b6400b01, 0x2d4195b928841c44, 0xa4b6feb68bc2d8fe
        .quad   0xe3749ed7103ab54d, 0x901d5e156aff8df5, 0x9e5cc930e33a1f7f
        .quad   0xc869169665441e81, 0xfb48a150a0462cf6, 0x3771741fb86a7aca
        .quad   0x670b24c1385971f4, 0x47d6e7f81802022a, 0xb56f348b9a4f28b7
        .quad   0x2bf1cb04bccf8abf, 0x097900d077a8f57b, 0x854ab76134335bb8
        .quad   0x465a1a373f73f785, 0x1a86816606a4678c, 0x220b0effcb9d454b
        .quad   0x26b2ebd94358bb85, 0xe695832752a51ca8, 0xa15148951feeae23
        .quad   0x785d3d2fa19e5207, 0x77586609e6da06d3, 0xbbd02d22b30c215d
        .quad   0x412d773b88aba4df, 0x95e7003534d2aab7, 0x82a031bbd782ae47
        .quad   0xd39b3371f5861649, 0x885e5e48e346644d, 0x669eab3c03b27111
        .quad   0x54a9c7cd5f63b0a1, 0xfafe36e2b914876c, 0x618d6b9dd581a041
        .quad   0x54252aba5ed1368d, 0x49f181074c67ea28, 0x78fd8f9eb9d4bce6
        .quad   0x98050078a1954e96, 0x900a9b27565f8a61, 0x3e6709cdb6c603af
        .quad   0xa6b56d84cc97eb83, 0x4c3af5df35bc7a02, 0x2b41fb5dfa1211a8
        .quad   0xf5cd468ef0b0d558, 0x80ddd1126bd3b5cb, 0x3e03c7fc4dfcf09d
        .quad   0x25ec661360e78969, 0xed5dafefde394de9, 0xfed670e1279c3c10
        .quad   0x9a478a193a49408c, 0x0714697401022b69, 0x19718f664c4d2211
        .quad   0xae303c00941f07b7, 0x5028e618745b3005, 0xfe7a67c0d1374225
        .quad   0x67e89407b502de71, 0x3a0ea4aa81f51a10, 0x7bf6724d9b78691d
        .quad   0x6f48d43841f87d8f, 0x936d1f4bacc7c1f8, 0xbc2762692762ca13
        .quad   0xa91e674a4b8e4e4d, 0x6376410944fef77d, 0xf99631d2fb60ea2a
        .quad   0x481fc4ea3f42ea91, 0xa0df81289d133255, 0x316560ca19c3686b
        .quad   0x5adee05c8e4191ca, 0x35b5dfd28b553a0c, 0x06650cc52a735eda
        .quad   0x648a4ce206bad03a, 0x8478b4f07f116da6, 0x407a4cf773665872
        .quad   0x591c031cb6990998, 0x8e253be948f1ae92, 0x7801cbb2ad6c70ed
        .quad   0x0b61b0e8950bf225, 0xa7860a1c5240d885, 0x1e48ec1118c5efaa
        .quad   0x2fa29e48d365489c, 0x7b0903960106740a, 0x97134b3749fc12bc
        .quad   0x09e2ebd4bd1dfa5d, 0x2c090de1f5b0e1ea, 0x9c457dc3a73f9292
        .quad   0x49514fe9dbc81d92, 0x92a0180311ac45a8, 0xe9fa9c3d65c614c1
        .quad   0xfb6df093618f8c19, 0x83e137758e6944ac, 0x7f8a8bbc31ad76bd
        .quad   0x04b7b65a5a199251, 0x29df5fe395794900, 0xb6fe4cb807202eba
        .quad   0x6a2bace1272182d2, 0xba35926d906177d2, 0x3a2adf401a590c46
        .quad   0xc4faa56f7c5d1858, 0x7e92c765318b7d21, 0x92af1cd88da35a03
        .quad   0x6f225a5a8a02dd45, 0x0894fc74e16a96bb, 0x22e0ae38f08829bc
        .quad   0x751eb3362c34ddeb, 0x254a98284e3d147a, 0x2aaeaab8cfbf39c7
        .quad   0x68b088e248eb2c26, 0x3831266f625bee07, 0x10d4a53438745bec
        .quad   0x2397348f3decdf4e, 0xec5f7fe275448453, 0x316d6ee8b310f6ef
        .quad   0xe3150417acbc645c, 0x8b2d8069f216c060, 0xea9b1f234d92900c
        .quad   0x37e90c1cae239f8c, 0x9a8c94e3bb1a7ffe, 0xd36dc0e26d82c39f
        .quad   0xcb7589491597e3c2, 0x8973d8e6a96e2462, 0x4796b8647dca7092
        .quad   0x41215bbbae8030cf, 0x3d8ee0b76ca463ef, 0x546d8ddb1981dbc1
        .quad   0xafadbd49569b7eb4, 0x63f08ed439d341e6, 0xe7f9f6611199a92c
        .quad   0xd3cf4d500a386dad, 0x0e8bec89a468f77e, 0x861782c52e1843cb
        .quad   0x355b4ab2d92f9e01, 0x67ca057059e5c52a, 0x296e212a758bad00
        .quad   0x41be179f7212ec19, 0x04c81b29cc51ba69, 0x62eec3b41c272ff8
        .quad   0x6a66853c92c41676, 0xeeea3b22ac55702c, 0xab1178cc626592e4
        .quad   0x220b9654ae9d5376, 0xdd0246def95b355b, 0xf4ec9dfecabc8022
        .quad   0xad5f1db84849a57c, 0x13c7463a64d53079, 0x1726ed99a0eb3e40
        .quad   0xd66fdc38af5e0616, 0xe455cb980a24ef10, 0x66a037e2b3f4f49a
        .quad   0xc9d8d427223d3737, 0x987574900667ad04, 0xba470c14ac4bdf3b
        .quad   0x9913ebd64d64a4c5, 0x7fdd2eec7749cec7, 0x22280e836192dc20
        .quad   0xbe97be4dda347162, 0x0ca9732d1585b909, 0x8f66264c7ac4c4c7
        .quad   0xa615100f18bb38bb, 0xefe6a6947553d5d7, 0xb77d27b8bb0e3c63
        .quad   0x3e9079885377f975, 0x83aa700d9996d415, 0x76abe040dff8fe89
        .quad   0xf8fd06cd65990d8e, 0x1c3c5f1e19654304, 0x9a39d4d992506d71
        .quad   0x9240fc57b7911132, 0x33cf4663716e8ab5, 0x7d38b2884daa336b
        .quad   0xdc8f27bb1a85ad3f, 0x87a1e82a6d546771, 0xab225c35584dd80d
        .quad   0xa24d6beb26502888, 0x34d8b8462bbca46c, 0x2a979abaa5e8db0e
        .quad   0x9360003500f7793e, 0x8c9902998a84d7c8, 0x2fd1859948dd847b
        .quad   0xebfe0781c7df81c8, 0xde0a7f290fcfada9, 0x299b137691db164e
        .quad   0xfcdbcc3ecbc889b7, 0xa2f21b064581b143, 0xb64713bbafb1af62
        .quad   0x6bd021a4b4912b35, 0xeb15a7c9fc5c826c, 0xa3801fa20482fcd4
        .quad   0xffaaffc60e31e69e, 0x9c22d066c0c5a844, 0x00a71259cdc13b2c
        .quad   0x9cd0ed987ccbaa20, 0x9b04266f2fd50acd, 0x9e0b27cb137427f9
        .quad   0x0682d606bdc7b1ef, 0xebfd09fb4d37c543, 0xcc154e584d00e3a9
        .quad   0x414bc3f21b21934e, 0x4b36f9011784d20b, 0x67dc2b48ea5a72a0
        .quad   0x65127a1179dd1bfc, 0x577fb2ca485b0d64, 0xdce61729266d21f0
        .quad   0x4121fd95317aa273, 0x43162ad94e6df6a2, 0xa67e98d98adb78e4
        .quad   0x3c4303c5d8f66f21, 0x63e7d4b2798a22e5, 0x7557581d6b5af8a0
        .quad   0xda9f540e761a917a, 0x2738e76222cd6b7b, 0x020390714004a1bb
        .quad   0xb2e7d818a0779fb4, 0xf05633f66c1e43fd, 0x465a4f2e5ee78f84
        .quad   0x0b425166eff35fc4, 0xe1095f3bf6fbc5a0, 0x0e4a9909ab920ffa
        .quad   0x97e7137e3ad61f75, 0x9adaea2016aa03a8, 0x004379b91454bfe2
        .quad   0x17dd1054a17fee0e, 0x68b59e79b32b4bb0, 0x59d20bc4dfcbdfb0
        .quad   0x03232290ee2f9fef, 0x3aab28f44c7511f5, 0xeba1c9494f686387
        .quad   0x5d0a8288c461d220, 0xcb2f4e2dd2cd6e52, 0x3bca3871452458b9
        .quad   0x77e659b2bf58599d, 0xfa153d08d0036b57, 0x5bf98f6b89d8b2bf
        .quad   0x095459331720a56b, 0x9b54761a67505492, 0x5a3d7da93c56f831
        .quad   0x3375a7cb5104494e, 0x09822c1ce014c5b8, 0xde4e29b4fda5158d
        .quad   0x27511f7bc12783c0, 0x1ff31f293aeb92a1, 0xf3c8ce3e71a895fb
        .quad   0x998a0f471b7b7aba, 0x1edbc7c0723cfe24, 0x8d2b42c619f5697e
        .quad   0xa02b03bfb5ba88b9, 0x51f3484c789dbc0b, 0x98393df18dafcc84
        .quad   0x940f8ec0eff52336, 0x67e691db45f4903e, 0xf51528beff31c547
        .quad   0x1282099c28d93fbf, 0x196c598e75523979, 0x7a7f6a1ab08ac4a2
        .quad   0xfa3c6335e9b9ef41, 0xe49e36b26352cd9a, 0x93bf82b4a715db11
        .quad   0x4937252856adc214, 0xefb648344edd7a46, 0xc4bcfecbceaaa4be
        .quad   0xc16a54695b57af2f, 0xea85d81dad37cc75, 0x9655b195cd6f4f9b
        .quad   0xf358bd025cc6e83f, 0x986a2dbb2c06897f, 0xc162c85639e71e57
        .quad   0x083b679f42720400, 0xf432c47b5be0cb15, 0x220f6f2ef1fa4a72
        .quad   0xddd063f62f1ea11e, 0x1c5efef835423359, 0xc817f9c673768945
        .quad   0xaacee1b7658c0d1c, 0x8619efdf4efb0369, 0x979635920c6f4d75
        .quad   0x4d500fe7442457c6, 0x812666f0406ede5c, 0xfcf57d77eb89b535
        .quad   0xe00ced950f23b7db, 0xd01fe2dc7d93ddd1, 0xd7b3906f2a04b0c1
        .quad   0x80eb8569debee1ae, 0x0f6c8b1675bb5a55, 0x7abb29067cad4c55
        .quad   0x398af7440c868561, 0x5df42fec7f549ff9, 0xb48e062bde80dd15
        .quad   0xe65fd9dbf62ed993, 0xfb26c306046bf1cc, 0xab0641f4e5f5155f
        .quad   0x6ee95b700de30270, 0x4914e593a11e31c0, 0x9838404c614998cc
        .quad   0xe0b2bc04d3c9f596, 0x97a54af94b31fa38, 0xb9cf6fc20af4bc50
        .quad   0x1edeb404b6cdbc41, 0xe68c091afd67a8df, 0x00bc9a8409aa470e
        .quad   0xad8bec3e410ee3f8, 0x933c09ffb4350f34, 0xbbba291a8f77c2f1
        .quad   0x7cec80cb8df6218f, 0x494c9689b00490b8, 0x74bf37ce6d0280dd
        .quad   0x90e126a257a753e1, 0xfc46816cb3b0e94b, 0x01e4ea2d91b3c444
        .quad   0x1142a8399f46ad70, 0xb50de742f85fa640, 0x582e1c5f5d5b223a
        .quad   0x355159075c35a201, 0x34b4acf4ca2c5357, 0x07bf0af78d0b7cbb
        .quad   0xe8f92677aeb556c4, 0x3602a61cf5be5338, 0x269bf718b398a35e
        .quad   0x91d91d1cff1f143a, 0xc340b232fbf35721, 0x13fc50552288df89
        .quad   0x4e690d8234b7b426, 0x4de79d69d42dd724, 0xbeba3ac0efcad76a
        .quad   0x0290b6e42ab9d865, 0x97549fcee6c0e464, 0x804418d8fb4ad05f
        .quad   0x03c245793b8536a0, 0xe9a5dcb3be998ba9, 0x58c3d0ce5c8a210e
        .quad   0x2280b6f3af1a6626, 0x5d5d6d50a408bb2e, 0x2635e65b0a83268b
        .quad   0x97910ba3af549c67, 0xe7e6528195d23109, 0xc2618b14fb679dbf
        .quad   0x35a1e1e8305b9c2d, 0xe50a281ba5bd8c1f, 0x7888d80429e31aa4
        .quad   0x7b744238a15e6ee9, 0xd84663f50e1d45e8, 0xf15acc2fd27929a0
        .quad   0x62bb83474378eb90, 0x3fe5ff7f65137dff, 0xadfa35c629498aac
        .quad   0x99f39ba6fe07665c, 0xf1688b8a4aa359cb, 0x9387bb5c2080ad27
        .quad   0xe27afa64524138ce, 0x21cf263c0f0362a1, 0x6d5123c96be630c6
        .quad   0x37762337bd233b0c, 0x004520d346759d4f, 0xc9f67ddac97dee7b
        .quad   0x715818f92b1f65b7, 0xb461f1356042fdd9, 0x841e2964acaf758a
        .quad   0xe20089d35ea88efa, 0xa9cd48f2f5202b71, 0x5e52535f3fea3be0
        .quad   0x37118bb1843f3f1e, 0x8128b062f342ea7f, 0x143fc942da38cfdf
        .quad   0x3bf5051c8319a681, 0x12967915b49e1f86, 0xdace4e4d26196007
        .quad   0xc487d470825a1fff, 0x0d9cdfac2dbf3278, 0x6b8e5717fbf6ed9f
        .quad   0xea7f3fbf04ae5652, 0x0b0fd2cadcd3fea0, 0x6a5b208b002b57da
        .quad   0xe151f624ccd8a72d, 0x3a66b0dc15adb259, 0xcac6498d19a2ef2b
        .quad   0x6de5e6ad1c46f6f9, 0x0bed9c8f244880b3, 0xac4f52a1ea40dfca
        .quad   0xd0a855966a575170, 0xd40097dd3f6330ad, 0x3d268a3f2616b57d
        .quad   0xe0574bfddec05d1f, 0x0ace32bbeab8d39b, 0x0e634f4f6fb0e123
        .quad   0x0b94dda5670e12c2, 0xcb2010472ed4888f, 0x1c95027d636f5858
        .quad   0x2ec2bf8b68f238eb, 0xff9cecc9223f6008, 0x3e36d3d612ee49d3
        .quad   0x14798a7fb4a82b43, 0x83b0bcee7fbdadbd, 0xd33a8749ed6469b6
        .quad   0x5b8862d754788e2b, 0xb09f5fa6e133648d, 0xbe4a952e2654895d
        .quad   0x41403b3a8663c0a4, 0x77e832ce01ef9885, 0x8719c37bb5067f43
        .quad   0x49192cc4cc3406a3, 0x2f88d77c4b1af164, 0x6029909f3a14b802
        .quad   0x5bf9fb2bb941adfc, 0xc731e64680ad9f3f, 0xba620e5db613d2b5
        .quad   0xb37a2c549901a64e, 0x506e0260f2a8da22, 0x078778e48735adbe
        .quad   0x655c250761190365, 0xcb06f21a727fb90f, 0x10a0958ea2fbd565
        .quad   0xad666b00a9a10b75, 0x81e816469f88eaf1, 0x23617ef254547a6a
        .quad   0x36d342a8ba4d5d40, 0x41b713d2ced673f8, 0xcb9dab83f8301183
        .quad   0x7367aa1b4189120a, 0xd936f74e3d39c6dd, 0x8335b90603af4347
        .quad   0xc0a54b35622402b4, 0x4a48dc2d365925e1, 0x404ba3f38e0e9b6d
        .quad   0x0483b3e3bc871a86, 0x653c7b3421a372c3, 0x7ed2c939feca43a3
        .quad   0xac94087053442691, 0x8f34f149899a7b6d, 0x788d67ef2d7e3d90
        .quad   0x179d58e8d8c51eab, 0xb14a6f0045ffa044, 0xa40f158a42806b4d
        .quad   0x8146893f9c6e03e3, 0x8e28b2c7f4549bbd, 0x1e039d3291d60c14
        .quad   0x0abb7d5dda7e3d55, 0x20ea0b4ced03e1bb, 0xbed1ffab3a6f356f
        .quad   0x1030a26ce958a7db, 0x7e9181199042253f, 0xb7b48cc374eac2c5
        .quad   0x68eedde7b6053b40, 0x213ec973ab2706be, 0x2028c0f7197bcb29
        .quad   0xc82125e8b903f15f, 0xf770d1aa2ef4490b, 0x15f5f8bfb0d277c5
        .quad   0x666e58e449fc39da, 0xb62c2050cf7b9342, 0x70078b94c15477fd
        .quad   0x8e324f718c0b11c9, 0x5fb81ff4aee5dd2f, 0x5a1c8ce165d8eacd
        .quad   0x7bb5d3d757301f20, 0x644ea6b0c9cc1bf9, 0x43e830eabba789d0
        .quad   0x1c85ab8a735c8a66, 0x89bdcf7213244814, 0x04557dd908637ad9
        .quad   0xa756ef01ba91f5e0, 0xa9707c2671bd0673, 0x6ef0f3e54c2f947b
        .quad   0xf2ae8c3a62f63a3c, 0xc654da762a94fd68, 0xc250407b3fdbedb7
        .quad   0x53f152fa0e781fb5, 0x96e9b9c4fab84c96, 0x69b8a620fb506ac9
        .quad   0xd9289e6d6fdbfc25, 0xdac4bbe5b134d82e, 0xbf5b49fa2f5f648a
        .quad   0x70e5ae6d76212dca, 0x1554189901fb6919, 0x7ae9320112a30287
        .quad   0x979b3345c470c235, 0xa52a33e03c5f5baf, 0x1b9c2ce63ec23f41
        .quad   0x7a63cb508efd6546, 0xa54cfc7ea1dad0b0, 0x6d44247e63dfa134
        .quad   0x845151d83e3d1e3c, 0xa01ef17dc550abab, 0x9ac88aef5ba6e5e4
        .quad   0x461b9edc37feee15, 0x780a7242e34941c1, 0xcbe834c57b912b21
        .quad   0xdec017cc69fd203a, 0x2a7efece16d47b3e, 0xe35d221960c79bb5
        .quad   0x171dc96ef5eb3847, 0xcc83da5ae909cad9, 0xa4c4d239e39a9e48
        .quad   0xeb7eede309bfa073, 0x8f10b8733219a99c, 0x75409fde9078338e
        .quad   0xe8da3a373420834a, 0x4117f491cb8d4f60, 0x615023c852699461
        .quad   0x112c546a5f9c1131, 0x81b44bdd2d1ff4dd, 0x4499486195f12aa2
        .quad   0x4d24cdc1fe6e57be, 0xa44f026cadc5bbb3, 0xac129199ed29bd59
        .quad   0xfa4ab8bf05d96605, 0x94cb44b35220db70, 0x883a4016e94f49c4
        .quad   0xa8aa3cb07da67dae, 0x2bed2ae28c4d2187, 0xa205aeea2ea0e3c4
        .quad   0xba7af3d6aadd27a9, 0x74b4b0f0f7f2804d, 0xc0837cb9393cfba7
        .quad   0x8f4611881cb275f0, 0x41d2b62a67f08d55, 0x734da0750232072a
        .quad   0x46c3735f8d0d7439, 0x545f6eaadc1e5493, 0x40cba1ed044fd61f
        .quad   0x1328452a50dcf938, 0x6a1a5828cd2343f7, 0xa4862e62af29607e
        .quad   0x137870bee64bffd7, 0x71e47e28ec200f97, 0x8b51e136c8e5890a
        .quad   0x49c79b9de4719288, 0xab32f782d6e3d2a1, 0x36902bde3f2b8729
        .quad   0xd1f38b9b453c4d43, 0x7f84e26dc81a5848, 0x005af8791c4f4ea8
        .quad   0x740654d0c42112fc, 0xce3927f26a1c5de4, 0x17b2b83168b72ff8
        .quad   0x99c8820209470cc9, 0x8ee2e9c8e3fe4c5c, 0x45beea51bb087068
        .quad   0x699ea116d1465387, 0x36fa697a8f23a61b, 0xd659a60574536895
        .quad   0x0d8c76a572f020f0, 0x55eb80083beec16d, 0x15e673b783419270
        .quad   0x2af8ba427479ed3c, 0x8a8936ba91a1fcd5, 0x5339b50f9ff2bc9e
        .quad   0x24ffda1509d21857, 0xabc074d121494869, 0xedd6411f970d4fa9
        .quad   0x25d873d34f822c3d, 0x6beed4a28e5d030c, 0xb4d82d2ba45e92ed
        .quad   0xcb25443dec1f64d7, 0x98647d7f8100e96a, 0x4a282b58bad87fc4
        .quad   0x2e1d46897e800498, 0xb68bbb5cf1341f55, 0x4daa5f32ba1aed33
        .quad   0xe8c934279cc1d4bf, 0xa0fdf531cbdfe534, 0x20ac09208e334c81
        .quad   0xf325743a1e5b0e3b, 0x8d550050d05f3f7c, 0x2d3053ace3be528f
        .quad   0x4b37c06afbdbe801, 0x346812ed2b005e57, 0x4dbdc33650aa4623
        .quad   0xaa81cd38ac095d4e, 0xef1e0e52c69194e2, 0xc0e890bf4b246b84
        .quad   0x631622f259920ce2, 0xced1dce0d4d9634d, 0x69211c1455448256
        .quad   0xeedd63ffc317e751, 0x8582729b616588a0, 0x5f5212a6f77e90ce
        .quad   0x882522946a38ef89, 0x4a326fcdbfa07c63, 0xdf626be225f784ee
        .quad   0xbd2c9cd69afc0760, 0xbb52bf5eb17353d2, 0x5bcdd9084f9a441c
        .quad   0x9ecb32f82aff5366, 0x07e2677d65bc1a07, 0xbb27a6c6baea368e
        .quad   0x5cc55d4997d97e5f, 0x0fe924839ff9a823, 0xf0b116731c28e393
        .quad   0xd7e389775c72e8d2, 0xd19cf9c00af5f364, 0x6916165aab3ce145
        .quad   0xdfd7926253eb8114, 0x0576ab2acd188e84, 0x6dd883306b2da5e4
        .quad   0x61a24ffa6b413a12, 0xa071b7006a35c2f2, 0x49879e4009987b7d
        .quad   0x96dc7967f1673808, 0x9e34e561763bdee6, 0xa1010aa9e23a939f
        .quad   0xbad0e05e3d9c87de, 0xcab6e0135d273ea2, 0xc563f0cfe608a5e4
        .quad   0x3f8bc38041bf64c2, 0xc14bae7210f4cd80, 0xa379395700a58cb0
        .quad   0x2bd2bd040b5452a3, 0xffba12f7596cc778, 0x79be1ffe3f192376
        .quad   0x10c32c747a891990, 0x1cb41bbe7b906467, 0xa6f1f9def9f59b6a
        .quad   0x4ce6c278255dccfc, 0xd985b364cb914956, 0xd53f06c4b249427d
        .quad   0x0692cc9d744a4ef2, 0x9d65927d952cafd0, 0x808cda35158eb957
        .quad   0xf99b6d411a27fbae, 0x3087a23d872d5700, 0x123125f021e046fa
        .quad   0x1dc1461557fc431c, 0xd1419dbe31b80da4, 0x9906ec4d7bbcd0e7
        .quad   0x2bb29ef73cb4aa2d, 0x9ce01561966b53b1, 0xc81b0cdf9114b82a
        .quad   0xab40bf25bfe7c12a, 0xec2b014a7c71e1db, 0x540054cea1c08c4c
        .quad   0x94db50a39009631c, 0x1dc9e031cf576254, 0x76a8fd5442100716
        .quad   0x9aeea206d3fbee1b, 0xc34f6f67af0ae3c1, 0x2aa15521a9d523d2
        .quad   0x58e02ffd6c4c3014, 0xcdafe3a8aa70deec, 0x7dd66ca0d3540954
        .quad   0x097ce434d5dfc88c, 0x2feebdb92fc39d54, 0xbfc6b73322cc7a3a
        .quad   0x073f88a7099fbcd8, 0x25b8e29e4ec7ad83, 0x8d54ac37588ee7f4
        .quad   0x1765ae5c0619981d, 0x9e389ebdb495bda6, 0x67bdc7fe93d8b9a2
        .quad   0x78cc4355f311a803, 0x1eeceb18b2c8b01d, 0x8bf143fa6cc1ef53
        .quad   0x3fe0ca6eddb52814, 0x64d229374e4e4da7, 0x194d7fc1f4bebf12
        .quad   0x51238aceccc28b4b, 0x1a6829552acc76d9, 0xe8020c234c1c78b4
        .quad   0x87ae4070dfb94529, 0xcea314469417c3ac, 0x96d13331e7fb8878
        .quad   0x3ed4c12af4df83ae, 0x2242073cb26830d1, 0xc4d14b7dd6574c14
        .quad   0x2cb6085b148fd3b7, 0x354eed594d457dc3, 0x1a9b782afce671ee
        .quad   0x8a2a66b6a6f2df69, 0xdc4b8b25e65381de, 0x54e299d70f7664ff
        .quad   0x2fb416f3ee30ff60, 0x634a905019436dc8, 0x544834aa78746ad6
        .quad   0x9808b690251d8965, 0xfb88079f545f99d0, 0xeb3ba16c3a1625b2
        .quad   0xc9b22005a5202e27, 0xf799314385390dee, 0xb363f4e00bfc0196
        .quad   0x8adb9f1d7f899b95, 0xd96a9900fe85675f, 0xf9fe79f9f19e0907
        .quad   0x9f8122fab84af97d, 0x002c47f8df3828da, 0x276fbf81127d2382
        .quad   0x733fdddc7e749f51, 0xb0626ad93f03b177, 0x278b30e9fb55658e
        .quad   0x832bfe5f52397cad, 0x2d8720939e3deebc, 0x3c1e76da56504124
        .quad   0x9a7f702fd7c24e61, 0x8bf25102de7a7031, 0x71a813741511e841
        .quad   0xa4f6fb006a9760cb, 0xf22d6f1038180921, 0x4261dba9d2d62bca
        .quad   0xcccbb73b2471a877, 0xa12cd9091743072a, 0x92ba8aedad23997d
        .quad   0x01a91685b21c6cbf, 0x2748e27a8a7a8e6c, 0x0c6a7712f46efb0d
        .quad   0x59a2dcb2fa8558bb, 0x63a9cff855c2a194, 0x4a4eaf3d5ca84979
        .quad   0x898daa841a10c4b3, 0xfaa2e75f6f802e6b, 0x2139641ca0066f5b
        .quad   0x49b5fcf75bf64bcd, 0x2ac8473fa5c4eee3, 0xda27b8e36aa411e0
        .quad   0xdf71db998e22b3fe, 0xa68ba3d819372a57, 0x9189f1bc55502cda
        .quad   0x21e8bdee576fcafc, 0x9cad1f25e10307d4, 0x767cbd1142382905
        .quad   0x24ac162be3013580, 0x8b12d9f9fee56d54, 0x268fb8ca1a8e152b
        .quad   0xe60b094df5d20e2f, 0x97e48dfee73b8c70, 0xa017aa7527d9687a
        .quad   0xdba773b9b8ce0327, 0xea8e773a1904cacf, 0x29768b9409b3dad5
        .quad   0x60228e2f4941c4de, 0x93596f8a6a9d4c2c, 0x568361f610f6b906
        .quad   0x94a0c5c6a6edc87a, 0xfe8896d277f86741, 0x8fdc23d0376101cf
        .quad   0x1e93210f4440391e, 0x5c2beef67d4e712b, 0xeac6f735b123aa2d
        .quad   0xba02449c292275e3, 0xbc95b83ec6760ba4, 0xa2e15dadc540b506
        .quad   0x337f09888d363bc0, 0x7a4a6a4df336f122, 0x5c7b7283691c3e86
        .quad   0xa28595b064f9b009, 0x507acb34b46a5c80, 0x4cc1225ec35b00d4
        .quad   0x366ff042067bae82, 0x9d187ab37bead611, 0x6b7bc30e1aab17d8
        .quad   0xd0a25707542b4a89, 0x171026f1aed9bc74, 0x4aa376157e3fc686
        .quad   0xef901740a520cc4a, 0x9b7b243758b28a29, 0x84b7d6f23c9dfb41
        .quad   0x87ac5c51527c3be3, 0x568bb3cefc39e679, 0xd6f0c55a749c2d5c
        .quad   0x4470f8ab328f346e, 0xdfa095386188a872, 0x6541ffe9caa69143
        .quad   0xc8faa55aa8afa0b4, 0x64545fc74226e436, 0x8c20b90f9af1dcff
        .quad   0x3611248508a96806, 0x9697ac5462331600, 0xfa254ef65a55a6ac
        .quad   0x7de9e16bc1cb4046, 0x8c84886065cbb9ea, 0x0daca58ef1ebf426
        .quad   0x65481d92584076b8, 0x9b7731b8edef36e0, 0xf9cbdc9d9a3b646f
        .quad   0x99bfd229b52a1a8e, 0xcc967213364f95ab, 0x76ca3a99ad6fa420
        .quad   0x52d07a7d480d4d6d, 0x27f313be0ed46612, 0x8dc1c3f117927143
        .quad   0xdba273aaae0e33ad, 0xf4bbb87cbf583cc4, 0x01312dfa6ce1e969
        .quad   0x4ca6cebfadd91c47, 0x0d3b5ce67f8d233f, 0x7265ce1f00249e0a
        .quad   0xe32d4bb6396610cd, 0xb1164778b2ebcaab, 0x9f9675a6b1f3aea6
        .quad   0x3f4a577d6e41ceb4, 0x416370e427e79b64, 0x7eac099cb9d654e4
        .quad   0x925e76abf53bc8d3, 0x7524c2ceb13ff1bf, 0x6d4613fe717ce5d6
        .quad   0x81bd0923c4bd1ab6, 0x6f2b09c31a445698, 0x2dd846c974e3f3a7
        .quad   0x9d1c78a93440d233, 0x4fbc9b28f7c86d8f, 0x64f4b1099fcf803c
        .quad   0xc06a797bd92f0f0c, 0x46a0048f674f5608, 0xb31b8879c56cbdbd
        .quad   0x676357106076dc65, 0x471797f09d17587e, 0xe953f0f66c725371
        .quad   0x075a399c8b3a54b0, 0xdd95eb7cec0ac1d8, 0x61f9ee6eb6027823
        .quad   0x5b500bb2eb79edae, 0xa6b0d3db746eaa6f, 0x999f881aa595d310
        .quad   0x8b1e8a36aa8d4257, 0x053e4e418512283f, 0x2cd8404bea5709bd
        .quad   0x7fa64a37e997829b, 0xad52ea2697527ee8, 0x7156ba41f4d64d48
        .quad   0x2c1639428f9ce744, 0xbaf280201d5a6ed1, 0x258440e93a479ad7
        .quad   0x1ed8c2ab7f7e6b27, 0x42628882fb0a93e8, 0xa9392fcf00b4c669
        .quad   0x882816bb5d2881ee, 0xf8c128b11b906785, 0x08166cf07453b9eb
        .quad   0xf08ec71dd9fb6e76, 0x79b6211d01e70da3, 0x92600d71d4f43fdc
        .quad   0xeb7e8795bb540a50, 0xa256ab64c40f8f8b, 0x5e9b0bc3b7905d80
        .quad   0x1d4b17bfe5b98ab8, 0x0001010101010000, 0x0101000000010000
        .quad   0x0001000000000001, 0x0001000100000001, 0x0101000101010101
        .quad   0x0100010001010000, 0x0000010101000100, 0x0000010001010101
        .quad   0x0101000101010100, 0x0000010001010001, 0x0001010100000100
        .quad   0x0000000101000001, 0x0000010100000100, 0x0101000100000001
        .quad   0x0000010101010101, 0x0001010100000101, 0x73f5eedf4be6b689
        .quad   0x79477cace5be5dd7, 0x52116549df46d48f, 0x49c6a870222a72d6
        .quad   0x426a429393138717, 0xd77d6b911387452f, 0x7fc5be1d1490c72c
        .quad   0x8d1e2eb658655d53, 0x9b4a674d740f292e, 0x87ccdf78b85c4dfa
        .quad   0x4ed3f6a0d4c910ea, 0xe59a21458bf44738, 0xd8579fd80b308079
        .quad   0xd09f1f6d5e4cb402, 0x2943939471d0415c, 0x69001735a9353f9a
        .quad   0x0100000101010001, 0x0001000101000000, 0x0001000000000101
        .quad   0x0001010000010000, 0x0000000100010001, 0x0101010100000000
        .quad   0x0101010000010100, 0x0100010001000001, 0x0001010000000001
        .quad   0x0000010001000100, 0x0101000101010000, 0x0101000101010000
        .quad   0x0000010001000100, 0x0101010000000101, 0x0100000101010101
        .quad   0x0000010000000000, 0x5f224684c1e5b924, 0x46f9493d4012538c
        .quad   0x7ad5536092d2d253, 0xfb0124ca90c54a06, 0x570d79e996c4ee71
        .quad   0x8b608f217e91b74b, 0xa02249a58c1a95e1, 0x6003aa97559fcf72
        .quad   0x08b47874632b5e98, 0x429dcb5737470491, 0xbbc3338c1498178a
        .quad   0x7f9447d4799ffd57, 0x570bc6f80ef1f3d2, 0x7e8febcb1f34130f
        .quad   0xda3c1d14c85bd762, 0xea806fb68572cae3, 0x60652a96c22c38d8
        .quad   0xef3d0a5d70c20106, 0x9aed0d8e47324872, 0x98bb7950270fce3b
        .quad   0xf3b4dfddb952133b, 0xd6ed6e17cfb3942d, 0x12397baf82941cfe
        .quad   0x626951411d397fab, 0xe16581425a23484f, 0x9944ac0e82ad6879
        .quad   0xd6a4eda89497b267, 0x03eef7ecc0f97834, 0x320caaf21c9d567b
        .quad   0x2612630be9273adb, 0x87c1287957ad8149, 0xe3851fb3d0d558e9
        .quad   0x2bca1e725147a621, 0x89596090c121deb4, 0x98129928fec96d4d
        .quad   0x5162c975b9a9e5e2, 0x31ab6cadd3ed7c4c, 0xd2353e23144ae4ef
        .quad   0xf99215fb333d9e7d, 0x04c808c0d38f50cc, 0xa68084de1b9ff396
        .quad   0x60fc46e78447dd2c, 0x1f2fd12b60afa775, 0xbe730b7f8497f2f6
        .quad   0x6d3f2e3dd44c4b01, 0x5bf14b6b5b2691bb, 0xbe1d1532ffea4721
        .quad   0x78805359c43d25b9, 0x483755a3ec32ccba, 0xae516ac72368bffc
        .quad   0x8b5416caea663e21, 0x0ec7c3a082f07552, 0x88421721df5d1e2a
        .quad   0x5011338939c68b79, 0xae07e10c3eb085f2, 0x905b668b42708487
        .quad   0xacb17eb23e83025b, 0xe3bc64141fa7635b, 0x90da12c58a23cc0d
        .quad   0x1eae9330ca409f60, 0xbcccc771755b3a4d, 0xbff776cf35eb4e1d
        .quad   0x722ad9f16fb42dce, 0x7c97752d5fbd00c2, 0x6863196da5545ac2
        .quad   0xd228437687b3904e, 0x70309f2f6cf77e59, 0xbdaa2d1763d77451
        .quad   0x83eb1721156af651, 0xa50e1b8163b1dca6, 0xe7f21f20c21027d0
        .quad   0x203a24c79470edb7, 0x15ed2e1730ae6eb5, 0xf899b5d1ffc2f888
        .quad   0x7ae3e72f3ad81ba6, 0x16a52c9d74ec5780, 0x74f9461f279d125e
        .quad   0xdd5894de1984cc96, 0x306442f2c1f20bbf, 0xb90e246904f25727
        .quad   0x3c4458773e1e0030, 0x08a542e798eeee18, 0xe9c7d35a1dc5d832
        .quad   0xc9d1fbcdf5441bf5, 0xddc70ce0c5db45ef, 0x93e1a043da020d0d
        .quad   0xa8ea2f34d748ab7a, 0xbb469349310783ad, 0x31f04aee22902631
        .quad   0xabb5667b692b394a, 0x2f5b8dda7411f58b, 0x81f7b8276c05f89e
        .quad   0x586312d253b1e68a, 0xdc8f2acc6695759b, 0xecabe7dcc9ed0365
        .quad   0xfd22273fce8295b5, 0x8950607a4d1a01c0, 0x75d4d076490752d2
        .quad   0x2bdc69050adf463c, 0x95e32b6bf229bef4, 0xb1ddf729640f6e0f
        .quad   0xf93c394bc71b8ab2, 0x34303d6a1c572a6d, 0x99b64a7b9af896b6
        .quad   0xa3246987c98541eb, 0xd10768f39be81718, 0xf3125ee7a67356fc
        .quad   0x5fa5bd3055a40983, 0xc21bbe54fa3482c3, 0xfad5006bb1f11bc0
        .quad   0x999a3e1451a66a35, 0x4f6ea4037fc6c76c, 0xb073c9af6fc43437
        .quad   0xa03f6b5b6b8862b1, 0x4522d0c24d129fce, 0x925f9c9fbca86f28
        .quad   0xfc618342cd63b465, 0x46031c401ab0ef53, 0xb9153be9aa744ec1
        .quad   0x625386274a893b70, 0xef72b6f76ebcb517, 0x45438eef3c037f74
        .quad   0xee81766ae0ca6185, 0x5cb1a36a59716e08, 0x231d990e495e28ad
        .quad   0xa0190af6f262faae, 0xc532d3d6499df4da, 0x6944e7583f73ff04
        .quad   0xd3855828d7a3a241, 0x04e81ce546fd5cd7, 0xf2911d9dc1990703
        .quad   0x89d5ae1dda76f341, 0xefeb3247ea4ae996, 0x08f46560ac507443
        .quad   0x8b86c530db2ebffc, 0x52d17124f69b1ea2, 0x86d50962f5fd488a
        .quad   0x6d5efe26d7e4a832, 0x5cb6d92f829682cf, 0xde618c8dc5016424
        .quad   0xd7d49cb4611d629c, 0x1d18e7302220c165, 0x678897d726f52283
        .quad   0xe51870c76222c177, 0x5c6cd5944fa9b96a, 0x028d61a8d3019800
        .quad   0x604ffd528ac631bf, 0x1925290879d46258, 0x6e6096252eb6ce4e
        .quad   0xa33a650514a9d140, 0x6bce9533f0f80f00, 0x2f8c78ac8a23270e
        .quad   0x7ebd97c184337703, 0x649833da1e5e83f3, 0xaede4189ffe7e3c6
        .quad   0x4d18146d6977b6ca, 0xaa806176f97e5f9a, 0x9a50cc54e35a9bda
        .quad   0xe970c5af96297af0, 0x92441d28eb30ea12, 0x0ef5e017a55d92bc
        .quad   0xabebb8965ccaf29c, 0x17c9f12586a56416, 0xfbf69e1e989f1b2f
        .quad   0x61affe3e27e07a93, 0x2883ca81694c35b0, 0x59245c25ab084392
        .quad   0xe4b8eebe1d1ba1d3, 0xe679f2b513ccad98, 0xa93d3e2a8c40f418
        .quad   0x94ea8aad5a117969, 0x7df9708db46400e8, 0x93d0edec591650e6
        .quad   0x54186070fb1d1d6f, 0x06612af7eebcfb2c, 0x69f9af7fad4a4e9b
        .quad   0x07a8e3593054ac35, 0x7f600f8ee969c219, 0x1cf4af004f406107
        .quad   0xbaaa36e3a843424c, 0x4708989066ca677a, 0x118c2383f7f4dad8
        .quad   0x7ceb6443f268d391, 0x150e7552fb752a43, 0x81bea748d41d567b
        .quad   0xc4266e0ed107d18d, 0xfbb87ff24299bc7e, 0x122393316b171f57
        .quad   0x277a28f882150517, 0x0f38c132b4d1603a, 0xeca57be55db35dad
        .quad   0xcc0e95f9cae7e101, 0xc7de17f40623f513, 0xf444daf2835dfca8
        .quad   0x42fa979034b37d1b, 0x9f3029f6eaf6e7f6, 0x717bffd82ed4d22a
        .quad   0x37df805e9a3f902d, 0x8201613ca4129966, 0x15b1148a752c1c79
        .quad   0x21362ca76f3a62a1, 0xdc92e25fff5dd904, 0x45244748d497aa49
        .quad   0x4c03df1950c2dc6c, 0x36a79cd9b450fd1a, 0x3c066fa3a2d6634c
        .quad   0xd4f183634bd7921a, 0x42670ba21ae1196f, 0xf0b2adee71f4cd7d
        .quad   0x749988633f0f0a31, 0x7c90e0d1bbd0b9fe, 0xba426dbe826104a6
        .quad   0xa3aeb03ab733fef3, 0xc0e17a47eb908f1d, 0x84a2e4ceaaef7df8
        .quad   0xd5ec0638a82921e3, 0x303114b9fe035545, 0x1bc49e2e952425ec
        .quad   0xc87197ea606baff3, 0x6570a0cdbf3b993a, 0xba537de6d64f2c56
        .quad   0x95d5b256baae18c2, 0x969846048c297ced, 0xbef7e3b2a76a735d
        .quad   0x67698a8f27d6e169, 0x4ff6ca775c40ab17, 0x462a0c0ac16d8af4
        .quad   0x77a812c51b307065, 0x32055d48103d0baf, 0x18ae243b81884668
        .quad   0xd4e502d74a9b8f96, 0x99baf8145e4bd89a, 0x395e745c9ca093a9
        .quad   0x2330412994a42058, 0x3f07cfe70f12e024, 0x09cdb6b909341307
        .quad   0x586660a5888a1f89, 0xe8f3609d41c20a67, 0x819660517aaf9ebd
        .quad   0xb18566ae20b16395, 0x337e83dee29d86b0, 0xbbb9ae248f6f0216
        .quad   0x8c2573abe5c4ccc6, 0xf451c85a8714001d, 0x8a0fb7231c7f8e5a
        .quad   0xbbf1b9cf0ac7b7cb, 0x3681b68256533398, 0x301c765202f20bee
        .quad   0xdb15ba5448dc6f8d, 0x7fb5cd8594d69c78, 0x7880f284760ff8e7
        .quad   0xb641ea24b29f814c, 0x0c13f81f7a4dbc94, 0x298c3f8c413c6675
        .quad   0x760529be352cbfb9, 0x6bf54a5aa62fe1b8, 0xb99e9d9336858c37
        .quad   0x676d6bb4e8f4bff6, 0x7e44801e25e4bcb5, 0x6d43a909242f3363
        .quad   0x177d50c4f87dfd44, 0xb62129741575e5c3, 0x547e4f806d49fb09
        .quad   0xcaf021d7619213d2, 0xc50e7391519355f2, 0xdd743799ebf6979a
        .quad   0xe20bb25492c854a1, 0x66e2f45f296e100a, 0x8d1a6a02f0cb3136
        .quad   0x3c2ab1ae1b4254f1, 0x5f2c6a47d21f73db, 0x8a27f1f120d6ca74
        .quad   0x029cbd816daa923e, 0x186a358932872744, 0xd71a862ac2bf9c5b
        .quad   0x50c6497724dcaed1, 0x83fc5d384e1f9dac, 0xeefbc0213219c38a
        .quad   0xe6dcdd9e6a1444df, 0x4f9deb9641ed7a22, 0xa844e19c5a47e754
        .quad   0x099bc27ebd8cc5f4, 0xfc76ecb7895664e2, 0x318fb33f6cd87659
        .quad   0xa0441d427c474e95, 0xea300b02626d8050, 0xef5fb52c3c96620a
        .quad   0x3f078cd5ee5564ce, 0xcb2e55effc67998c, 0x450396739967ee73
        .quad   0x84b7b9b9fec4e2af, 0x99e5e4e456c04a0d, 0xd884a83279eadb73
        .quad   0xc67465261e939e34, 0x72dff9724a6bcc73, 0xecf193cefd012334
        .quad   0xa4ec32771c4a612a, 0x4cfac3501b8bcedf, 0xe1f97e46e9184fab
        .quad   0x892226813cd9cc86, 0x8eaad56a60cccc73, 0x23e57861326a71ea
        .quad   0x2ae13396826d26a8, 0x91bc02bd601bbfb0, 0x6b0187846d67914a
        .quad   0x1d631a8448c318c9, 0x23fb5bb26ee2bb76, 0xbfc6d31fc96fffb7
        .quad   0xbc118f14053e568a, 0xd17afbfbd7777e22, 0x16382729a2c5d306
        .quad   0xabb80da5bf4c431f, 0xf74699dd8335cbe9, 0x589213a086330ed4
        .quad   0x0ce4ad72e8eaeb0b, 0x3c5c5f67822f5cfd, 0x841dc5e770575058
        .quad   0x570f510ce242c3a9, 0x60a334c61a1f57c0, 0xeb99f1898e3fe464
        .quad   0x5eaf00584734adc2, 0xdd12988e98490a7e, 0x676d087c33dd27b3
        .quad   0x3a15977e0affb795, 0xafef179e2752f80c, 0x1eca1212a49ff080
        .quad   0x1dec72c088f1ab12, 0xb04af5acddf3799e, 0xd9703b27c6c77db5
        .quad   0x59ecdcda8cda40a5, 0xf15b910e68ff8763, 0xd8bc7cb0ff337e00
        .quad   0x4ed5ac53aae29e3d, 0xa4b7fca744435ca5, 0x4af9593df03cb2b1
        .quad   0x583b3aebfa2146c0, 0xed2ccd0304a006bf, 0x2c4301136de91e5f
        .quad   0x1f7875213db82c60, 0x61868eb79c8ca86f, 0xdac6b152f6f0f9fb
        .quad   0xd9285c4d06116f44, 0x79641ffa364821c8, 0x7ef5ab29b86db97c
        .quad   0x88976a2d97ab8053, 0xaf365d9e8f5e91a8, 0x0db1884d263a3e15
        .quad   0x882ffff737af786d, 0x078d6f070a068d4c, 0xc0bacb6f19b116cd
        .quad   0x8409b09e96910469, 0xb9857df6c6d06502, 0x361a2ec1d9c94649
        .quad   0x2b42ea14b5f88c91, 0x2d324a097040bf3a, 0x90710edf21eef57e
        .quad   0x75e0fd2b2e3855e2, 0x340e43620aedd87b, 0x231800e51896207d
        .quad   0x3a5d7882ec457e02, 0xc3e4875c0701cd36, 0xa7dad12f1f0a9d00
        .quad   0x721095a029c910dc, 0x4685cb68fd1e0002, 0x8164241874419d08
        .quad   0x2f406ab1b2c40b3b, 0x02bd11c1612bd274, 0xd96f25bf23fcf128
        .quad   0x404724af3bc3f359, 0xe83ff3b5a124e0dc, 0x61e99f6e71e563bf
        .quad   0x917445ac849605c0, 0x032fb523afe54a32, 0x7725490f109111d8
        .quad   0x322a390471981808, 0xce9e7b0d34b35458, 0xb28fa9305cb4c569
        .quad   0xaed34c3e165a05ba, 0xd7b47309c43c658c, 0xc8bccc30490416ac
        .quad   0x55b34576bac6f26f, 0x6b4b488ad484f9dc, 0xa1714174f89cfd21
        .quad   0x2f758073fe31dc4d, 0x2cfc87f5f6202077, 0xda8cfc47d3318282
        .quad   0x1c1e7b83e90a5df9, 0xb21d66a7afad7ac1, 0x53b1024c47599743
        .quad   0x6edda129b3516e2c, 0x47982a46852f47d9, 0x03def884c27726ce
        .quad   0x905d2be3157b3dc5, 0xf5608bfe89acea7f, 0x6916573ea7082fb0
        .quad   0x15fe247922589650, 0x1ad9b9688610664d, 0x286d104061ce583c
        .quad   0xb738682bb9ee6657, 0x9c9471de35e8a40d, 0xe0b98fd48ac82c5d
        .quad   0xe73ff559e454a888, 0xadfab42395165111, 0xda37d1f22904cff2
        .quad   0xab8c3d5a9610e276, 0xa4e3882a2451959e, 0x05e5932e16710c40
        .quad   0xb59f96372fd2f1b8, 0x89895f93ac84678a, 0xb56d4ed2328d53b1
        .quad   0xd0d68602df6c78a7, 0x17866a941217cf52, 0x9e7ba8c911524015
        .quad   0x05bdc6cf33196ded, 0x3bd6322877985599, 0xf60d33ea45e21dda
        .quad   0x1741e45f30e4d9ab, 0xc49b40e5956426f5, 0x03a25b8c93c6d54b
        .quad   0x07a487ab8c58a35c, 0x1486990e162d2b4e, 0xe66d07928ceecc91
        .quad   0x2698624ec5e7b40a, 0x3d2bd654ed345853, 0x3c51a357e0f8fdcf
        .quad   0x54fbc57e63509bdd, 0x19b5b369d10903db, 0x98bc30f29d0758c0
        .quad   0xe464b0d59a8262a6, 0xfe269c94580694a6, 0x2cea80c6160ebf6b
        .quad   0x894598f0d2cdcd6a, 0xc6498bdedb7abfb2, 0xb40d601aa2fc7fd3
        .quad   0x4388c4e7168737d2, 0x768ca1fb18c2fea4, 0xe6ca08bdaf477d1f
        .quad   0xbb4ec77ed20361ab, 0x9e8c351a66320e0f, 0xf9f63295bba99413
        .quad   0x981539c631f83f5f, 0xa6cb539de900cfea, 0x2cc8fe3139c6a2c0
        .quad   0x1d027a06a0eb0ac0, 0x6952938830910fc2, 0x0da8aff79041949e
        .quad   0xd064709e1856d5ea, 0xb7961dc769c0c049, 0xae82e28ec4a92d6b
        .quad   0x502727c61b0978aa, 0x342f941111cea909, 0xc73802fefc0038b2
        .quad   0xc8895c594c6f071f, 0xac359105487c7068, 0x7dc2c5e5437958c6
        .quad   0x5faee20668053c90, 0x04e6c5bd8f4e74bb, 0x808fa80360b503d1
        .quad   0xecae17b6711e3ba1, 0x38c82dcfac0bb7b2, 0x8443406a494fe975
        .quad   0xfa1bf5efb667e109, 0xcd13b189cc6ed001, 0xcff6370f138ef1ed
        .quad   0xd5846bbb5da5d0f0, 0x23d99b7aa4051367, 0x0c5c3265539455db
        .quad   0x47131270fc801b71, 0x133996d9b74f8948, 0x9c216eedf15894e8
        .quad   0x428ea6b4e80f6d68, 0xdbf8162365a54055, 0xecabd6403720233a
        .quad   0x41fb95e0f1bc9ef4, 0x932b86d932fd9fcc, 0x6ef2b4c47598cbc1
        .quad   0x15137869a6f99652, 0x2dff6007e35432f0, 0x98a8598a24e819ed
        .quad   0x23d374c08711b34e, 0x00977765f60d54ec, 0xb2e4685c8d15ec9e
        .quad   0x1ac172edfe6563ce, 0x930730ec30eae9b2, 0x671862e7268c8d73
        .quad   0x2dd44fd610d72743, 0x7e7498f142ffda48, 0x4954c42c14e4253b
        .quad   0xa7e3a28d2af10171, 0x85d3b96ebbf9ea8d, 0x23d0dd3616c2bb28
        .quad   0xfbf387ab4fffd67a, 0xf085019a1a357bf5, 0xc76ed4e7cbcc4c4a
        .quad   0x86725295f27ddf90, 0x9c95709ed679f728, 0x84991fa2d808708d
        .quad   0xa475997dfbeec30a, 0x85a843ca609b81e7, 0x7786803a8ae229a6
        .quad   0x1bb117324889245c, 0x08ef5d51cd7ba39b, 0xd552830e47887ea5
        .quad   0xa2a73aaebbc7ef97, 0x0f9a222c8bb49be7, 0xb899e7dfaae65094
        .quad   0x98d87bce6d4a3053, 0xd2ca2eb7f605548c, 0x8aaf7daab070e2e5
        .quad   0x9c762460c2bb50dc, 0x62fd04c4007b3c4b, 0xd69d4d5e98705d92
        .quad   0xd86507392dc914a1, 0xbb0ba030b1e51c02, 0x9b3aa81707894a88
        .quad   0xbf1e9c101d4dc330, 0xe64f6d575eccef97, 0x5eafce0a39b47c82
        .quad   0x7326f961b83f44a6, 0xbef0e2a7cd4c843f, 0xe4b853206f75d57b
        .quad   0xfe06c712c62a94cb, 0xebf1be7ba90a507d, 0x67be99403d4197b4
        .quad   0xbcbb0f80e55c4dd2, 0x9d43ef2e35896e5e, 0x1e8fcd69d14220f5
        .quad   0x5a4a09254518445d, 0xd7e04dbc36da4cf2, 0x5c553b40f4cac62e
        .quad   0x20d0e4a36a972916, 0x27e408cfcac587df, 0x9b6167ec9b9b35c1
        .quad   0x635762a31aa5faa8, 0x013594773a9dd9ab, 0xe2f2a7f0061e30bf
        .quad   0x0e124afc92e5e5da, 0xef30cc300783bc75, 0x0f713de7b94c117b
        .quad   0x712bf5f946a00d22, 0x92d0d6a10996dc85, 0xf0f3d51c9ce11c54
        .quad   0x865b78f8a00ef96f, 0xa9b553419ae64ea7, 0x265a29bf0446ebb4
        .quad   0x4a830100d46d327b, 0x80c027aa231c658f, 0x183c9a6639e166a2
        .quad   0x0ccfa5950dc9f6f0, 0xa44b0f2c0da51053, 0xdd79107fa6141160
        .quad   0x99033def6efd7865, 0xf147d32240a21cff, 0x6e63460a810b3a0a
        .quad   0xbad8936ac58f2b26, 0xe4b2b935789013f6, 0x6e13f5739ce856e1
        .quad   0x1d68be7c887b16b4, 0xd1c4c4fc0effefa9, 0x15eea2f250de570e
        .quad   0xaad7d16509eaa1e0, 0xd5aff72e77072157, 0x9d931ee9ce8ec480
        .quad   0x1721301d53b87273, 0x771c99d0074c1b15, 0x65cf38502562459f
        .quad   0xa6356c65a97993b5, 0x780f905eaeaa0f70, 0x559abee1fedd501e
        .quad   0xb0451e653ae53b8b, 0x6ecc455d603615d0, 0x2bcffd87de22b814
        .quad   0x646a4fead349c3e8, 0xff675c22d45777dc, 0x0b7e5f9f3e5dc6a3
        .quad   0x3843acecd400b1dd, 0x963d2f5054bdb49a, 0xf39b38f63ad353e0
        .quad   0x265c0fbee828dd47, 0xba049c4db30cae4d, 0x6d2f7695c648f814
        .quad   0xbde57baf1e4b315a, 0xa9ef051b86f2334f, 0x6b68be037a7b2b71
        .quad   0xc972955fc1d1be3b, 0x38de1aafe4f8e2be, 0x03bf9476ff493f46
        .quad   0x61996bc78b068866, 0x38be3c6a30f7ec7f, 0xdd7e461cd3064a93
        .quad   0x32f24656d944b066, 0x8beedea6c472dece, 0xe3934d8d3d6779e8
        .quad   0xb7c0eb349a312325, 0x9aaa3f371950ede7, 0x363b99aaf73f22c3
        .quad   0xa13a569b1c5f804f, 0x6f4426bcca6b3a46, 0x489ef361bfd99ca0
        .quad   0x2cc63de1336b318e, 0x9271cec0362f0901, 0x89afa748794bacce
        .quad   0xd2a26873c8f00c01, 0x3ee4383787ae1cff, 0x00c44c7af2c9488f
        .quad   0xcd75d342afd0f695, 0xfbafba52351f65e8, 0x7214a35e400df20d
        .quad   0xad8abd57d792f273, 0x68e7db1dc8f7d98e, 0xd0d7c48940ecaadf
        .quad   0xa66dce01f45d80ff, 0x5895c10bcb673560, 0x4f5613b3c766ca02
        .quad   0xb827a18b0076b668, 0x652ea4331f5823f7, 0xd9d632dcd7e7ae89
        .quad   0x6d4d77fa9e0a245f, 0x97bc8fc0dbb4badb, 0x9454388325317cf6
        .quad   0xc452518c797b32aa, 0xcbfb30836c02c842, 0x867bf6daa6c8602b
        .quad   0x32f5ac306d9974fa, 0x10a0e93c6fcd3eee, 0x57e33782f0b0d51d
        .quad   0xe71943203b750205, 0xf9d8fbc8fd11666f, 0xf3d14ed2a179c439
        .quad   0x8ae4d0b8df6dfe2e, 0xc66e6e867442f57e, 0x2c70bcee7d7e2be8
        .quad   0xcd3ff5cb31b174d9, 0xf6785dc9b484c491, 0xa5117c7ba465f1b6
        .quad   0xb20ec79b5bd5c397, 0x9e20a328c6b8728f, 0x6252d0ecb8ea3e5e
        .quad   0x2a70310de7a6756b, 0x51d0cf69d753a3b7, 0x62d9012fe245983f
        .quad   0x71a81005e68ebe0c, 0x273d013bfd47d9c7, 0x121c9c9d08a613a0
        .quad   0xbe3f8c20776bf9c5, 0xd8ccaf196af3f944, 0x0cc9cf7904e5ee91
        .quad   0x3c1b6c6296db09ba, 0xaf3eea246c09f439, 0x0be7d087760f086b
        .quad   0x7e0680485a3c21f9, 0x8dda70540504e74f, 0x73b60ea1a29771d2
        .quad   0x87b05b856d400ee1, 0x5e5a015de6c1603a, 0xfad1efe6f8c0c0f3
        .quad   0x67842d945348cbaf, 0x40ecbdf59f0f11c0, 0xc890e4471e7234c6
        .quad   0xa059bebc47b4e170, 0x8cee302dcd746d51, 0xefcc26619e0706f1
        .quad   0xe27c63938d31c350, 0xa60357d8c4a08013, 0xb4109065741a0e3d
        .quad   0xde620c56c1033f1c, 0xeeab753c08aff2fa, 0x43e2175f664d25cb
        .quad   0x99df28d503c0b25a, 0x15412613d3b8e7d7, 0x22e035fee1a017f9
        .quad   0x38041b952c2668ad, 0x16759a9ac2e3135a, 0xe6b85fa4fb83a51a
        .quad   0x664993ab25178133, 0x367b4b73cfe15f13, 0x4dcdebce45958c42
        .quad   0xa756b77071d91bd1, 0x5eb9aef07c7312a6, 0xac4998c75ca96d59
        .quad   0x7c850401256c084d, 0x1e52ad8aca9828d8, 0xb0e1756eb273cb5a
        .quad   0xd6c15225390e4609, 0xeb35f83f57793baf, 0x66cf80f5c18afe8e
        .quad   0x4494b3f4a7c8f304, 0xe710ef21f2c20c55, 0x63ac452d61e358ba
        .quad   0x49a7d05eb3e12888, 0xdc15630b32527d74, 0xe0c6548678ab6106
        .quad   0xf164e6ba8f2a1cd4, 0x7c2dd9e71bdfedf0, 0x7f9e8209c720b799
        .quad   0x362e64b2654cc219, 0x36002069863cef6b, 0x7c5ab667b7d2a999
        .quad   0x8ffe92f29686d86b, 0x2186e92ac50ab292, 0x45e7858db812caea
        .quad   0x59365bdfe019ab25, 0x29d95ea432fefc51, 0xd5a1a066c71fbc86
        .quad   0xa6e59cb89dea7cb7, 0xd7d99f10647fc8f7, 0xcd91b498a9b83bf0
        .quad   0x0af4858f33127883, 0xf1b5e14ecafaaabe, 0x4025dba3cf1ec57d
        .quad   0x09dcdd75ac35c864, 0x181da78a496e7750, 0xefa41e2ece89652f
        .quad   0x33be5d72f41d013a, 0x784d784cfbae5f92, 0x4af4086cd708071f
        .quad   0x611e3e1dd4929f36, 0x89a15c6cfa39e1b9, 0xd83e592f614f9398
        .quad   0xbe895afc45a941e0, 0x508cf5a00cbb5886, 0xd849e7c30b422e74
        .quad   0xf18b6cc87f03fefe, 0x781834e60a1a2e6b, 0x6781dd26a4687890
        .quad   0xc85878383904a0bc, 0x21557f048c8ee4ad, 0x0b074b24f0aed39e
        .quad   0xaf102e966353e9cc, 0x0f5c57e757fba042, 0xf5eaf0021dfdeef8
        .quad   0x2a329e7565848b0d, 0x34bc8b1caaa46a59, 0xa716766ab9a9391f
        .quad   0xf8639742b5ef1eea, 0x6424c25c6e533091, 0x6b2b8bf980ae6f69
        .quad   0x6f29e7740a569fbe, 0xdd5611118a5d7aa3, 0x90929b89c1681beb
        .quad   0x4fb4c41c64d462e7, 0x7e7b6513e79acf6a, 0xb84c3e4f623aa1bb
        .quad   0xf5c3de1172f7912f, 0x281eb064098181f1, 0x947688b3762c4507
        .quad   0xcb8e1a90627e6684, 0xe54d34233193742d, 0x2b9aaf40a4a544e4
        .quad   0x66b003670f1f8274, 0xcdfd886bd227a908, 0x01b1140af6abe82d
        .quad   0x82e3074ebeeff631, 0xa4e505a9a87a0da7, 0x6afb5b00690cec54
        .quad   0x873c9a4bd57d1a6f, 0x64e4ed950d6fff2a, 0x3c0268f0e0c04cff
        .quad   0x4cd40cb1fc42716c, 0x05fcf31145ac2653, 0x66db9ec93614ea3a
        .quad   0x7d86f57642eeb2e5, 0x541d51917f0c98b2, 0x39300546083d79a7
        .quad   0x0a6ce491e5371785, 0x83432ce07bd6a756, 0x95bed50601514cee
        .quad   0xe7b8f06d5694474f, 0xd9b82d856d7450b2, 0x269e09260fc9cee6
        .quad   0x0e1347985415a7e1, 0xdffea03249fb4ff4, 0x9443bd28c6a06b1d
        .quad   0xe68ea8eb417bde61, 0xfa012f0cf3a1fe7b, 0x8974e3dd2c5f8653
        .quad   0x844634652b595818, 0xc78d8dd14f885bcd, 0x5cda67e581908076
        .quad   0x3a10c34686cca986, 0x86cf3ae5c641ab8f, 0x89a2eb8da32d16dd
        .quad   0xbcd50fbf10ddb3a9, 0xe191c261838d0a3a, 0x43dd9a3dde3a8e00
        .quad   0xc71a514cf258dd70, 0x9bbcd8efe91115cf, 0x93ca79a7337a0076
        .quad   0xccaf102e2b53b3e3, 0x00b47f56207d8759, 0x489d9f08ab9246d8
        .quad   0xce53db23d36ec787, 0x9beba3c023c63f17, 0x361d8e0a7ef95f9a
        .quad   0xe14415acbc752ccf, 0x76a69e0dec3b3bd7, 0x95476a175ffe585c
        .quad   0xc972e650e65d8bf2, 0x02399fe7e195868f, 0x7adeaa2efd061733
        .quad   0x2fc8d1f11d1daef9, 0xee722c0b3d4bc78d, 0x3b9239c5c49adcdd
        .quad   0xd4ac24bad6b26f49, 0x190c4eb2ade205b9, 0x99f91dfb84fa879d
        .quad   0x53b080a73cf8b810, 0x1ff22fe317b84146, 0x7ce733f779b34949
        .quad   0xfe8780476779284b, 0x667b3cc4f4c357fc, 0xf6c8a280f923680d
        .quad   0x3914563a384209c1, 0xc6782decbe06bca3, 0xce6acc172afea5ec
        .quad   0x5ff938b8414f56a8, 0x9268b610597bc6b2, 0xbdb70ae4d69413f8
        .quad   0x686e89048da4b2f1, 0xb326ff73e2add42c, 0x90af5234d25dc1fb
        .quad   0xe48146571e2f2279, 0x871081e90f06e702, 0x5a041014fe749918
        .quad   0x81b03cf197c14ac8, 0x18d430d5eff6c540, 0x39c4625251a5e2dc
        .quad   0x0ad667bfd8ce6594, 0x7786ac1680a9c3ef, 0xf2082b5d2c6f8baf
        .quad   0x039b3c61373b8072, 0xce18f0caa3929aea, 0xafb5be54378b04b4
        .quad   0x656692c7e877341d, 0x89911ddc46aabe2b, 0xf04553a668dc5b9b
        .quad   0xb8f1274874570349, 0x93e8a26c5c973f68, 0x6ec4d39eb70f4617
        .quad   0x7e9a03f434e2d41b, 0x00efcce3500fe2e6, 0x8fc6a4fdcced41cb
        .quad   0x14f9499c22e83958, 0xb3a020020b0f57ea, 0xbe6657645b9da8e2
        .quad   0xe08bc5c79494db22, 0xb6734dbdfe83041b, 0xdeac4329b30b53c1
        .quad   0x5bed80309134244f, 0xc3c3daeb08274542, 0xa6335e611c66e396
        .quad   0xb494625ff24de6e4, 0x1d43502e8f555e60, 0x33464caa7e73029c
        .quad   0xac07d664f1fa2c2b, 0xdbdb7f4fd4db9281, 0xfdb11971c1757d30
        .quad   0xe56aebe067a3841e, 0x46a723a683fff236, 0xb78ed942e235ec85
        .quad   0x9ae0b859ffaf3726, 0xdacc61a1b46be297, 0xe6cf828a0eab6753
        .quad   0xc1b4239f61f599b3, 0xa55667bc9b3e3184, 0xee287855eb718aa6
        .quad   0x41adfbf5d5fa0f19, 0x4c51252f8becb44b, 0x927ff624638aeee8
        .quad   0xa81aee4fb6b125f2, 0xfda3db1d93ee234d, 0xc61dcbca4d331ec6
        .quad   0x4f1520bb91b24900, 0x920b56633b3ef30e, 0x425d8d3d1a2ba077
        .quad   0xdc025b6d9db72026, 0x5e004e701fc20d66, 0xbbf183dd17ea6f26
        .quad   0x882467a2b9c7c1e7, 0xce283c4a10318b6d, 0x97a5a42719966e91
        .quad   0xa4ec5e262d29f1cd, 0x1f6eaaef5eb45648, 0x6d92d1397e99a757
        .quad   0x65c3f3db00e33981, 0x69a7ce5b272d1ff8, 0xaee93d16ec4a2c7c
        .quad   0xd5591ecc4006ebb6, 0x8d978d3cedf142ec, 0x47ee534b1aeb28e8
        .quad   0x5c1b92f380257a8c, 0x8f43fd6068d4452a, 0xa5d10242c6a5dc43
        .quad   0xc766a4b186618375, 0xa3e8595478019133, 0xc8ea8c9c3fbdb5fc
        .quad   0x654262657dc9ddda, 0xc6dcf2b4634ab99e, 0x409e7c4bcb632f2a
        .quad   0xbd906b25fb9d07a0, 0x5390fa0edd82c3ba, 0x14e8effed4870e38
        .quad   0xe3fd32e6d446ae4d, 0x55bcfb88fdbb8fca, 0xc750b0bbe3463110
        .quad   0xcd4623066ca4b295, 0x0b067458fb1d1137, 0x8f7eb0b43ac0e40d
        .quad   0x6df1037aef46fc31, 0x3d916c74180b361e, 0x9193d35fa3fb158f
        .quad   0x91ef289b3f52a595, 0xab5bccdcb69ae601, 0x19104f412c1613c2
        .quad   0x59854de7f4286c84, 0xa7ee3c4080dd0445, 0x505863d2f3811b04
        .quad   0xf03d5e89ca11dc8f, 0xb1907e51554a0515, 0xdba329ead20b64b9
        .quad   0x8ceb09f6d3e0b681, 0xab3fe57df9e0503f, 0x015d396034dd2dcb
        .quad   0x7f9b736edb12ff41, 0x636f36aa1bea95b6, 0x52fb0e764c96eaad
        .quad   0x587faf73c1bc140a, 0xaa8258fc1c83136e, 0x337bea01069edad6
        .quad   0x049f5076f7546a41, 0x9912322b342f4142, 0xbcedb9a1216ea3c8
        .quad   0xc7d11fed308ef693, 0x1872450d7e0863cc, 0x4b8df5130176d523
        .quad   0xae9206ae61c1c7c7, 0xc998e2ea1bdb6e55, 0x138176f9307e4540
        .quad   0x8b371a0991124592, 0x5e1cfcd1dd7dec68, 0xf8dac20eefc4a9ec
        .quad   0x0f55051b556a1934, 0x767116129777bad8, 0xd33f900dc5b55d01
        .quad   0xb8e0bc370f2ea77b, 0xc18b125215b5e6bc, 0x652ffa5f2d4f0cf5
        .quad   0x97b30ee03baa8fd7, 0x36b4adc96bfa253b, 0xc0b1ca44eebe1754
        .quad   0xfaa8ef958690b6cb, 0x9f1b43616ffe663b, 0x4c8547aefc2e0215
        .quad   0x76dcb1fcff39c624, 0x8a5a61b99051db4b, 0x9b089853587dd8e9
        .quad   0x52a5a9f062fe7dc1, 0x46864b2b9fe125e9, 0x91d43e82c1c0dbd8
        .quad   0xec671ae58ed353b0, 0x06f465334045b88b, 0x2fbb645f527c68eb
        .quad   0x90b061ee0b75c866, 0xe3a23ec6232fa0d5, 0xe2941cc84c86238d
        .quad   0x5df184ea0829eee2, 0xfeed4dd9ecba28bb, 0x1f52688b7a98a364
        .quad   0x4b107618b67da390, 0x4845367d78aacda2, 0xaa0239560de9c1e4
        .quad   0x3dc68a427e81a756, 0xd1564d4b5218b290, 0x622f803033ab5fc5
        .quad   0xffa3dbd1bea188d8, 0x3eca151f44610733, 0x752a024b1e1735f5
        .quad   0x76e3401852e50c44, 0x6430ba511e65d2c9, 0xd1523ac1f9a1e56b
        .quad   0xbb0ad6c0c61975e9, 0x5dc12f94a5ef2bc5, 0x24b0feb4e21db833
        .quad   0xb57bb707701896bb, 0xf3e16e005450e33d, 0xb14b2a523f1c7121
        .quad   0x7e8a7299485d521b, 0x9cc31d62f6396f67, 0x899943bcfc9c4cbf
        .quad   0x80e019c47a064c7f, 0x44c1313b7dbdbc9b, 0x53ac8ad9e2bf29dc
        .quad   0xa07216a69d05dcbe, 0x5755c1df69a11f62, 0x8678a509e7bd623b
        .quad   0xd857ba4c791d1cc1, 0x48bc60e18cebc7bd, 0xb380289514599b74
        .quad   0x5a83352e39aab1cc, 0x113267ee1f16bf95, 0xafc2ab07b6c4ea02
        .quad   0x1a1651631a88bf8f, 0x420a0299517c1b2e, 0x9ba1f8f6d9709bb8
        .quad   0xaf44b0425729e97d, 0x90df7fb038881852, 0xd03d29ef17294211
        .quad   0x5a92519c4e19452e, 0x17b2f11bceae2e3e, 0x320f556292cd9c59
        .quad   0x962a6b84e62ae2ef, 0xf0f7643f77ce4fb1, 0x17e1865f90bfc133
        .quad   0xc4a2f253de642ae3, 0x3627b880a6a10ec7, 0xe5eeff24053cdb20
        .quad   0xfbbca28dc708da01, 0x3e7e697a561784fc, 0x9dba534c79b253f6
        .quad   0xc440eca1912434b9, 0x9ba876eaf08dc0ba, 0xb0efaae5036191f9
        .quad   0xed6af7a8db112784, 0x278f3e3470287d34, 0x5141f30564e46a3e
        .quad   0xeba3f991408dc60e, 0x831e4bb29794d97f, 0x1f57504c32eb8f59
        .quad   0xd9c06ab9c32d601e, 0x06d03cf21e842bff, 0x348d047188bbc9cb
        .quad   0x4bd88f6cdd81d7ef, 0x1008f2d18e31fd87, 0xcc510bde17fadac0
        .quad   0xff885e38b72e21cd, 0x8d7639c956f48dad, 0x368a9e49977f85d7
        .quad   0x762c69cc224633b4, 0x6699d7c53f8c8086, 0x5565e3c7506621c7
        .quad   0x9c369efc8c73749b, 0x5aaa34a35c6f8330, 0x5c09e8ddfa8ea6a1
        .quad   0x326812d44902fdac, 0x48dfbd916bcf7710, 0x320f9c369bbeefb5
        .quad   0x25253c5cef276f4e, 0xd17c2f38e49f9a74, 0x622c478a095780ac
        .quad   0xd6468b19c71e3569, 0x95187ffce561d414, 0xbfb875f91734d3c6
        .quad   0x70bc943a1517ddfe, 0x9e83745447f11024, 0x9b460bad5f5bcec3
        .quad   0x6a384ae2eba4806a, 0xfdc9998ae69d390d, 0xd0b8425e2ce05c84
        .quad   0xe28d974917760500, 0xc32f0d2b679de099, 0x5b58335dd795bb35
        .quad   0x2613b4ebf950017a, 0x051ea2e8ae4b2049, 0xea5f99a104eb9671
        .quad   0x7bb8bf1afcdd491a, 0x832402f6e9ef6618, 0x09ca9c8b014a2e01
        .quad   0xd794cb3cf52b7c49, 0x58d975383698be71, 0x63dcdcaddf7ec375
        .quad   0xa523fa4552f88518, 0x821dc7f657be8a95, 0x558dca5071f0af0c
        .quad   0xd01902ca6accc8c1, 0x778694aa87d3728c, 0x5bf539d7e5a0b59f
        .quad   0x081c8613aac26365, 0xc0acfb319c2afa52, 0x162c66d15207dbfb
        .quad   0xb391c9bf37eb7c32, 0xdf58087cbf322d46, 0xf3a636a76a96d6ec
        .quad   0x176d07748b24af57, 0xdef9bf77fc33f686, 0xda16f185f377b3d1
        .quad   0x989ef625af67b5eb, 0xf6bbe66e66f3359a, 0x68ab28cb16c26a5d
        .quad   0x5566e9e6779698fe, 0xf58942411e40071b, 0x52e99597fbf0c0a0
        .quad   0x940b7c1d03215b8b, 0x6483fc1aad6b9bef, 0x52908cdf2a820f13
        .quad   0xd01f96292d733849, 0x853587e74f605a62, 0x893874ee56c1de9c
        .quad   0x61f6875fdfd5de35, 0x20a49bd19ad11a6a, 0x6fbd03d162c3e457
        .quad   0xaa230d6b8b700e80, 0x78860eb940328bd7, 0xbb2014d0338e3e5d
        .quad   0xd0c20bb23980e0a3, 0xa67c4359d1c1321e, 0xc4c90fa970dcfb5b
        .quad   0x27db8c4efa456aa0, 0x81a915e51d07d73d, 0x8980495476a6947d
        .quad   0x3df9ed3c6f5777e7, 0x51a17bac05e4fea4, 0x57e1b9ef014f7f1f
        .quad   0xf2d8f0d7b01e3115, 0xa94c2c8484478371, 0x130394479865c612
        .quad   0x5a9602b8ff075d5d, 0xc4a8ec103a076506, 0x203587d9926f9442
        .quad   0x950fbd3d8e9e394d, 0x9d2da67cfe293de0, 0x203893e683633c8f
        .quad   0xaf179631ce0da22f, 0xa85dd455be3f53b2, 0xd464434d422506c5
        .quad   0x4335d7b6ab848c25, 0x46375c8299caf756, 0x7b1d016749715dc5
        .quad   0x6b72c9b6c57206ed, 0x7c35016d64e2df31, 0x640e8083a0942519
        .quad   0x96d764348343ce6c, 0x6a0c4fa474725e1f, 0x89d64af456c50bed
        .quad   0x88bcac4d2a1c25ed, 0xa4713701945487fb, 0xd4a2531c3899174c
        .quad   0x24cfbf68372e3a02, 0x8c44461f924b4561, 0xb17e4f9ac4b078d5
        .quad   0x9433dd18240c43ea, 0x0ea677419b3d5a65, 0x8c052e28ffe53384
        .quad   0xfea13d9c6005354a, 0x2a15b07ca9c6c4a8, 0x1dac816e753472e2
        .quad   0xf2e6f07f5397fc7c, 0x14778f1ad7f8a936, 0x0d812146b1f8fc75
        .quad   0xe9ba6e82c7690394, 0x0f504c7017e1ae9e, 0xd3dad8dd3010ec6c
        .quad   0x40c27a014f696281, 0x77f46f7198536b3b, 0x3b0e1659ea6afcb4
        .quad   0x7f5d9a5692584e57, 0x2407122eea7ea44f, 0xc473f2fb68137cee
        .quad   0x4fcae695edfacfff, 0x3b34279280b070c2, 0x49a094c6b3f00095
        .quad   0x96020bdd7e21ee1e, 0x746eab2b2cdaa363, 0xd5263b4c6303a18c
        .quad   0x499e3501de4e6ed2, 0xf8dce6f3c612b601, 0xf0e0b57d2d0ba359
        .quad   0xfaa1ac1ce8e39350, 0x9f55801c3f2393b2, 0x8f2a19294f01af48
        .quad   0xaccdc36ad5b99443, 0x620b40821bd8a102, 0x6ba86abdb58b4df4
        .quad   0xc4972b7b71a3a0c0, 0x43961372ca63a3a2, 0xc00ab16724fac7bc
        .quad   0xab85ccfdc0ce0a1d, 0x49933ff7b3b4a9f5, 0xdc021efe87a6dd0b
        .quad   0x1afad228fe41fd70, 0x7e4aa0d6bf10ada0, 0xe406a2bb3fd9eaa0
        .quad   0xd42c5b027ae44758, 0xc0a6bee9684b6609, 0xae52462c760f6f38
        .quad   0x01ad1c1758644ac5, 0x9deb123bf2391446, 0x54fdc6909c125e88
        .quad   0x39ab743ca8ec5185, 0x49822bac7b76e7fe, 0x7b6351f035e69ecc
        .quad   0x99ef9659b238cafd, 0xc22702c7b97872b0, 0x505d7ff967453395
        .quad   0x4509ba12abc1026e, 0xf12df7ca870b7e49, 0x1ba10c89b3436fb8
        .quad   0x5473da2a1b8e0ae0, 0x6b94dc20fcf72d42, 0x621953620ce5ac48
        .quad   0x5814571773790e5a, 0xae8ac822bf2b0c94, 0x5152b93dafaca245
        .quad   0x46de504ef5869071, 0x2a50d6daa73e40bc, 0xffe77aaa228e6b7e
        .quad   0x4ca0d5ca02f0657f, 0x16c274632730576b, 0xef151c2e3ed3e6b6
        .quad   0x6d39432cf21467e8, 0xdf15579e4053282b, 0xf462f4c7221bda58
        .quad   0x811008bc3a39959b, 0x549a4a6f093e0e1c, 0x7a296a9429961712
        .quad   0x3521d3387eb3a6f2, 0xf31aad6bd00509b0, 0x21b34e0f0f8bb9d8
        .quad   0x7db101c6cf51845d, 0x5be8d4c77bc1ee68, 0xc9c491f1dd9707b0
        .quad   0x76bc6fa48eee1a1d, 0xa46fb41e65c79198, 0x239ddfc5047c9db8
        .quad   0x83f303bedc31120b, 0x387863a23dd1155f, 0xb19e1a38c6b95679
        .quad   0x660ef165b00771cc, 0xcbb15aed6f1e8df0, 0x4bb654c8cf25fd22
        .quad   0xb04fbd90f160c6bd, 0xa6dda193fa168509, 0x34d90b7639e69493
        .quad   0x301f7ab680a7519b, 0x448ab2131e63eb12, 0x8428deb83ae9047a
        .quad   0xf42ebf79f7bc1e25, 0xbe35e91c3b960f7c, 0xde3a1be870dd7331
        .quad   0xd27ffbeef8e24867, 0x489674bd780879f3, 0xd5b2027d1bcd906e
        .quad   0xbd088ea0bb4e236e, 0x931284899829df6f, 0xa121e3ed0642cb8f
        .quad   0xac84063e9b42ba64, 0xd96f9106010df3e2, 0x6ccbeddc7678ec7e
        .quad   0xe7fcfce9d02a9c43, 0x4cf2a233c1d1a5c8, 0x603bb8ba85df44bd
        .quad   0xbf8e1500c78739b5, 0xa234ce26f651f467, 0x35a2dc1f56bc8d14
        .quad   0xd5df0cacd3e7c05b, 0x8fab1924448f198a, 0xa672516e61db8a7f
        .quad   0xc914381f2ba63382, 0xec60df4e9611cb01, 0x912b126daf933674
        .quad   0x252fcefdc5438cbf, 0x4caed9abd57c94c4, 0x4d0f9bf7fc97aac9
        .quad   0x541fc067f821496b, 0x09980afc270d7d86, 0xc900813d4ffdafea
        .quad   0xc7cf73853c79bc8b, 0xbbde08d09f919360, 0xe59c437fdf9ca68b
        .quad   0x6211beca18d58efa, 0x60194e7cd008ec77, 0x83918b6958cbeee5
        .quad   0x87ea2154eab6a559, 0x39c1ccf66f109b02, 0x9255c6b25e1fb57b
        .quad   0x8736036971862ece, 0x45e09d9891e6aadd, 0xfc9db326b2aec65c
        .quad   0xdec50f7d1c8590fa, 0x05023d8a3329020c, 0xe027dd64d8982d81
        .quad   0x92ac32e6f63bb8c2, 0x7541d9660a0a0a76, 0x3db9e5ed2f8017d4
        .quad   0x814a0c855ada5c8a, 0x149ddc4705cea345, 0x7a8fad743e9fcd1f
        .quad   0x9e5b93eff7849758, 0xf83703f0aa99d0b3, 0xd53ff10b451b8493
        .quad   0x7d3832c9325b0ffd, 0x9462f04411bb8ac3, 0x707220c5746c61a0
        .quad   0xf6182f0081f9a6d1, 0x4e59693c4b6fc08b, 0xbbc825a13df0f63c
        .quad   0x84586447fd364f44, 0x7e366917504e5f6b, 0xc62feb66146207eb
        .quad   0xdafe22ff053e0b78, 0xc6f643e69bc7121e, 0xf492525c4387a3b8
        .quad   0x6670ac4a0378ecf9, 0x87c7defc304601e8, 0x0f556ce04c4892cf
        .quad   0x43fcc1c53ec2b69b, 0x1a25de5a869d3513, 0xbd9a4d2dbb291669
        .quad   0x3cf94cde222afea5, 0x2585fe9a1b35b2b0, 0x5d7c836a9796956d
        .quad   0x3def9797677eeda2, 0x01dd45365f6c85a5, 0x8a8a50be1883a7de
        .quad   0xf1b08374c6ca8af6, 0x9db81076c65eb3f7, 0xf5f435998abedbf9
        .quad   0x35527d59acf3d811, 0x127072e862e6a8ad, 0x5c900c303998e3d0
        .quad   0x5c1f4207f4420a50, 0xb57fc7e85a44dc9c, 0x8b797acfb7eed12a
        .quad   0x9c828685bb90f9ba, 0xe3ec76738790be70, 0x9373ac3285994909
        .quad   0x23f7b69354a0fc20, 0x9b466827f81ba63e, 0x1c7596a9bea9641d
        .quad   0x48997c7e47f75603, 0x957afc62af2eec05, 0x5917e0127ad2aef8
        .quad   0x0436bb72ce143e0a, 0xc0b947d6c8b8f73d, 0x1290491fb8c056e6
        .quad   0xd83f3b4144442600, 0xe03dbec5a214610a, 0x36c1cb84ea43eb79
        .quad   0xf3362ff11332ffe2, 0x23f8c837a9ac5cf9, 0xa48561a13fd3dc89
        .quad   0xc056ea97d946b0d8, 0xddbb88233f084597, 0x0e6cf5a586569fd8
        .quad   0xb43277c73b4e0904, 0xbd695a5a68fcac45, 0x0fc6fc4018a220ed
        .quad   0xcb0de3c8b155edd9, 0x7c4610725ec54dcd, 0xe9c8b8babe046252
        .quad   0x5e85783f8216e646, 0xfec7eaf6775965bd, 0xf563c431fee5ad1f
        .quad   0xb1753cfecb965f9a, 0x734e23b5acc5d348, 0xa3d66fff506da175
        .quad   0xe22e05aa5a4993ab, 0xe5030f029c5680e2, 0x469807a64b826fd6
        .quad   0x0de63cc3bbbba34d, 0x412c6d309c477f5f, 0xe98a62f45f4c22ca
        .quad   0x63c1f2a09e120af9, 0x585c2f36d28864e6, 0xf5e7d4d2cc98fa19
        .quad   0xb6373e05447314da, 0x8b4efe3bbf173a27, 0x26f8e9422b8f3617
        .quad   0x7bcf66734ff67e60, 0x436a7a1d03c1d8f7, 0xc75d23cadd7efacd
        .quad   0x1e635d16afb57f38, 0xe39d8b496fd884fd, 0x1b517b72c17ef09d
        .quad   0x3e6af17f74dc6813, 0x690ccd170e822bad, 0x34d90aa48e3b3c41
        .quad   0x544511a1365e12ae, 0x2c35a982f6f10bd8, 0xe0570f94a0e769a6
        .quad   0xb9727ad5a35aa59b, 0x78eb3b406d376d65, 0x2abf4665ae37c3ed
        .quad   0x2a7ac4e7b5d29d14, 0x1d24085a09856c93, 0x9ccabf1f1827f87a
        .quad   0x70661865eb7af076, 0xe341ed561ca84139, 0x658862c7b27cb1bc
        .quad   0x3c73e69a61bfc110, 0xad00fe7caf2a42b8, 0x294349cd1bafa61d
        .quad   0x1887f133ecea6ed5, 0x3ed055758496740b, 0x0bea68efd5f169ec
        .quad   0x24a6d2d5f9767784, 0xc92577cb789a2ffc, 0x50e6eacd66481fcf
        .quad   0x70d3d0a53eacf67d, 0x8e3f3dc5a2ec376e, 0xd71350a9ea67653b
        .quad   0xcdebe31752f202ec, 0xf568dc10bed09e5b, 0xba32536805650ffe
        .quad   0xd6be6057ac5e5f91, 0x8cb9e01233aceefd, 0xf0cc50f8202d00aa
        .quad   0x0cae1a9e698f24ce, 0x360b602885c0227c, 0x879b965a33a19752
        .quad   0xe5f5c2fa968b7f83, 0xc0c65f165bcb3b22, 0x80386037154d2115
        .quad   0x665939ef8fba305a, 0x17c1f3087b328bbe, 0xf27f284f5d0ae4f6
        .quad   0xda3e323b1697ccfe, 0x15977aeeaca5a6ee, 0xb8295eacf532142e
        .quad   0x8d4a121f3eeb1fe5, 0x8e7c68f39a784d28, 0x231fa983fb7b05eb
        .quad   0x31585ee817c116ab, 0x25b4959693c32db6, 0x80d01b1746611132
        .quad   0x5c29a3305a943749, 0xe16c0285288c8762, 0x8ad9eecf7b696543
        .quad   0xc469b16de2ff4bca, 0x96c60d520c40a2ad, 0x0bda93e33e2c066e
        .quad   0x3129ca423f5228cb, 0x3ee8e31f6c8411a0, 0x059a6d539be30f6a
        .quad   0x37256ac89747bd77, 0xf47f51de37930a7a, 0x0292bea95a999538
        .quad   0xe4cf470c1176b17e, 0x3441fa7e85b864d1, 0x49839410ce0d9e48
        .quad   0xb2cd1945f478cf3d, 0x9037e30ba77500d8, 0xb38c3ef148ab1b74
        .quad   0xe71e366afc361c5b, 0xc619348fb653a069, 0xa83e3dbc75f67422
        .quad   0xa5d4f94c8535e3eb, 0x77462e61c3ba2cb8, 0xda5235a77499eba9
        .quad   0x686d1622d679524f, 0xedc20a1a5ec19a90, 0x734b988fc0395bf1
        .quad   0x80889a26d1df3174, 0xabe97c93471b7a05, 0xaa8691da01d5b155
        .quad   0xbf5e4b8b48a34179, 0xab13ea1660c912ea, 0x37d757d78b534bd2
        .quad   0xb5e2ee3e2f90b74e, 0xfec1f4c6332030a7, 0x757d1e2e48a1a9a8
        .quad   0x4b6d32aedc90f789, 0xc9497ab3b384746b, 0xd13a2e97bf6a9a32
        .quad   0x5952020d7c458b92, 0xb63177e5d06861a2, 0xb7bf5210cc95fbd4
        .quad   0x86aacfbaed2141e8, 0x31743adf75913869, 0x373458f1a9ec7ef7
        .quad   0x0f0bebdeef814bd8, 0x8d30ed04c0078207, 0x79f7fb940a9834ae
        .quad   0x64cb67ad45fbeff5, 0x4a5de7d38b6b9f88, 0x1d48682a3c02643a
        .quad   0x8f085cc43b02f839, 0x133ec2348bf58b0e, 0x0e3f7ab836db77fd
        .quad   0x25a6a0f119cf1bd4, 0xe41716c576410969, 0xba0c6d1d0a428be1
        .quad   0x7ab62b3fc1fa63d3, 0xd3e5422fb9c1e78a, 0x51d9a2863891e459
        .quad   0x9220cd9b6c5cbde9, 0x73bea190f3a06bc4, 0x533d35b0dc1fbb5d
        .quad   0xddae154f391cb75d, 0xf637bbe5127ee93c, 0xf25dc9e05891497e
        .quad   0x64501c4e187d9fa4, 0x172da879787047f4, 0x51baa1797568f85b
        .quad   0xe0186473389248fd, 0xd27c6eb321adf463, 0xc4da8219fee0129b
        .quad   0xaa8d324399f1bb74, 0xb5411e7886c4b4e8, 0x1ef1935754de430f
        .quad   0x15b4339898b3d900, 0xf1e05d30937dcd9d, 0x516d817d241ae36e
        .quad   0xc980c811e2f74145, 0xdfa73095c659ab40, 0x197b8342e5365f7d
        .quad   0xeec9273ba2cf909b, 0x35a021db28725a25, 0x228565a8df80a113
        .quad   0x0e880e65e1504c9c, 0x63b2b5fa6e64cbb1, 0xcb6cb36b70e3bb8c
        .quad   0x47800861175f7aff, 0xcf4e0b136dde775d, 0xa3a7060b58ea6700
        .quad   0xbcb5112a34e97a0b, 0x8fdc6f3fbcc2415f, 0x02af79c6c375d6e0
        .quad   0x52b5454d69aca3d7, 0x6f2444342779c584, 0x9aa8d94ea3375f66
        .quad   0x20fd605fb5cb595a, 0x242dbc743fe7cc1b, 0x7d7077b86c2827f6
        .quad   0x7da46b8ba523577f, 0x57c48db9d3191471, 0x8b14fb64d7cf7aea
        .quad   0x5a6559fa9e7d64ee, 0x62f7b7a379f91252, 0x23a0ae45be79ed7b
        .quad   0x5416dedf571a7af4, 0x23e71ec4c88cff33, 0x8f27990631f4d497
        .quad   0x288a1b6b69ea5469, 0xd3eb010aa0af12ca, 0xf5bb0b190bdd37c3
        .quad   0x04fe9ef88fe1832e, 0x07bd5f01f255d0ed, 0x58fe0b5e90a54464
        .quad   0x3e1279941a6a35e2, 0x71abd5a00c640c51, 0x61e29f00cce3b5e9
        .quad   0x9cec935c8b60bd61, 0xeb4b7bb7eb2e5322, 0x9fee8021a82f4bc4
        .quad   0x94a201e70c35392f, 0x429d67b682120735, 0xa41e83f34332dfa8
        .quad   0x05a39480f4d143bd, 0x6b4be55a70e42df8, 0x375f710f067a1f1d
        .quad   0xe5ea35834b011e7c, 0xba4077f12d35f4cd, 0x196f325eeeb8b792
        .quad   0x1e5751de1d2f9bf5, 0xf3cc8160e11a878c, 0x1b074384effb4093
        .quad   0x3d811fef7c22a9ad, 0x09aaebc87df35ab0, 0x3fd2f9a30fcfb20e
        .quad   0x2281af5946c4ceb2, 0xa26ade32e172cb57, 0x66188cd3340b181c
        .quad   0x1d2706c6d88410e6, 0x3a98f98e69a1552d, 0x53257165e5d697b5
        .quad   0x8b51408f0aa1584a, 0x811ab515d7d3f788, 0x988537ecda8bfdd2
        .quad   0xb32057cd832bd06e, 0x4529f2ef49558138, 0x39ebc8cc1a00de2c
        .quad   0x1c50d6c7eb97d9ac, 0xebdcabe16268c2c2, 0x48a837e1325fab21
        .quad   0x1790713329c449a0, 0x69b413cd986ebb58, 0x7cda8b9ee4d3eb70
        .quad   0x1da4c4af7f749c05, 0xcd1e4b298d9962cd, 0x154e13d79ccf1d81
        .quad   0x9c8197f082b5d723, 0x3ace7ed1d13e8384, 0x4fd64cef36b82d64
        .quad   0x11048a5a82e3f0ea, 0x9310a458c6004ac4, 0x617ef37dcd9673d1
        .quad   0xf8440c2e37866bb3, 0x3479904e1dd123dd, 0x63a98ab8f0daf245
        .quad   0x96a436eac27a9127, 0x67aa6dc38ef24cda, 0x5bdd631f81b23576
        .quad   0x332673378823dd22, 0xea4e25d5d00bee44, 0x7236f6b585369773
        .quad   0x96f0dcdec8e90a33, 0x87c207679fbe22ff, 0x6ab010fb5732062c
        .quad   0x4087df57105c5a84, 0x16808b331db2bf6c, 0x277b5593229eebb3
        .quad   0xdc79362a7876eecb, 0x182173fe2c835ced, 0xf97851625751acc2
        .quad   0xca3aa178357d249c, 0xa1639384b4426f2b, 0x55ba918a550de95c
        .quad   0x7242ff93d07a7d6f, 0x08ece59c1bb029f6, 0xdb49388979acb8fb
        .quad   0x4639fbb48ce5e3c8, 0xdf0f31b20b062926, 0x9786b637249a3a90
        .quad   0x9ec64bd7adb0760e, 0xc2ed4803c91d8e1f, 0x70cb10571204211d
        .quad   0x4e16188b1a41dbed, 0x6cc9aee31850bbe3, 0xeeaa4aae67c38a02
        .quad   0x0d36b2a8fcad1d7a, 0x6bf015e8d518ad42, 0x26bd594569e1ffbe
        .quad   0xf252c604f9a88949, 0xe2bf596d9af321f8, 0xd4cdcb64e17e9e00
        .quad   0xc661f09c385c7f2c, 0x2ed4ec22a7f6d9e2, 0xcf5ba2feb18142f9
        .quad   0xa1bda2aeb883cfea, 0x6479868ff9d48147, 0x53816a17fdf697e9
        .quad   0x155a4293bbb04e32, 0x37625522d1584910, 0x0b80d1e66ff81bc0
        .quad   0xac133621044188f6, 0xccd6c862e71617af, 0x273992af8936670e
        .quad   0x3184711b95ff86eb, 0x34099e07cee4d05d, 0x75abae674b03262d
        .quad   0xb454161442907ae3, 0x562afcbf3fe71969, 0xfb9cd87466d5c870
        .quad   0xf3c39d52da2f4cee, 0x08edd8a1cb8ce18b, 0x117e109a19c8c0eb
        .quad   0x7370d81375e59f2c, 0x51daff5c63d2e183, 0x0f14b6a51b956b42
        .quad   0x1fb0320692ebb966, 0xb6aaba79138ae97e, 0x89ef12915c9cc684
        .quad   0x2d89fb6e92ad155b, 0x90f214b146d3f50a, 0xd20c1b737f1458ae
        .quad   0x93d951a57d117a20, 0x25ef564e1b65d4f9, 0xaf1ad0993fffe75b
        .quad   0xc9ed7aeb737346ad, 0xa0717c9c4b8971c0, 0xbdd49a96877e582f
        .quad   0x7a781a06aa2a0b33, 0x5ed4ffb327610ed9, 0x1ae29c4d0566dcd0
        .quad   0x45fb80b0027e1384, 0x0b7d66bc0ee4f721, 0xc230ab60e91a5112
        .quad   0x95561f28498398da, 0xf11e2dd585e7b43d, 0xf8021109199d564a
        .quad   0xf109abca9e9843de, 0xb2fbd516543cb85f, 0x5df85c08083480a2
        .quad   0xeabc3291881e709a, 0xb56edf13cc298444, 0xe9259aaa3079f340
        .quad   0xdc81908931d5b01c, 0x2d3b37dafc056466, 0x1ca263a80a2a9548
        .quad   0x7ce1b0b855e5cfac, 0xa3a0b5e1e8b485ea, 0xce737a41fd2dfa93
        .quad   0x4ea4b5e2ffb069b8, 0x04874d4fb28ae6a2, 0xc66988351b17db01
        .quad   0xc8dd74771cc86929, 0xfb86c79e4a49523e, 0x89044b700d5ab1b2
        .quad   0x75a5eb4492cdba3e, 0xb84213f04d7820a3, 0x9e30a2df48d6d51c
        .quad   0xd81d31206fc96638, 0xd0e83442e5780f33, 0xa255b62aed529757
        .quad   0xc3288f92864b7cb5, 0x78e30642408fc59a, 0x0f6ae8f782329117
        .quad   0x1388f479c1f42293, 0x554c7e42dcdd225c, 0x3c0e5c6003504df1
        .quad   0x16280b9834a993fb, 0x82abb9fd0f4b84cf, 0x504e5d505e7aeab6
        .quad   0x228dafe842871ccf, 0x0a6e280efcdf3249, 0xeafb2e62b3a6f013
        .quad   0xa31c2db971e8bba7, 0x553c9ba3cd69535d, 0x9ec9b869db652f36
        .quad   0x34aefde302edb187, 0xe5a0e7fbdaa145e5, 0x5b188087dc0a4313
        .quad   0xa0425109bf3b6e95, 0xbde0f70253319a44, 0xefd96fb6dac690f6
        .quad   0xd1f39c50f8764ad0, 0x7ce3de7ce530e9c8, 0x7e2f173a0366a350
        .quad   0x6cd1f1e21384541b, 0x4df27f60929c4126, 0xc794573d0ccda8e8
        .quad   0x9ec2bc0cbf9dd5fd, 0xd1c570a3d0ee8e66, 0xe0940130d13e2cb1
        .quad   0xfa9ff5eed1ee635d, 0xddca4453b361886e, 0x8b93b4b0f266d051
        .quad   0x3cf7f7e2052a7f34, 0x2631327f45cd9e16, 0xb885aed9fca0fc35
        .quad   0x5ff703308601d112, 0x8d1e242ef74fdaf3, 0x0e5674beb107fcbd
        .quad   0x6380aeda36831901, 0x8c2e7428d10733e9, 0x937d371a6e91a021
        .quad   0x57367f4bf6c415d1, 0x9d6a1fb8b84ccf85, 0x1b0659b9a05302b9
        .quad   0x45d4721ff3db814e, 0x3c29f71cb5f2f33f, 0x850d34ec12c4a311
        .quad   0x211284b27bdb7f86, 0xb8791d543d50556f, 0x1890f1f8c1ddab04
        .quad   0xec855d52ee464c58, 0x23cf2f515002a445, 0x44336a3a2bf60732
        .quad   0x068de2fc5bd5314a, 0x2bebb3837eb3e174, 0x4c00ed73c8b6770b
        .quad   0xa4f9689963bfa48e, 0xec530b8d7adc0080, 0xad0aeaf8637aca28
        .quad   0xae2a840b239649b7, 0xa962e7c5dd3cc0d9, 0xe99441e9726e6542
        .quad   0x62d741cbd43502b3, 0xcde95db6c911dc09, 0xb45dbc54497b3e2a
        .quad   0x32e9c4414967f659, 0x3dace95db82a7f01, 0x7db55b53413e61ea
        .quad   0x8d663120b9b8ef61, 0x29212cdc52d387c6, 0x945ae1691afde0ed
        .quad   0x5afb516a39b4321b, 0xd6e53578b1f94305, 0x16002bc478f05bbd
        .quad   0x38a8779c91f16eff, 0x164a5d3bb4ca7187, 0x29217da2df8615ee
        .quad   0xe2468f19e4016e2f, 0xe6af38e65b4af19a, 0xdf532390502fe366
        .quad   0x36a4b03d25a8c322, 0x9ef293fa14ddd38a, 0x8d262af804cc6754
        .quad   0x4e76fdef4f40aa92, 0xa9fe623cb463946f, 0x75216a65771773eb
        .quad   0x5210c0410384315e, 0xb53b007d94f551aa, 0xea5a83f99e6a6cda
        .quad   0xd626faf1341ef274, 0x582e6f08aeda5672, 0xa70f626ce87fb669
        .quad   0xe630d981c01b820f, 0x9a8dac3f603669b0, 0x500b951bb1b750a3
        .quad   0x55f6938e475d9710, 0xa152fab7e586cb3d, 0x067dde2d5375ae35
        .quad   0xb02ae4abd123b574, 0x4decf93779877474, 0xa99a579417c2f4ff
        .quad   0x3ed894a3228a1b3b, 0xfedb538af2769314, 0x57f9e418e1698834
        .quad   0x4bd429a9f976f9c8, 0xaf5d27cc8ba8e9c0, 0x6c7c1e71668227e2
        .quad   0x5963ae7d97d3565e, 0xf75dc72a9d787859, 0x209c2e14fa484fc5
        .quad   0x06c230112103c9de, 0xe82c179047737421, 0xeb5dfc13f87fe49a
        .quad   0x5de9b5e65c9df1c6, 0x30910e00663eeb37, 0x51f1b064b885a16b
        .quad   0x0cddc93ca27037a8, 0x1086a4341e56d232, 0x58e345730ccc1071
        .quad   0xf89b08c3d2d806be, 0x8908475d4de14bdd, 0x868afe02ff17e9e5
        .quad   0xa6c01eb9d80acb3d, 0xc54e9aa30a30bcf5, 0x6d3981e20955b40f
        .quad   0x01f4f47da408cb6b, 0xe094125597807d7d, 0x6d7867646d510c04
        .quad   0x12531c733ae07bf6, 0xaec3e03bef7f58fd, 0x6987c84df0197ad4
        .quad   0x4dfda1a256750ede, 0x5b8e4c9d8172eca0, 0xc0f88ca29042975f
        .quad   0x7cb0d25066c6c59a, 0x4ec3a6305a83ffd6, 0xa11d5f8f160adbaa
        .quad   0x928472e3865713df, 0x24f256e79354e6d3, 0x2a69961ae3ca8717
        .quad   0xd3805cbd3890c143, 0x36a58f70ed81efb3, 0xb7957df68c863b15
        .quad   0x1557490f0c4d034d, 0x8205d7fb1ec5d99b, 0x2f040b1b0e99319d
        .quad   0xde54a5c4b17e739c, 0x166a3f9e777150f1, 0xa285770b2a37adc9
        .quad   0x2da03f59cdf73099, 0x7a383559c38f4ffa, 0x7f82eebf61056f38
        .quad   0xbbb88627993c50ea, 0x526955a7186db970, 0x290e18e14d1b8b0f
        .quad   0xc957007b333f7864, 0xa7d1157f61e49d02, 0x9e6f5b959186be78
        .quad   0x6f27c58146fb175f, 0x3cf3364c57b0e3af, 0x49f432427d81331e
        .quad   0xc9ed3a74593b4504, 0xec02ea976445f90d, 0x9f44f0d8cf515dc8
        .quad   0xb9611eb560831211, 0xfbf48fa64f703765, 0xecadd8a4518c4650
        .quad   0xa752cd9208a4df67, 0xad309cf1f7b56fdc, 0x28d7141e04ec11b1
        .quad   0xa6bfbd672976c91d, 0x4b10211323e81d51, 0x940ed755134d74ea
        .quad   0xb7f9b94c6ca6bad5, 0x7c873324d05f1d3a, 0xba116499df466569
        .quad   0x4f19e721b33c18d8, 0x1fe4fc27a79460ad, 0x16fb5b1d08419bc4
        .quad   0x5146b22cf9d70760, 0x557412da63f26352, 0xa5effc4514cb920d
        .quad   0xdc52a2b5e0c7cbd9, 0x04c72f7392916622, 0x81a0b14a206f2e20
        .quad   0x92bf0795bd1df6a6, 0xae71392cb4457de4, 0xb7a88e6ca9a3c8f8
        .quad   0xbb11371fc0cafa82, 0x31e21c8ece0b1b0b, 0xdd6cc78e0d9a5184
        .quad   0xcee2807b5ef068f2, 0x1d2c6588ac554b44, 0x921d3bdb504e8e32
        .quad   0xa67e61ac0a67243f, 0x3eaadba6c2b64945, 0x80696e3bc6154ba6
        .quad   0x1008f3216ebe4473, 0x13251e224614324a, 0xcf69621ff0a62ca3
        .quad   0x9f32620e982f044a, 0x6d967e7a30ec5916, 0x03c680de7f430394
        .quad   0x466de05fb0c87b11, 0xe8a4312eb718c498, 0x814fce121bfc9d25
        .quad   0xfaa1234d6be8c2f0, 0x3af53644e4e2d288, 0x24d20b4bb6f98b66
        .quad   0xeac98a718bc3b4ab, 0xa0b64f387568f272, 0x33cf321e5e36074b
        .quad   0xed747e48679b9669, 0x0b5f9578552f2694, 0x84d42453293c6990
        .quad   0x187684208f701cac, 0xf30f9b581ef424ca, 0x1d77e3f80a90f82f
        .quad   0xfb64dc54e798bc9a, 0xec724bc3efb3e4bd, 0xc7dde1915a3be306
        .quad   0x6e9be3018ec5de2e, 0xe29ee9dedf227eec, 0x4fee91bc90ea0b24
        .quad   0xda2c078b56698b07, 0xa3a59d8f71111b52, 0x9f1fad34b50b77f4
        .quad   0x7163f771cd845992, 0x04e1797277a5ccd7, 0x48bfca4dbc34f037
        .quad   0xf5d48eca32f60ccf, 0xddd5ad110af5947f, 0xb497861c5d5444c5
        .quad   0xd02eaba8b73c7d93, 0xe0d8648e9a1bd3c9, 0xfe77ad699008fd1e
        .quad   0xce0c1e5f32a39e4e, 0xe6e8a9f641c9d833, 0xc014ec969356c6e1
        .quad   0x775c916fc7adcb55, 0xa70869c4ed959e1c, 0xf7ee53fccbe8e9a8
        .quad   0x7cc3b160bfccf380, 0x4591de53003af810, 0x6af950296d7413f3
        .quad   0x52fe5084980ca7a7, 0xa95dd3a90e0dc265, 0x1586aefdc4bfdaac
        .quad   0x6956a82c9abe89a7, 0x5eae328f94904f82, 0x58b857f145162d0e
        .quad   0x1dabb087fad34dbf, 0x70f258696bb10c9a, 0xc7e36d912da991d3
        .quad   0x9ef7ef4e2f192acb, 0x9934ce8ffb31226a, 0xbd4100bbc8ef7f00
        .quad   0x9c08a96c8e8a2cd8, 0x493bd1c747acb986, 0x7f312c6d4caad988
        .quad   0x73062f8a4f39f931, 0xa2098e90b441f78d, 0xd5981ba6563de357
        .quad   0xda1fad3c6807ba84, 0x0605d09f4b41f268, 0x35aa386dff99e92d
        .quad   0x0507a1fba940d234, 0x806da062ba1c6b68, 0xb5b0fb2fe79c159c
        .quad   0xc09a297b007a8cb1, 0x051ef80928b38964, 0xaa61c6e4fd5a7eea
        .quad   0x727faeb9ca1c598e, 0x6c5bbc44ecc1033b, 0xc3a4944877f4b7a6
        .quad   0x8847d5e4a4241bd0, 0x006b7ca9a37a655b, 0xb69ff70f3e4d258c
        .quad   0xed31d34ca96b1b2e, 0xc3850a05ebf620c6, 0xe9cdad2746ad7dce
        .quad   0xbca03ea44c18d580, 0x6a5fd8dc82d724cc, 0xba04a75b64138afa
        .quad   0xa01ae8ed00c919de, 0xec2954746bf72bc7, 0x6a9e09d2366c7d22
        .quad   0xb445afa1c9a52f1d, 0x1da1c84da4f20195, 0xdbee67522b496980
        .quad   0x6ae9f5c3529458f5, 0x34bea5e7c454fe20, 0x7ffe9cd2562cb82f
        .quad   0x6104bea82e8401b3, 0x1f7b734af5b68a67, 0x329795269826dd49
        .quad   0xb1c15eb9d3fceba6, 0xdc32b5d15937d214, 0xe5f30f5e40027750
        .quad   0x57b0793fd34726c5, 0x6b1e013c7a765ebb, 0xde0f0aeb6b2572c6
        .quad   0x1b64daab290f7565, 0x613328769a00be86, 0x679afc74a98aed4f
        .quad   0xc7a22864ed8169e5, 0x623583510cddbe20, 0x1f15c5f9607c6bd1
        .quad   0xee7ca4bf23893d37, 0x1f796efa9c456868, 0x36043c007a263bd6
        .quad   0xb572973e73f1938a, 0xf5625b922d44d132, 0x1b2ca99213cbcd56
        .quad   0xd15077919d87261d, 0x12abca2a5fca04ad, 0x766148e701e72ea5
        .quad   0x6a164335ac86bb06, 0x6ca42fe3e989addc, 0x7214a004ce63e4c6
        .quad   0x864b11bcf771477e, 0x016d10978ef9cec4, 0x984f7a07ab4df7c8
        .quad   0xe34a2911cbd71ac9, 0xfbf5d56171ec6e9e, 0x521c17b2208129e8
        .quad   0x3a3215c1363696ce, 0x37bd57bfade423bd, 0x6e29fcf1c36db5cf
        .quad   0x667c93b6b49413f8, 0x95c43c771ddd6827, 0x8a71088095128b94
        .quad   0x2ad10068935c7d54, 0x256e19a20440287c, 0xa667622c542c1213
        .quad   0xc89e10aa23ed2294, 0xcbeb7755a7fcfa8b, 0xf31306d2c564f1ca
        .quad   0x3a7c1e3b9a93ddd6, 0x82c6f5bb31347a74, 0x60eb19f5ad924a1d
        .quad   0x4112fdeeb8b8377b, 0x9a83df8d724c087f, 0xaf571e804153a778
        .quad   0xf716fafa1b917891, 0xa173821a4c9a322f, 0x64cfac2df5ba63cd
        .quad   0x449d8a34ce961ee9, 0xc268820d76ea15b2, 0xa32349f7a1a60b6e
        .quad   0x72af6e5ca3d96ab5, 0x5a247b37c39cda73, 0x4a9d9a458ad5019f
        .quad   0xe7f3cb1e115517bd, 0x8c45b93af2ba1abd, 0x138519baf1c7b8a5
        .quad   0x50d7c013458357ca, 0x8653c7c26942529a, 0xeb373a058e403b30
        .quad   0xe1168636e6c1dc0e, 0x240eb1ba292a7cf0, 0xd9519113b4c169fd
        .quad   0x2c6ac7dcbc98b500, 0xd1a7c6777291add0, 0x3b3df3e4ee8b5f90
        .quad   0x7530a17388bf80d0, 0x020251b6896e23e3, 0x754106f0198c8ef1
        .quad   0x035e7f32f4006735, 0xffb87be7d7c2c97f, 0x85d75491c09450bf
        .quad   0x5f19ac9422d2b199, 0x84f37ffd5830d621, 0x1ca9f9a763aa9e8e
        .quad   0x3e9534d5f5f4af34, 0xf8b4b5430732829f, 0x6fe876dbc649b4c7
        .quad   0x90543cf874fcc83d, 0x75f13e43c58811d0, 0x935871decd1f0df6
        .quad   0x3bbcbbaf022cf964, 0x0f7bf8c0f293a456, 0xd23ca0cff6ebe471
        .quad   0x57e271231b2e43ad, 0xc29e53a7ea939341, 0x0001000101010100
        .quad   0x0000000000000001, 0x0001010100000100, 0x0000000001010000
        .quad   0x0000010001010101, 0x0001000001010100, 0x0000010100000001
        .quad   0x0000010001010001, 0x0000000100010000, 0x0101000000000100
        .quad   0x0000000001010100, 0x0001010101010101, 0x0000010000010101
        .quad   0x0100010001000100, 0x0100010100010101, 0x0000010001010000
        .quad   0x0001010001010100, 0x0101000000000101, 0x0000000001010000
        .quad   0x0101000000010101, 0x0101010001000000, 0x0000010000010001
        .quad   0x0001000001010001, 0x0000010100010001, 0x0001000101010000
        .quad   0x0000000000010000, 0x0100010001000001, 0x0001000001010100
        .quad   0x0101010101010100, 0x0100010100000101, 0x0101010000000001
        .quad   0x0101000000010001, 0x6aefffe1d1cf5ab1, 0x6541f28aff24bf7a
        .quad   0xcc64156f728b9854, 0x087d8a97ccbcbfaa, 0xdffb9d250d3f91ec
        .quad   0x2c600ede2355b927, 0x5309dc865d7680b4, 0xed2377b46f5c45b5
        .quad   0x6da5d8e39df5398e, 0xc2ec4f2e6f7bede7, 0xccfc24c5a4f6530f
        .quad   0x20b8e1e8dd6559ef, 0xc57369cc5aad18cf, 0x0d25503f38268280
        .quad   0x8d1224fc1e33c756, 0xbba839da7727fd1b, 0x0497543a05a40e47
        .quad   0x0835ad694cce5887, 0x753fbba667429608, 0xaff9abdaf0acecc8
        .quad   0xa4c3e22119bf4396, 0x9a2ff60bf943617d, 0x32e784c2ec366e49
        .quad   0xa28794bb601628d7, 0xa4381c1588a0df4d, 0x84ffe8343fe4c1de
        .quad   0xf9ee82b45752850f, 0x930a35bf4f67697c, 0xf495883f3fe2a47f
        .quad   0x40e2868d0662267a, 0x285d6506033e570e, 0xf847c847f438a422
        .quad   0x0101000101010101, 0x0001010101000101, 0x0100000100000000
        .quad   0x0000010101000001, 0x0100010001000001, 0x0100000101000000
        .quad   0x0101010001010101, 0x0100010000010101, 0x0001010001000000
        .quad   0x0101010100000100, 0x0100010001000000, 0x0000000100000101
        .quad   0x0001000000010100, 0x0000000101000001, 0x0100010101000001
        .quad   0x0000010100000100, 0x0100010100010000, 0x0001010100000000
        .quad   0x0100010100010001, 0x0101000001000000, 0x0000000101010100
        .quad   0x0000000100000101, 0x0000000001010100, 0x0101010101010001
        .quad   0x0100010100010100, 0x0001000100000100, 0x0001000000000000
        .quad   0x0001010000000000, 0x0100000000000001, 0x0001010001010001
        .quad   0x0101000001000100, 0x0101000001010101, 0x3330445a1eb0200c
        .quad   0xf96ca7b4c6367d7a, 0x258be1111a20baec, 0x8929aa5378a61876
        .quad   0xa95ec1d2d9c6048d, 0x71482c22934ed8e6, 0x0d33b49e6a92447c
        .quad   0x2174e3de059a07b4, 0xc6318c545ae3524d, 0x33a4727b6a499717
        .quad   0x415c2a04231eed87, 0x9069930d030146e1, 0xc23d2f4c149079ef
        .quad   0x7ea15a9efe6c63f3, 0x2d3167b6a125a525, 0xbdf434321596cb9c
        .quad   0x86cde10ebc852e4a, 0x6c571839f86dc944, 0xac93449599e906bb
        .quad   0xe40607e68b929092, 0x498fb38da0148d00, 0x8f87490faed9a8d9
        .quad   0x3f650f9baec7e5a0, 0x2df7541900d003e1, 0x1a52d21dcb9fbd1c
        .quad   0xe54afa712f364292, 0xdc59898a8f7dfb02, 0x20e500b4079d3ac5
        .quad   0x0adbea748e4da0c3, 0xe19952bdbfe3a922, 0xb8eb0e98330e0bd3
        .quad   0xd324e3820f859b6e, 0x41e86e5f3f2abecf, 0x9b45ed537178e77e
        .quad   0xdba32f34ac7a51c6, 0x3f195a14c603293b, 0xc361d5431a68be5b
        .quad   0xc8d418a447eed041, 0xe5bfe4fea374943a, 0x01d3c16eb5f15d2a
        .quad   0x5cf2d7b09d29a667, 0xd924558351de0dad, 0x304bee09222b0feb
        .quad   0x889e9951d28a7c69, 0x25c4f7b7e8ac2495, 0x7dea02c2b978868e
        .quad   0x57599ee522c78120, 0xc514dcdf64e736d0, 0x67e02c5c9870f76e
        .quad   0x9efef83a0f9f35fa, 0xe659ecd43e666e20, 0x06597b2c87ec2d4c
        .quad   0x4e75760276598c22, 0x4e100ea4ed74228a, 0x4d808a4c0053aa7d
        .quad   0xd18bd12c78baa41d, 0xbbe5ef9a671beafe, 0xe05378b60fc70bf4
        .quad   0x10c78581ab23c08d, 0xa89ded778202c11e, 0xac4fbee016f399cd
        .quad   0xf94592fe33327fd6, 0x78dffec8b661aaf4, 0x5427727c580a3e46
        .quad   0x460c7c1932436527, 0x28eaff3296e02053, 0x26a9dfb0fee1d4fc
        .quad   0x4f6b363e560c6d34, 0xcb9f98c4e96e3ee1, 0x7980bef3e7101ba0
        .quad   0x3da9f40c2c38c798, 0x5c6f99c3b757fc6b, 0xe24f876b468e0e04
        .quad   0xd777915a1b6c163c, 0xe8dfab9a644b375d, 0xfd7f39db96d73fe4
        .quad   0xcf35625bc65c2b96, 0xdf22aaa26d3ba8b9, 0xa73387e6b215f57c
        .quad   0xde7331d4b0d146c1, 0x828b2ffa178e8dea, 0xd98d58ebe5c1f193
        .quad   0xfe0a2b4dcb2a1d99, 0xeabf8b74da9a8e02, 0x7acec991c2d29cc8
        .quad   0xbf653c725b5e09e8, 0x270a4ad1233edd85, 0xc0e8aa09ec28968a
        .quad   0xdecbda9823aee7a9, 0xa072a40c3a26894f, 0x88f0b3e65da73bc7
        .quad   0x7bc55949a3eba61b, 0x18e0fd83d38695e0, 0x603b912799fc7599
        .quad   0x11195872a4a7a1d4, 0x1d268fb8674dbca3, 0x1aef7444e42c9327
        .quad   0xcf73c6bd56a04d21, 0x355f924cb671a7ca, 0xbd29733053c20874
        .quad   0x6bf107b8f9bddfb8, 0x9850a8f20ede45bc, 0xb1c3cbaf0fd2e30f
        .quad   0x1b490f13f1ec425e, 0x00157702b8a9ec94, 0xd314e2062eed7a93
        .quad   0x3a5d280360d1348c, 0x7ee6c9049f23ddc1, 0xb3931f98a11a180f
        .quad   0xd8a2aebcabe6ef06, 0x64fc6ca69ef95e5c, 0xe582f76639e0d7c8
        .quad   0x951fbb6f94917553, 0x149343d404578864, 0xc8d4463d6e0a325a
        .quad   0x4e812bd82f6e485f, 0x0683b374aac5a2c0, 0xec15e025069da3c4
        .quad   0x0ca288c22e5348c5, 0x23124b0d35beddb3, 0x65d9aea6eed22c15
        .quad   0xac067dc24c3ad7af, 0x0953109ba391b2f3, 0x21263e9c015274c3
        .quad   0x214d964093adc20f, 0x147fd53f8273d2f5, 0x74612626a3d5b7e1
        .quad   0xed4f4321a9258b4a, 0x73200fea260f3e86, 0x7d608fb39f3fdaba
        .quad   0xea513967454a126f, 0x4fc67ad015e54c15, 0xa732a0b63e5187bd
        .quad   0x36518446c7fb51a0, 0x2c49ce90e0558fb5, 0x983b3014db249e32
        .quad   0xa4c513bf37ddf474, 0x1e8bc9fb117b90f6, 0x5c7ed24ba7a81aef
        .quad   0xb39ed8b47402bc41, 0xa3db83456074542f, 0xfe5b5b84d6a30ad0
        .quad   0x0244902eb8ffd83a, 0xef87173694d162c7, 0x523f525de269f836
        .quad   0xa044f8534f8f24ad, 0x8125dbfdc33884bb, 0x319e61bb2de5f809
        .quad   0x4578858d839e6133, 0x85410acbbcb113d1, 0xbbbe81149dcc4dc3
        .quad   0x96e3b6c2ee0e4163, 0x2c0753263bdb2e78, 0x17f2ee9b00c766c6
        .quad   0x86378cebce680116, 0x29230ddade3ec2e0, 0x2d956a22ac0118b4
        .quad   0x8e41191f8c9e0f0a, 0xd1f3b92617d3f346, 0x456fe52285c44eca
        .quad   0xf6650baca855a51e, 0xbe192b3a69f2544f, 0xb40207deb4b4fa04
        .quad   0xf808ac74cccf5f83, 0xd521d01c2e33ad7c, 0xe6d624f3e4654d81
        .quad   0xe580f374f774145d, 0x5f2c9b684cbb91cd, 0x3da42701cc6b6199
        .quad   0x5907939b1613ab9c, 0xef013208a7c5f70b, 0x6c5b0cd21a074a54
        .quad   0x7a99b7cbf9af55de, 0x156325cd1ea5c098, 0x20c55967f8815516
        .quad   0xd066d67e08bc81a8, 0xc094f9e7cb736fa8, 0x63be314709fd589a
        .quad   0xc28bce1583d9b138, 0x508454133c04381c, 0x28fd3f42f5df6715
        .quad   0xed5d6f91f20a6c1e, 0x65bf93415f977424, 0x74df43372bb35dd8
        .quad   0x6b42acff1aa93192, 0xc2fa6cc0e5c7d506, 0xe791b2219317a3b3
        .quad   0x69785890ce35160b, 0x6237e628cbcacf15, 0x3d52503d8a728c38
        .quad   0x1ee14c4703e4f4a4, 0x99a691a4eacaa451, 0xc437fd8a85d6f6b4
        .quad   0xba41bb6ce473d45b, 0x332d5d390567bcb6, 0x579226bf74b4d592
        .quad   0xa044a3c2c9881bef, 0x3bf2d2ecebb84d76, 0xc48a72a7717e373f
        .quad   0xf49588d578b20067, 0xbefbc589bb50018d, 0x156d2dd1d8eb5648
        .quad   0x7c73c2043a6aa658, 0xd9b14da9aa6544eb, 0x27f448c15f9c12c3
        .quad   0x28b60e2371d32558, 0xa3f985114c3d3c82, 0xf88c482976ed0d55
        .quad   0xd6978faa8f72f372, 0x4226b85faa7fba46, 0xfe0eda9497f03ce4
        .quad   0x5ba166763f490bdf, 0x135fc7bc7ee4bb43, 0xa2196a5e5d14098f
        .quad   0x31cc4d49b3775b19, 0x899a9db7ac4da8ef, 0x0de5edbdf16ea161
        .quad   0x82f1ddae7b23efe8, 0x43e811ccf15665fe, 0xfaabcbec1ce52284
        .quad   0x306734eed2a9a328, 0x395cfd587aa03b9d, 0x6372502948d36d86
        .quad   0x93d8783e91e8602c, 0x0041a155d40312ea, 0x71160d9f04592b4d
        .quad   0x2ed3fcec5813ee19, 0x8087b3de50aeaca5, 0x97c97c155ddfb3b7
        .quad   0x8f37240de7dbb05b, 0x2d7425d88e8021c5, 0x73cae32b8ff253e3
        .quad   0x1259892755743ee4, 0xb64178393a62c874, 0xbd72852549f3f6cf
        .quad   0x076d2510ff34108c, 0x9cd49bf6ac1dbb48, 0x9b11dfe3fbc34fc9
        .quad   0x49b08dd6414d9282, 0x881665b2aaca8259, 0x5acadb7d5acf6877
        .quad   0x2adae516e00471c4, 0x1e40cefe000b9ab2, 0x95c2cb475bbc4009
        .quad   0x61689371bc0215c8, 0x271981501c8df542, 0xdf2703417ccaa45c
        .quad   0x43f3e7a1cd657b23, 0x0c98f58bab7ec1d4, 0x27ca520874dcd952
        .quad   0xbe51cc66ff570e7a, 0x93f88a66b1a16b90, 0x5ce890a099370fea
        .quad   0x1825d0893615f34c, 0xe1379c49d8a7c695, 0x9418a057b4860967
        .quad   0x8a3fc2131ef52b1b, 0x3f5f9e7a44a97356, 0x724429ad0971eb61
        .quad   0x6b6dab8f711da4c0, 0xbef348be799f8bf9, 0xe28527819188d536
        .quad   0xaf42f65551e0686d, 0xb3e790b1f947160b, 0x2e0ef2962f5d0fc7
        .quad   0x67090603e5915c44, 0x1e68badbb24b3c72, 0x5b308140572e1196
        .quad   0xd055461bc9911ef0, 0xd4480721b3b2e5de, 0xf0e63079ea0122bc
        .quad   0x00b7e76979c1c812, 0x6fb805ceac192afa, 0xa468f954e0e704c8
        .quad   0x13a61e9a9f770f61, 0xf072847eb1ecde88, 0x4772fc67358d705f
        .quad   0x8d1192ac2b2f4185, 0xfa71ac98f5797112, 0xc2108241f40ce446
        .quad   0xb92afefe5ff4f00d, 0xe1bb48ab8a0d8571, 0x39a7dec6750f63a5
        .quad   0x8dc7b77d5dbfebf6, 0xcfa176c23570a41d, 0xd1c802d5ef9e4815
        .quad   0x4c6be09a02be7fb9, 0xbfee95fe09a75590, 0x76fb07181fa28db7
        .quad   0xcca290d1cd2445c9, 0x6a6c12d03ba8b811, 0xcd296bddd06de9f7
        .quad   0x9c73a7b1f9e7bb67, 0x1cd2d7eb036717de, 0x5e60dce57574db9b
        .quad   0x27523e35fefb4006, 0x0feac64765dedb22, 0xf4e44fedc5c87b99
        .quad   0x8e2b0f0533705972, 0x775de5498fe8d6a9, 0x5088298777eae02a
        .quad   0x357921cdbde963f9, 0xdba8a82f11f75ac5, 0x2b25073a44edf30c
        .quad   0xe73f33456f7ac682, 0x08ef7c5859a909e2, 0xf7d15252e0e05802
        .quad   0x956e669085ed8073, 0x8ab613d61531a521, 0x620390f88fc9f825
        .quad   0x4d1d78a848ffb64b, 0x47440eef88eea885, 0x6d0eaa33acc3a66b
        .quad   0x7407c604200b5760, 0xa3ce04a3725a7775, 0x27ffc4bd04839458
        .quad   0xc70bd270ca92a603, 0x1aaf76e2ee2a2309, 0x582c8cb892deef40
        .quad   0x112485e3746655aa, 0xdf643bd90b2a15cd, 0x429adfab9a08dd43
        .quad   0x5eb4e317ce505597, 0xcb4a1b7467a53c6e, 0xc4d8328066ce637b
        .quad   0x188b346a9286baf4, 0xa3096e6618ab2d60, 0xd2e8622b4b9363b0
        .quad   0xe8cd57eb3d5dee07, 0x7de252a32782ad52, 0x09c48f7123e90532
        .quad   0x34118063e099f76e, 0x8c7802b2aee2078d, 0x3153f05d59abddf8
        .quad   0xf30b03f9408c04d5, 0x6b3993cc9ce272b4, 0xcb228c88c6a8926a
        .quad   0x45aef82c8a671a67, 0xec09613d2e66ee6d, 0x730c28e1e1bbcdf7
        .quad   0xaa9332a463b05e63, 0x86b550a3fd58e117, 0x47e618650196581c
        .quad   0x8b4c6d66fdb89791, 0x85888da2dcfa4875, 0x3b3a4b7baa9b73f5
        .quad   0x3cdb358d7403019c, 0x18303228d815e285, 0x5529f49f93a7180e
        .quad   0x89c1abc1f5eb3b18, 0x56c919c638e8f84e, 0xd4436a0051ab1e0f
        .quad   0x6dc3bcc4ee1fddcc, 0x870910688d813630, 0xf776888cc209b369
        .quad   0xe54dfac0b828251d, 0xe839633bc036a17a, 0xca841890f302f750
        .quad   0x7e3f886f42b2efa0, 0xc6e670e402f0bcf2, 0x4f9e7a4b8cbcb2c2
        .quad   0xd1a90300c9da96ec, 0x4bc52ae7f120d8f9, 0xb9eb9ccb5362c621
        .quad   0xcedee8b981a7d760, 0xa10ac49fd80bbb48, 0x0c690158c4da7e80
        .quad   0xf76e29bacdca5b50, 0x9338f1843af1ebbb, 0x136425b12df38a8c
        .quad   0x6e0a2fd1f50c11ba, 0x3323067702af39ab, 0x34828acfe79723d6
        .quad   0x17713676a36939f7, 0x606f84c7c9b7f5b5, 0x13bfbdb13c19838e
        .quad   0x86b796cae65e12e8, 0x46267b5de1d428f8, 0x2389f7ec529f97cc
        .quad   0xafb5b423c1fc4fb9, 0x232481040d761edd, 0x5306da49eea014a9
        .quad   0x7b61b37a37ac8a0a, 0x80cdad43bd739d0f, 0xbbf031d09ac7a6e8
        .quad   0xa82dff943795e85d, 0x9d38a375251ddc9b, 0xdf10d6f45cd734be
        .quad   0xc2917c76d2a7e181, 0x09f0d434085a2939, 0x146dd39636630476
        .quad   0x4b1e11df5b6e7365, 0x015d51900709599b, 0x1efc3fc68e1fe26f
        .quad   0xb8d22287d8285b8f, 0x5cd87d804211f4ba, 0x5ef0d2dcd0c14396
        .quad   0x08f00c13ea835430, 0x2585f6b867c94377, 0x789dd5bf34dd66a6
        .quad   0x24528731460f342f, 0x27c2a366c4d69150, 0xc9958e5d9eb4a25c
        .quad   0x093a5e845a4084fd, 0xe76758f4990a400a, 0x62e5f2ea4b566e09
        .quad   0x9d3aecadec081158, 0x155724dd31d2ec4d, 0x22e111dae14bee34
        .quad   0x8c98af119e2cdd27, 0xf56a9a8e1c2cc543, 0x29fe14c856331817
        .quad   0x6c999c44a4c0dad8, 0x235f400d250ae4da, 0xa087edc26071a033
        .quad   0xb489439408d6fa76, 0x3b36a9b7cc939f89, 0x95247c398d534f3c
        .quad   0xf6ed4cd21f7db04d, 0xc136923fcc9a94c0, 0x7efaf3b64ba3b5c2
        .quad   0x4f7bb3f8eab26473, 0x85d71df9473d83aa, 0x6e60e21cc2a0891e
        .quad   0xfd73f54f8f4ddac3, 0x835a6d8b3aa9363b, 0x2ec77dd5768657e4
        .quad   0x9ffff8f7a4352c6e, 0x4bccb6ba9a11156e, 0xf8d98b6ac36c17ff
        .quad   0x17a0ff8f258c50a7, 0xd848b7619e546d58, 0x54739f64a6cb2ef9
        .quad   0x777540f7ec966bc2, 0xbc692eb975f7cfb6, 0x3215b1218468aca4
        .quad   0x8e4c369acb675932, 0xca39f72c99f43881, 0x5f89438b1dde275b
        .quad   0x2928c71614eff065, 0x882b34890d5df0b1, 0xf1c16af0fc2c8d4e
        .quad   0x051103c13d4ea03c, 0xb249544627ea4b12, 0xec16714d4ea79567
        .quad   0x58d12348e9392b5a, 0xc3d0727092de9bbb, 0xacb2202d78468b34
        .quad   0xa352464ea70377be, 0x845784e56cabbd18, 0xac272486f8f506f1
        .quad   0xa8fff71c27dd745e, 0x2fd846b5c39a7100, 0x68334dba5ce5089e
        .quad   0x0952da0487d88236, 0x9b68e4ac074b1ac0, 0x2233bf2ce12d89bf
        .quad   0xce3a5372af29d95d, 0xb2269b90011c0d8e, 0x3e6b9437063653d6
        .quad   0x90548a0b852d3599, 0x1f70b339ded6c001, 0x3c597efce2fbda17
        .quad   0x0c2aba07e3487a8a, 0xb1d14127fb2da9d2, 0x43211d5f6222b3d4
        .quad   0x5082b573181d6fd2, 0x3477b0d9ce30aae0, 0x633e1952af949a26
        .quad   0x71fffeadbc8dd072, 0x55824e3c1587455f, 0xbb39ca3376f4fa3b
        .quad   0x0497c6bd23789838, 0x8a496b715460b16d, 0xed911ca8b23ade2c
        .quad   0x6899d08ed8518202, 0x26cf951fa1016567, 0xcce6797c64cf676d
        .quad   0xb9ddf9badcd407e9, 0x4f46aacc293bcf8f, 0x659b1e341916f56a
        .quad   0xa476d3307c8abb67, 0xee6cb895f70fc6ea, 0x6fa0a2bbc61cdd19
        .quad   0xcd1aa4142d1793d2, 0x941da50f9b553bcc, 0x0102d9eccde3fad8
        .quad   0x5c9df1082c934908, 0x748b2c4afc1ed8a0, 0x3c78e0f9f31fbb32
        .quad   0x3ce8e6758fe1e4e5, 0x5cc5fccb86250d56, 0x188733f56188510a
        .quad   0xa1c6b5a5bbf394c5, 0x7c77505ce62ac198, 0x98bf86613c035641
        .quad   0x500b45cf65eaa0fb, 0x01c9fd0db449c85e, 0x69d2a52c4ec08b13
        .quad   0x64d85a40da0eaea7, 0xb929aea4ddceb767, 0x21aa4d5b2245f601
        .quad   0x85d2fa520b58ae68, 0xe0d8e83fc8c785ac, 0x3917843188cb7d58
        .quad   0xd30e8e9f5f8bbbdc, 0x0f376e72c5681e4b, 0x7f36b1cab6dc56fd
        .quad   0x9c8e5030de70e7fc, 0xe557a8a1e3a0ac7d, 0x07928d5b029ab382
        .quad   0xa48f1a65b0239a98, 0xd6e2f1e696cb4189, 0xbf21163a6328fc18
        .quad   0x5c6faab815560335, 0x85e97108bee3e691, 0xb9aba5ae89d54df0
        .quad   0x16306bf09a5c324d, 0x2c79ee056d20e554, 0x988890095a725e6c
        .quad   0xa3ffe585326ae29a, 0xb490062b830d1ebf, 0xe1af7b760f12b4e0
        .quad   0x8dd3c0ed333028a9, 0xab7a17dfc643b317, 0x15987eeae312a809
        .quad   0xb4142feb7ea15f0f, 0x05fd4069c7a1a42e, 0xe1b578f31b0e2b0b
        .quad   0x3d2aa8d24e659217, 0xd89a20f0f26a9bd2, 0x67e4adef706b30fa
        .quad   0x7cacac6b8588f490, 0x1a8dcd0a74e8e712, 0xceb626a90b0d358b
        .quad   0x16514c3558aa12d1, 0xc1855a3ad18d52e5, 0x118cdf414819fbd4
        .quad   0xbf5d4dbca9b46fc0, 0xc6f0199841dfd2f9, 0xaa08ccd3ab45b6c5
        .quad   0x1e75ef3b58d22ac5, 0x2dcbe910a577c0e3, 0x94aa9d4db80406b9
        .quad   0x12578fbe09028742, 0x8c85ec2af244f480, 0x3be6d5fb17eaa548
        .quad   0x324ee1dc617986fd, 0x47065e38397294a0, 0x3278250ca283b837
        .quad   0x4ccfc9928da4bdd9, 0x7f05e2298fadc2c7, 0x7fc4871b24c390c3
        .quad   0x52fcddae60f8d633, 0x19c1e94ccc83ee06, 0xd7df19dddf0abbcc
        .quad   0x6a29c177f118284e, 0xfd5762d0a67259ab, 0xccf9d1942ca72fb0
        .quad   0x7794c14d683bcf33, 0xa43271f77fdff346, 0x1b01595dc45991c0
        .quad   0x30969cbaa6ced367, 0xe90555891b6868b7, 0xab029f3530cadb2d
        .quad   0x60510fe5209038de, 0xe01d2d918e4fe6a0, 0x28eb3f89020420f9
        .quad   0x9c56a0cf858da49c, 0x66f9cdea4a1cb526, 0x8db908fe32c3ec12
        .quad   0x844d611637832427, 0x4882039d348b7c64, 0x5594371944a3e1ce
        .quad   0x210700f0fdcf0ffe, 0x9679973ece4692dd, 0xff1aab452971fa32
        .quad   0xdb2ca18ddad58975, 0x1247170cc5d9aca2, 0xe2b91fe06baa3aab
        .quad   0xa0d1c7ff305e3298, 0xf63de35086d92502, 0x06222ea17a70a366
        .quad   0x2119cb09ae7bda0a, 0x13cf64218b8fd3cc, 0xd9939a36f1d89caf
        .quad   0x2e5ceee9341279c8, 0x56f55416a8891b13, 0xc9e5aadcfc315316
        .quad   0xc22a41d89f937beb, 0xac9a210dea72402e, 0x63899d8a42f92128
        .quad   0x32cf7d290ab3480b, 0xb84a51741d37f00a, 0x63406ba553eafe6d
        .quad   0x188e3252eb470299, 0x221fe3a3ac38d51e, 0xb6bf04148342b65d
        .quad   0x9b3caf079ed2982f, 0x19a847620902c860, 0xdaffda62345a67f1
        .quad   0x7e785e9fd4e22d1a, 0x11275061f8893bf6, 0x6016b49d5526be3e
        .quad   0x424666cc31737058, 0x6e01bee583e8d856, 0x03f8873c29ac990b
        .quad   0x455d13122b426d0a, 0x6c73740268cc08a5, 0x9adc10f9f4bc16f8
        .quad   0x685ce5fce27c7775, 0x71525446f913fc71, 0x5c45cb1853aababe
        .quad   0xff130f0a4c9bdbb6, 0x64cd0cdeee65c7c1, 0x77b58316c8c06cb4
        .quad   0xd07ba8a031083cfd, 0xb70d144d7a833c53, 0x1df0e8b8101d66c6
        .quad   0xc5e513537381c55d, 0xd266473dd1b3855b, 0x7dcde5a730bfbf43
        .quad   0xf8f69aba5eb2b8e9, 0xc72d573c20f396ac, 0xb82a4ac032133a25
        .quad   0xe5d1cca0865940c9, 0x8dbdcf9340737b66, 0xc853518312fc5785
        .quad   0x3a116feaa36f2a83, 0xe583c17a8bfc0096, 0x3d0dd3f6cc6bac1d
        .quad   0x5ccbb510428577d5, 0xb585d9fc337a2d1f, 0xfb7a67a125547a12
        .quad   0x257d2cfd669b52ce, 0x5c736cadf52da17e, 0x1ac3550333d9e154
        .quad   0x8eb0b7e2644fafdf, 0xeb3600a202c5dccc, 0x416a8c1eccf46435
        .quad   0x9165fc33ddf0bcd1, 0xfb86cbc9b233130a, 0x62edaa57bd27acf0
        .quad   0x62e417a9194aa245, 0x7c233a13caeb607b, 0x602a9e1fe8da2c64
        .quad   0x6305d791f49fad08, 0x736c0cc8a804c84d, 0x92aa9b469e2a6173
        .quad   0xd51b065951e2e046, 0x76bf4b4f5b8a8bcf, 0xa4bbd3a6e7005441
        .quad   0x14f10bb6f7368c9c, 0x72b75bac67d96b76, 0xd669d58b8052fe96
        .quad   0x55c421e00786ce40, 0xa12590afa6f837dd, 0x0be54f6c0519168d
        .quad   0xab87a80050bc9f8f, 0x8824d6e2277e24b8, 0x25e401d39d401b9d
        .quad   0x23bc85434f5bf497, 0xbf821821497884b4, 0xbb20c94533bdaa56
        .quad   0xc9fefa1f29a4145c, 0x9dcba025d1112ac3, 0xf45b22b3750148cb
        .quad   0x46e66555958f72fd, 0x10b03c1750525222, 0xe3ce4a7c6a9a2cff
        .quad   0x0d026f16edeb8b0d, 0x7efc3814692698b2, 0x8992c70f2c02d6d1
        .quad   0x867a4bd5d04f751c, 0xd82de9f9217280ea, 0xbf962c21b0f08578
        .quad   0x9c8c5d114d233982, 0x53a7fce05aaf0539, 0x5f37b79c00e38849
        .quad   0xb13d72370ade81bf, 0x8bd9e5eb13aafe7c, 0xfb336ff710bc11d4
        .quad   0x4224efb50f7c0f97, 0x493e4148803ed150, 0xe5f62b4ed4e57ef8
        .quad   0x042e6d0401c9e415, 0x2234327135923848, 0x52ddc51980f05b27
        .quad   0x74af74920be88c4e, 0xfd71382968e06079, 0x5b8cf187ef1dd0c7
        .quad   0xd82e08fddcb6f50e, 0xe3c1d27862d23e58, 0xb0e9bafe46837922
        .quad   0xa788c505a0cfc1f1, 0x123fa1f650ed2bfe, 0x419fd072b585261b
        .quad   0xb2ba6608777aa950, 0xf4ec3f933fce0036, 0x4a4e70fae031c186
        .quad   0xfbb65135910e3f73, 0x86b63412c7b796b5, 0xe0d87db13a2526b1
        .quad   0xb120c78f75588a33, 0x8dae6854c2e83ae3, 0x356519beff423c7d
        .quad   0x5d227fec7a403b32, 0xf836030eae7c2319, 0x60677417685f4172
        .quad   0x07519496d6e032ed, 0xc6eae10a1b2c91ec, 0x0d4eefedd074fe33
        .quad   0x3df95f5b15ab5759, 0x558a613f65d53cdf, 0x883cbe0f5c61b58c
        .quad   0x2fd5055f17914b7f, 0x0d32f0235d88370e, 0x06fd658898400e0c
        .quad   0x8005271613c77474, 0xea994eb3d96aca99, 0x7de428caf5c67f3c
        .quad   0x412578920f8b1d61, 0x238c641cc421430f, 0xd1a21cee3fab4b28
        .quad   0xe587927aa93ec09d, 0x1deb4da3418d0d44, 0x20dbabbb2afc653e
        .quad   0x7397ac0877f8d7ac, 0x952912c03f071852, 0x24ac7209f038f3c0
        .quad   0x9a79e37203a6fb1c, 0x4ba65d6b6e63c312, 0x88cd92b1b174d7a4
        .quad   0x180e6160de82f57b, 0xec3d80c4c5a516a2, 0xc5feb539b11cf341
        .quad   0xf6f4e3adad01c64b, 0xf7fc6b082ddc0eda, 0x56ca9cea5cb23480
        .quad   0x090ad2389e61d406, 0x07532da1fcccf53c, 0x1418d7251bc93ce1
        .quad   0xd340a7b6d9304162, 0xa60d482c8c14de71, 0x795a68b91387b30a
        .quad   0x4a9c12155ee392e0, 0x707298251b0ad35b, 0x1ba35228318db74f
        .quad   0x11cbc52cb6d65bc1, 0x84f397586020adee, 0x05e36bf257dc4409
        .quad   0x703df91a2b3e330c, 0xa904c7321ce1b830, 0x4db6105bddde18b2
        .quad   0x27d12db86adcb319, 0x5a59d123b2413a0d, 0xf413f1845ce520fc
        .quad   0x5488ea9d8ce24ec1, 0x75c37a61d7997425, 0x3a160be443c1dfb2
        .quad   0x5502110a7813b974, 0xbb866eb34d8c5f7e, 0x5e9af9bc5402e4b3
        .quad   0x64c2958f3d1b189a, 0xb3e7c3cd2df18ac4, 0xc1739f21acf3a677
        .quad   0x5a1d044b70a96f76, 0x5f387af8738bb5e0, 0xe178f79a8aabd104
        .quad   0xa25b010a1c75607b, 0xe567f475ec305d9b, 0x61ca2c819ac163df
        .quad   0x417bf30677fc84a2, 0x0edec86f48f07d30, 0xfd35db912aef7d50
        .quad   0x099005b667bf53c0, 0x84ec74a0f6493162, 0xef43ab336fd2d50c
        .quad   0xa856f883aa2bdb0f, 0x5ab43695e9e855c0, 0x352ff5af63a62b10
        .quad   0xd08aa103614ef725, 0xa577144f50be4a8d, 0x3e3f9273e8982fbf
        .quad   0x6be1e3d0274a6d84, 0xb1450f5293f8cab7, 0x6a083f4fa6500e57
        .quad   0x8053c26233e5093e, 0xfab2e70bee94856d, 0x5c7aa8e05ae88c59
        .quad   0x6b4c02d06d25aec1, 0xb4c6c13179fd077b, 0xd2bec9e3bd2462ba
        .quad   0xd8173eebbc3dc554, 0x2eae830c698c435e, 0x2d492e6ce1a59d69
        .quad   0x92d4d59495e0cd29, 0x874b3719d7e5b1e3, 0x47f7888ae6bb04fd
        .quad   0x2d940229a567a653, 0xf8cb173d81be42de, 0x507f4c92ff194235
        .quad   0x5ce1167835da6f1a, 0x46884378db516bdb, 0x1aed1d38405a528e
        .quad   0xa81b5a09039772ed, 0xade812dca96950aa, 0x4d5566db5cae21c9
        .quad   0x0a59b7c9662d4bcb, 0x58137033c626d653, 0xbfe66c12ca077bec
        .quad   0xedc0f1675cbfed2a, 0xa7d4bf980e4824c6, 0x418037c542b78689
        .quad   0x22fe578597a4aae6, 0x1788b5f9122e19f1, 0x08f01e2a6e4a8d70
        .quad   0x22d7c7d85472140f, 0xa6607e4ce23bbef7, 0xdbef7f4432b9934e
        .quad   0x0425e049c0df064e, 0x0a1035ef0161bacb, 0xd3221c634dea12bc
        .quad   0x843ce7f9128f6605, 0x0e9cd78fe33dc344, 0x06d490f1f5831e20
        .quad   0x449e5eb81813173d, 0xbeb7220ef7b0bf01, 0xf79e0dab6eb3d1c1
        .quad   0x22ec80241f56f18b, 0x1e8dd29c51c8de69, 0x6e42580bdb9a3a16
        .quad   0xbaae8b179faebec2, 0xfc1b6761c72a0ad0, 0xe016f02f31a27ee7
        .quad   0xb62f2c6843824bc0, 0xd31e69c4c24d886b, 0x82af79a9edb29a18
        .quad   0xbf32f5bf2d8a0002, 0xeca4b78337a2d8ad, 0xa05661775c43840d
        .quad   0xb7ac51337c1a454f, 0x389179e6fb482dd2, 0x0f915d95aeb84b8b
        .quad   0xd435d4f5be92e1ab, 0x7d07cfeee108fb86, 0x1fd683a936f4ce40
        .quad   0x00cd80a5465a2eaf, 0x0f4c8aa38f1139b0, 0x7944ef2b89e92973
        .quad   0xe206ba3197aebf56, 0x887f393ddb7b9751, 0xadae36e03eceddd4
        .quad   0xeda056678ae4d4aa, 0x6b93526f380a8c63, 0xf712432dceec7059
        .quad   0x7da00a16c66ab2d6, 0x6182eac48549042a, 0xefb1ab5f98aa5d82
        .quad   0x38dbfff093603184, 0xfb399e1b371c4030, 0xaa72c9629db29baa
        .quad   0xfa13dfec6834b00c, 0xc666ae50c2e71a25, 0x8347506c1cd30a9c
        .quad   0xef240bd84c375034, 0x9a1e6a8a3cfb59a1, 0x8a84727598cf659f
        .quad   0x433bbc76d364b465, 0x4edf21ffd9c44e12, 0x379f91cfcc82518e
        .quad   0xf12050306aa117a5, 0x7ab5e6080ae705f1, 0xbf84cd0908da59de
        .quad   0x2a44cd47ac9e7471, 0xa81a51a4ec5bca79, 0x1c139a08dfd593c7
        .quad   0xe38d2fd209327f6b, 0x3520f3302c3d15da, 0x973354e180466875
        .quad   0xe50e08a308658f08, 0xf57c277d37692642, 0x494621b3be7762a1
        .quad   0xe7c81651a3eaa025, 0x0df4fcbc56d0d5b5, 0x1abe86a516e1ef51
        .quad   0x8e500c86567fab75, 0x850e9e8f3c633aa6, 0xf2b7d0d0ac142bdf
        .quad   0x7b741568df8ad801, 0xda48675a2e49815e, 0x1b1e927756463f5d
        .quad   0x2ac31466132e9680, 0x69b5432621f6a0b6, 0xe58c384515d31257
        .quad   0x03627dcb6714f9b6, 0x85dfba6feb62c919, 0x5ee17454ac373ef7
        .quad   0x6ba6269144522b6e, 0xce2e99aaa1503619, 0xdfeed80fd2ffda39
        .quad   0x6dbc039dbb0842dd, 0x7ca2f367b42f5af7, 0x05a1e5b6184944cb
        .quad   0x60a9b8b1cb3c0064, 0x4dd2edadb3b23ba3, 0x23aab853b89398cd
        .quad   0xe78fc3044469b14a, 0x6c6cf5c5ffc89b77, 0x8094de8f0d1b4b1f
        .quad   0xdd40d95b92c312ef, 0xaedc00bd38f5d5a1, 0x506b2d7a15bcd5f6
        .quad   0xe97d1e5cff1e9dae, 0xfec4296a0038cb5a, 0x52d552222ca8ef72
        .quad   0x50f6cec8971cb4c4, 0x65f1ba9c8fb0ee55, 0xf0d7110bcc5c041a
        .quad   0x6296d363a8ebcddb, 0x5e05f552478cee03, 0x07f8c02501f9e7f9
        .quad   0x483fd389d8ca1b95, 0xcdbdac00098a906a, 0xb293e8867d74aef2
        .quad   0xc9b2485bfa37deb1, 0xa08b2ad6b71b0d47, 0x87f49287ff414b98
        .quad   0x64c905a16368bd9b, 0xabb9f8c5048c68b1, 0x06c65755b5befa93
        .quad   0xbb0f3095d9ebf8f0, 0xd369826c67ae46a1, 0xcbf33237419e543c
        .quad   0x16fef4c7b97539a1, 0x91f0e366afa7e928, 0xb1bedaecbe3a7381
        .quad   0xe7160c5152774bdd, 0x5ffe521a60ac196d, 0x9de826c242fce5de
        .quad   0x15d9e21d3dc339c6, 0xff81df1b25d9aa70, 0x1d6ff521b13a0ef4
        .quad   0x26f765d22c8ff3c3, 0xeb9574ac2c451c2e, 0xc080a9678273a566
        .quad   0x5ddccb16bcf520f7, 0x7d9c24a8ca28bc8e, 0xfe983be36dab818b
        .quad   0xafdb3af0d7293b02, 0x0abc94a19465736e, 0xa185a6e87281766b
        .quad   0xa62880849c8fde90, 0xcb21e4304d304352, 0xde8862fa8141cda0
        .quad   0x2c417b0c65bbc29b, 0xaab41a3e9cc43603, 0x363b793ac93860d9
        .quad   0xab78e3a38e656ca4, 0x3feb2f7f375b0711, 0xe347a3d0a8e2dd1b
        .quad   0x7dc89d1bf786b4d7, 0xddf1df373b400560, 0xd54e41140be3f314
        .quad   0xf2a311574cebab1a, 0x5913eedf24a7b785, 0x2c99b5781caead79
        .quad   0x4ee730564c74f49c, 0x6b5988a811d9648c, 0x4c742e4ad7a4f9ad
        .quad   0x67e3dd476fa47c2a, 0x583766ff9185813e, 0xc5dd970641dd5264
        .quad   0x651f7207f12983bf, 0xee85396a91ee78e8, 0x358ea5057298abf3
        .quad   0x36e8cc7f71248d2a, 0xcd6ed26fc9b611a5, 0xe7c2c5aadb7552ec
        .quad   0x126f79afa67eab40, 0xa0775ed1f674a189, 0xba904c9467667945
        .quad   0xf51cb2d0eb2dc0e3, 0xc8a40704b3e4bd32, 0x8a541c7bdee75b5d
        .quad   0xca3dd01adf9d9315, 0xc0f8d6df1d2119be, 0x83cf064c61bc8405
        .quad   0x3b2b59a6b55933f2, 0x6f82e7d3b46995b9, 0xe9d93d2549219ba7
        .quad   0xfe0082f643617f71, 0xd9d8b0c5637e13f6, 0xa1728c99b287892b
        .quad   0x224fb3ad467047a2, 0x77ef3766ea2fbfb4, 0xd5c2a3cba0bacd23
        .quad   0x34d3d4115f936b61, 0xbc9eb6e9455755cc, 0x0151190c45feab9a
        .quad   0xd01ac0f877e5a968, 0x75b9182abb3126ab, 0xdbd09b4c971c9bf2
        .quad   0xc5b3205403518363, 0xe3f0fa1e41d1231d, 0xe7586553932536f0
        .quad   0x33c724b0dbd407da, 0x4a38d480284192b5, 0x305b0d6f706a5cd1
        .quad   0x7df48626e82ea86b, 0x06ce9d6dfa4f6ea5, 0x6548aefbbb78919f
        .quad   0x1dd44b3adaa76e53, 0x2fb0b78e11659c57, 0xc24a36ed3db991dc
        .quad   0x3164896a8bd99e92, 0xb4e666341cd27891, 0xacd8bbbe52422a87
        .quad   0xdc8d4ae035d5180b, 0xd220a2ec5d096372, 0x41ebb27a4321ba71
        .quad   0x57df7d3ac55a13c2, 0x20dfd91015462f7b, 0xceb11b7586d58d77
        .quad   0xd82682ddb941ce5c, 0x307af75cd1449d19, 0xbd768279376797c2
        .quad   0xc1c450a5d8f095d9, 0xa8b9899c971902a7, 0x8679a2250e21b825
        .quad   0x4c7399e7a10566ac, 0x142409300f79abe2, 0x4c7538bf762f954e
        .quad   0xe8a548dc5eb7158d, 0xae2e758e20315015, 0x4bb083a3b94ddbd1
        .quad   0x806c1f314c5bf229, 0xff486ee5809254c7, 0x30e777ac7437e094
        .quad   0xf2a7e001291750e8, 0x468a95edbee458d2, 0x8fbd6af8b830ca10
        .quad   0x3b0ae621c5824c26, 0xbe4b6ef120296fc7, 0xfdbbfea469290a92
        .quad   0x5add6978a623be64, 0x8aab28abe9093363, 0xdb2e303425629272
        .quad   0x933a26de1d642367, 0x9eb813813379c2c6, 0xacf996c041dd1ab4
        .quad   0xdeab5a2e6fb8fbb5, 0xecb4311910fd6137, 0xd27aeb43bb20c45f
        .quad   0xe6aa489595e2dabb, 0x0d75f2e518ea8073, 0x9ce634a2ba50b276
        .quad   0xd84b11710d58a0c3, 0x18b0c4e7528789f5, 0xb4dd078d7e3012d0
        .quad   0xe136bff4fb574f4f, 0xa2ffbfa324ac7f21, 0xf6bc1d098f808526
        .quad   0xbb743ce1ababf0d2, 0xece055f66ba34c46, 0x66aee03389afe616
        .quad   0x9ade7605ba8eb167, 0x8e582bf32901b8c3, 0x78d5bcabd58da483
        .quad   0xafb04bd4f47d134e, 0x2c8d490db45c92da, 0x2c96951e1945c4f6
        .quad   0xfe5f65d84a0cc6f2, 0x7c792d195bc83cf6, 0x45ee2ae16c0ac193
        .quad   0x646edecc0816bad2, 0x041dc26809b24d81, 0xb4b6b2bbbc3b1f07
        .quad   0xf431eaaf43943d8f, 0x37fe3733f1286514, 0x02ef2ccaf8157709
        .quad   0x46c12c88bd854419, 0x5b13da137f3a77d0, 0xfc1dbe63d5caa678
        .quad   0xe51b938b5348b11a, 0x301f1fd62d624de3, 0x1dcbd8d1b68ab4bc
        .quad   0xf4d8d3a3fe912a88, 0x5b0c42659a2441de, 0x5c3abe2f5c2ad311
        .quad   0x86f5a76546d2d6ab, 0xd455a27b349c3b25, 0xec58a194dd66f0cd
        .quad   0xc652fde35e2a8922, 0x1017ac4526d72c00, 0xa6db41c9cac1bfc3
        .quad   0xe5bd0f5012d189a7, 0x57e7384bb2aeb2c3, 0x95609df67241f329
        .quad   0x2780d1a2bbcd3c85, 0x68ba4c167b12e3d1, 0x3814e90702f4dce4
        .quad   0x26cbeb52bda77ff3, 0x7a8375a5317c2a3d, 0x71c5e11dd97e5e5e
        .quad   0x54c2cfcab3d0222b, 0xe39ff08235b7d52c, 0xacc6ec504751485e
        .quad   0x7f6650984bd6ca1c, 0x9b0569acab3ae171, 0x4baa3f10806d6a5b
        .quad   0x88385d246fef91fd, 0xe11144510e1a0242, 0xcb9ef4ead35be792
        .quad   0x0fb0cc245f201c2a, 0x3293d13d6d3c7dfc, 0xf0192e00399f4dde
        .quad   0xfc131c381e9536ae, 0x25a7b251aa5471ad, 0x69daa96cfdb50240
        .quad   0x778303b3a336c30f, 0x7d800724d37ee9ea, 0xdb7a5db1e28fe524
        .quad   0xa6629e7058edccb1, 0x16f37ce7f27bb493, 0xc7f18457e7d34836
        .quad   0x05e465e40761bcb8, 0x15fff537c4683765, 0xc54d56f2fede137f
        .quad   0x42ef005ebfa5cb73, 0xbb9393d37d656c86, 0xe7f8f0eafd016d9a
        .quad   0x4a39c1a211f4831d, 0x859985dcc6a369ca, 0x58673c884db0081f
        .quad   0x5628c06fcc3d272c, 0xb68a4484e0021c72, 0xf50d74e5600cad4a
        .quad   0xd718d2ecb1b190cf, 0x4d4a75b5246ce607, 0x80c29b435f924d8b
        .quad   0xfea1194569d87582, 0xa6954ab36230b350, 0x94ca7ed3a10ccbf5
        .quad   0x19482f426f9e5e68, 0xd00a33d424dfa6bb, 0x24a4c89a7d980102
        .quad   0x33c7760fa54da688, 0xca431588cd31d087, 0xd4c1f86d9e544e1f
        .quad   0x154160a429e53f78, 0x8b9b8da27ed4cdb7, 0x0b335df1d9bfb7fe
        .quad   0xaf4a6244fc52e304, 0x61f7085335185e8e, 0xe058435262b59b21
        .quad   0xe174d8b375cf428c, 0x263128e4999383f6, 0xcc2b18362f3bba71
        .quad   0xb9a4112439d394fc, 0x69b4d7bfb6efe528, 0xdeb1fa7c99cdcbfb
        .quad   0xaf780d8c0f80aa0b, 0x50b14bf311d12feb, 0x10d27c86b1afe632
        .quad   0xfcf3a71eec967bb0, 0x1d989af3efaf56ad, 0x319a7e721331798a
        .quad   0x00241323b1740be3, 0x4a4d3a016c5752c1, 0x6840546a06070327
        .quad   0x26f4b3989d95e147, 0x655158305a3f27cd, 0x916667290f23ef52
        .quad   0x4c74956efa1f00d6, 0x6a659a3073b21a10, 0x78f3901a63f2447f
        .quad   0xb2aeeca37d72614a, 0x18da67fd093e36a1, 0x6a57c9d6806b8fb8
        .quad   0x3d7adb5760aa1810, 0x3e4d873bb52fc332, 0x295311750db61a78
        .quad   0x3a930cdab79438cc, 0xa439b94a6ee3c46c, 0xccc42ac643359a23
        .quad   0x7b0a88d2b16a3b28, 0x9f7b1262ebd255e2, 0xbeabdea9376b020f
        .quad   0xad0ddc0999c321da, 0x0c6d3115e5f70967, 0x8d360269be9650ca
        .quad   0xe487e27760a8cec9, 0xb1e7168b6aa32231, 0x1ad8d286d591f999
        .quad   0x839769714637feca, 0x4c00781479f6e1b9, 0xb5ee170d476c81fd
        .quad   0x205429d350d0f667, 0xa6e4fb14b688c760, 0x515268c36e6f562d
        .quad   0x53144ab0cc80a441, 0x91d38bc29afd20c2, 0xf57806131f1862e1
        .quad   0x6b6cc1a11282b4a1, 0xfb5c6a9feb988f07, 0x2890cec5b35f892e
        .quad   0xf7a8bb0076c75e42, 0x58d45d563c9145fa, 0x5b86abdc4ed33d7e
        .quad   0x21c7545ada31f18e, 0x9c9377facca8f1fb, 0x2ce7033210a0f592
        .quad   0x53cbf73c65fc02cb, 0xea0bd1d4323a8f86, 0x24962e9677bd63e5
        .quad   0xef9ee19009d9efe8, 0x3430b15daebf4bc0, 0xe0db752f660e80bb
        .quad   0x7685d8fbecd4ac9a, 0x6c6cd2058fdd0cf3, 0x972a7bfb003376b3
        .quad   0xabf3ab43890e6f75, 0x3b4b889d94dd3994, 0x6b5fd45ca7e0259a
        .quad   0x1501463eefa19e78, 0xa6e3cb50d63b4462, 0x187dc42328e10927
        .quad   0xb094d7285d37d2d9, 0x1a5a2b50fb74a782, 0xaac44848b8e82c67
        .quad   0x5dd1a51f3208a574, 0x2d13d66c43b40cb0, 0x1b79cf8bf94a8270
        .quad   0x17d901dedb55560f, 0x729ea21b653adc5e, 0xbb46d5db94c1a3ca
        .quad   0x81f4fe6f3d9cfa2f, 0xab54b3fcb3ca167b, 0x5faffbabb94ddf83
        .quad   0xa06a4a548d6137ae, 0xcd15194c1817aea6, 0x603c799e9b400d47
        .quad   0x03a7cbd699405858, 0x631fadd1fe40b960, 0x7f795d6673c18f52
        .quad   0x6947e0d3769f242d, 0xc10f1747080a1d04, 0x099a29a0c6facbd0
        .quad   0xc6a3feb43c69f551, 0x763699b963f311a8, 0x80cd849c2a3f1cb4
        .quad   0x919cf1e17ad6acdb, 0xb956cb9e311a8903, 0xd99ef0f99e3bf3d6
        .quad   0x560c124f10bbb114, 0x4f3cddc1c2cdea4a, 0xce4d6f53ce41dea1
        .quad   0x038979d67b5453b3, 0x5958356455c042cb, 0x69bc1199f36b8a31
        .quad   0xc61e16374b3619e8, 0x3e00f249cce6915d, 0x0c37fc517f5675f1
        .quad   0xfa67b2d99a64687a, 0xc1f170a27cdac8a1, 0x913313b484ce3b6e
        .quad   0xf1b9c9db8bbc7c5c, 0xd7acd50ab13d2ea2, 0xcc843a93627f0e7f
        .quad   0xb6849543c22c495f, 0xa4d084fd44694543, 0x686333f36808801c
        .quad   0x12dc211bd5cc8533, 0xd9a6b82848d8aec7, 0x082be71595f73a12
        .quad   0xc6142dcf7e817363, 0xcda5dba081e14c0b, 0x68dd3cc0ba5ac6c6
        .quad   0x1738e6b0c75a6f4b, 0xe7f53c771695782a, 0x433b93c4892fe4b8
        .quad   0x1a953df77712fcdb, 0xe943b6efc462c036, 0x5075c06417129b4d
        .quad   0x778ca825075b10c8, 0x29535118bddb799c, 0xf2c542e3dd916520
        .quad   0xf5bedd27c860d1d0, 0x8ce453ead73b83c8, 0x4e36097e42b3a5db
        .quad   0x2a66dd6ada0859e5, 0x3eeeeb3fbc75fcd2, 0xd778f32033bc3f81
        .quad   0xc0607ae6fc9ad942, 0xf723699c28850df8, 0x0531e20f3161e28c
        .quad   0x1b2dc4180c4df79e, 0x760b7aa94c593969, 0xaf11993a436398cd
        .quad   0xd0f0a23f396f5e1f, 0x1b06ad2ba5d5b4b7, 0xbc462eeb9338be27
        .quad   0x52be0c69ea0f1a59, 0xfff69ecbb7ad1f1f, 0x051d40d9bda70559
        .quad   0xfd9efd0b2b1aa091, 0x5db4e8895b0afdf3, 0x3f404fff951c3e78
        .quad   0xd0a6774ad0a7ce84, 0x3fc10c2898342f56, 0xf21378074472e4ab
        .quad   0xb117f86de4e70974, 0xa3fe3f7dbd0800e2, 0x9c608a5aa8cf9166
        .quad   0x6ef20450d9cdafe6, 0x05f52afc09b0ccf9, 0x71ba64fc69268e8b
        .quad   0xba5f1a8573f942ff, 0x5ea05c33607219d3, 0xf938a6cd4301e466
        .quad   0x20f75c9f1cb9ebf9, 0x97e4425e5ab13c02, 0x5ba82b109aec6acf
        .quad   0x0cbd56e0d4b84649, 0xbaf49ceaa66281fb, 0xb58b978c8495ba39
        .quad   0x97cd2ae85f7a6c2b, 0x2563ccaa50e39c45, 0x432a647b8add3384
        .quad   0xb8adca6a0cd53229, 0x7692a0f4528e9914, 0x98e3c7bcf89973fa
        .quad   0xb93e53e016bdccab, 0x474a85c20292b802, 0x067786bab31c32ef
        .quad   0x903069047216ff93, 0x6cc4a4cd1f1d921e, 0x1faa3520c53b6c34
        .quad   0x6679b25aa0c37dbb, 0xb4b9de0714752c27, 0x46414f6ac6ac3012
        .quad   0xaebbfbf216296abc, 0xfd59637435a5583e, 0x62ed60e172ca2067
        .quad   0x7cadfaa1141dde13, 0x19886c3d9d67a6c2, 0x836aa0974b44d025
        .quad   0x3646895f0964ff4b, 0xd06617a61499d19d, 0xf92d89e45c977212
        .quad   0xb42a85f48e1481e4, 0x9ad7c5b5e69cf9e4, 0x4d5ccf6ddcc2a0b3
        .quad   0x2ededdcea56287de, 0x7c701632fcf3d947, 0xd5d6762895591e2f
        .quad   0x771cef1a3ab527aa, 0x160ebedb7376d272, 0xc66b4de15de9a1ec
        .quad   0xc4d60424aab4967a, 0xbf6f7c390cb4330f, 0xb47177fdbbc4c135
        .quad   0x0c7700b818e423c5, 0x2f59e30895388f7a, 0x772bbb502c3c201e
        .quad   0xada5a2c40287416e, 0x0a872dc46e16a9b0, 0x37ec2766e310b196
        .quad   0x64d814858572efc0, 0x829ee3e7823917eb, 0x96b2e6b58cd21403
        .quad   0x1a1ee04d8f16a7ac, 0x9cf6e749ec0a40b5, 0xf6a60e61b43a50b4
        .quad   0x324dc803bab68724, 0x621d8978273c4781, 0x85eade3d0564841e
        .quad   0x70ff7119ac397d5b, 0x971244d18cbb58cf, 0x1c450be41b4af4a0
        .quad   0x8e7164083a61d113, 0x6ec6b8d0a22332a7, 0x539d4c934f720b00
        .quad   0xbc7333b29f1a94df, 0x2e9ae66a6d48680c, 0x2ada314b15a29825
        .quad   0x45aa0e0250a1a4e0, 0x2ad8d5c09d800431, 0x66808c4d0308c8a5
        .quad   0x59a2cb3f4fb7c05b, 0x03a9ead6c5621f4c, 0x23838a8dd05a37c8
        .quad   0x6b73d98cf5ee2450, 0xaebf91f52d479233, 0xc1dba333083777fa
        .quad   0xff5cafe81200a4ef, 0x424997628254d178, 0x75e7f63bb4672f0e
        .quad   0x00009281aa6194d8, 0x20f7c87e16545077, 0x3acc7d21a8d3958d
        .quad   0xf303944515d82d88, 0x651d392e260cf36a, 0x69c7f3b6198afc6f
        .quad   0x302a303dea707df2, 0x2a60e8c0e6af6a8a, 0x2a29f6e573b2f8c0
        .quad   0xddf9371e51f4404c, 0x50fcc3252d759951, 0x3ff3adddca9b681c
        .quad   0xe7e2c9c05b9d47d2, 0x7f0a9c8fdea35646, 0xff1632f65d91f33f
        .quad   0xb51a6c7c5a8a7909, 0xdea6de71fd7b2891, 0x96b55fc5428489d8
        .quad   0x5a1def4de6b46c9c, 0x0bde68fd7bdd8062, 0x5f93a4ef497ae37f
        .quad   0x9bf852e7a831c80e, 0xf7cb8b541845b958, 0xf88e43e9d41850e7
        .quad   0x18c21df0c244f8c0, 0xe76aad5ac193f670, 0x5f2ae8db2e25cce9
        .quad   0x59f7ce2709bfccee, 0x8f3960c0a0392386, 0x8de9ef46c4d4bdba
        .quad   0x85763ac9d099e181, 0x60478ef78ab4112d, 0x0c1e50804774a64d
        .quad   0x5b57821d367ab972, 0x2cfc0390721b3d43, 0x8489997b52d44607
        .quad   0x1b0ed988a4f75842, 0x440d4e0a78fd50ee, 0x4b9faa18b0a85dd5
        .quad   0x16f4ea4a828b6af1, 0xb143e8126e877743, 0xf8071f07445d7066
        .quad   0x908174d363d0bf30, 0x4ba975c780dd5343, 0xe2de44de2913175d
        .quad   0xd8ff9e6c0fcfb319, 0xb6e4b80f2a2ba7c4, 0xb47d7c48f41c4348
        .quad   0x9a6e8b0ae99f8b9f, 0xc13d304d17b2094c, 0x30530bc4536d0768
        .quad   0x781bdfe73aea47aa, 0x930da8b905c44e0c, 0xbaba3e2d217a295c
        .quad   0x49d8913adf290893, 0x41f629e80ddc07c3, 0xd1f0a421578b1a04
        .quad   0x7786f7b92339b981, 0xb629e857594b449a, 0x531719ce9a6d8c6b
        .quad   0x878a796d46b99f0c, 0x11c9c10957d89734, 0x2fc27cd5d2938534
        .quad   0x8eaaaca2a7842893, 0xfdd98e06f859f4f0, 0x891e7f205d9b73ea
        .quad   0x07f9a8d95daad59e, 0x69a82ce5d53f8095, 0x259186c4f993b370
        .quad   0xa2d98ede324c05a7, 0xb75ce241807deff7, 0x26a219154c51664c
        .quad   0xc95f0b319390b0fd, 0xe32528c91bb133bd, 0xe001a759fad96471
        .quad   0xd7f17d23187afa64, 0xe4b9ffa31a2a031b, 0xf81cc8dd8e8cdbde
        .quad   0x796658129d744916, 0x333b06d922fafae6, 0xe7eb3916a3dd92e4
        .quad   0x122ad009c7bf03a4, 0x76d5737d48c90c4d, 0x92292ae44e6b2bc4
        .quad   0x0442e21f70d9b352, 0xbcecc81334c235be, 0xde8a93e37e4b7b38
        .quad   0x6173ca0c4625dd36, 0x9bfe5955edff4222, 0x3f1ff7b10de58434
        .quad   0x69ee2afa3ebf1854, 0x35c0044f8424d3f8, 0xbc12d3e2aa0b3a93
        .quad   0xd4102f51629f6fbc, 0x4cd89a89e8d72e44, 0x1971ba21a8de4eec
        .quad   0xf11960a1e52dbb10, 0x468ab491c9b90004, 0x42428433496bba09
        .quad   0x3d3b3d139c467819, 0xf81aa0d811b9fc7a, 0x7520786b5b657a23
        .quad   0x3e60bf96943bacfd, 0xf9f2ea23d5ab1299, 0xe59d37052aaf8a28
        .quad   0x4a8f89289cafa3d2, 0x1676e7f8b378e795, 0x7859338717f4bbd1
        .quad   0x76357b1be6a1bc27, 0xf9e67a7c99131eab, 0x1073e92105d41c82
        .quad   0x4d9659fd3dc37f53, 0x3b3b50df7175d11b, 0x7512485ac1a0ed24
        .quad   0x38ede531d1a59f27, 0x38cc6c4fc54bb3e9, 0xe8b2cdf61f502270
        .quad   0x0aaa89df6afe9396, 0x4e34b9efd533d4df, 0x36600f52cd2bccab
        .quad   0x3a927c65859d1810, 0x4445703a9a683b61, 0x45c5cc5979adbb77
        .quad   0x271ea7bfb811a0b9, 0xd3a3850fb2bca178, 0x15c631c4e92bac44
        .quad   0xcc0eb0b6521c5318, 0x909a684fe0818a67, 0xaccb1e9e20050667
        .quad   0x3db7fdc9292ef5f6, 0x6b77f1cfba0e1461, 0x3cb2d5300fd79f4d
        .quad   0x01009743d9968fe6, 0x7c30d513069224fb, 0x7a0a89a143581b9c
        .quad   0x52ccedfd75f60428, 0xa0010cee05a861a0, 0x242408ca5a38a92a
        .quad   0x024694461c337bda, 0xee289609322f7ec4, 0x8b5f98d32cda3c35
        .quad   0xdf867b54dc59bf13, 0x96145769843df78b, 0xf5d1f8dcc48cc1fd
        .quad   0xfe4fd1da080fce08, 0xfe09fefbda31c24e, 0x9f6094ce64731e83
        .quad   0xed6e269c50f317ba, 0x36f6b8d5756fe3a5, 0x0af0c03f5acd7eb8
        .quad   0x2261299b146441e9, 0x4b29475f8afbc3e4, 0x9616caa9abca4407
        .quad   0xb211d1450d0b9f40, 0x34ae0d5d323b2fc9, 0x0a7e0aab7031358e
        .quad   0xebb69453a3fdbb37, 0x51d8202d04b9a51b, 0xfd7a0b2fbbdc43cc
        .quad   0x55fd5441fe99bc4c, 0x86ad030345dac797, 0x861e14e9989670f5
        .quad   0x80b94c767d236e17, 0x8ef77b23bc6ad097, 0xbd66e5241a6b5fc3
        .quad   0x85f07f064d4de2ed, 0x5e3a170edfb2cd4c, 0xfc6e880a5547f5d1
        .quad   0xadc2ea0a4a1a41bb, 0x6caf1b894b942803, 0x6094386577bb2c2e
        .quad   0x46e5406abdb295dd, 0x308cc94528788205, 0x443c2e9375337b0e
        .quad   0x9f0b81068d577057, 0x49c64f24731a1275, 0x14937d8dd7f9c28a
        .quad   0x5c0ee7d947a75819, 0x4c18415153a9a659, 0xf959e3b850f57738
        .quad   0xf0f4916c83972567, 0xb92c976e3afcc34f, 0x15a1fd16c13eb647
        .quad   0xa325e856ee2e7ccf, 0xbc063c10a41a1849, 0x52384729b3fa6c79
        .quad   0x5feaadfcce4bbefb, 0x96a647793c67a69f, 0x3da6b22bd2b949df
        .quad   0x6d78a8dfc056bd17, 0x5b4ecb0add78287c, 0x615230e9e3cdf89c
        .quad   0x4e6e2669c66a382d, 0xfaecdff2f2344771, 0x550e90162508dda4
        .quad   0x5530c2c47b1566c6, 0x70cc28e0982ecb05, 0xd63b9f406ec7c195
        .quad   0x4175d64259ec0697, 0xe843bff1ff5beb0c, 0x0263bd56bf95a966
        .quad   0x1fab7aad6fa2b66c, 0x14dabb4424796fca, 0xda0cce3f1a19c3d5
        .quad   0x82529270c0f5c64f, 0xb1c4306f6bd316af, 0x7f285c321791b61e
        .quad   0xfa5cc7eb54e87654, 0xab6d9e2ca8b01b00, 0x7a8d989457e38781
        .quad   0xee1f449638ba425d, 0xea7ec6b6e6bffdb7, 0x08167e60d1f1283b
        .quad   0x39bec62bdb939e02, 0x62041202a4eb3608, 0xe75e38d85e1cf419
        .quad   0x6e30874a67b1e562, 0xfd8cb62965ce5e0c, 0x6665023fbc4f886d
        .quad   0x6429879abc9f2cc0, 0x6fa3947506e80902, 0x3f02670375d83250
        .quad   0xc3d91c9722b12c85, 0x7cb553bc6d7d8de2, 0x8e101290326fd0a2
        .quad   0xd22fc662e1040350, 0x72c2ad0841e14885, 0xbf639d375b9c5747
        .quad   0xd3f0f763fa9b4199, 0x885705a07b40a400, 0x9d33a5f3ebf245d8
        .quad   0xda7f311a56ffae5e, 0x99bf2e29277e23c6, 0x1b640a2d84613a64
        .quad   0x3932fca7f89d4c1a, 0x26b1656228f1ff7a, 0x8d24dc59ad8e1603
        .quad   0x5d3b10cd9332628b, 0x1c3120ccf2c80403, 0x1612096921755740
        .quad   0xabe1ebf1086b7941, 0x43b03ffbcb790da2, 0xc60e5860f3326f07
        .quad   0xa696c9481102ba42, 0x9176dc6b465123c3, 0x3bf7034d31ae4e93
        .quad   0x53210df2218a80fd, 0x97a00d70cbe85705, 0x049858c4e7c6571a
        .quad   0x890ba42f5505ef53, 0x888dcd337dc54eae, 0x17a2b9a8f7e5520a
        .quad   0xc52f1d1be1966b1d, 0x233bb7fa0242df80, 0x5296f20024bdbe88
        .quad   0x48ac76c4b3285110, 0xef0f3ec55bee67bc, 0xf35b934b37d6f649
        .quad   0x04833c789054ea19, 0xb08afa7b3f7e3ef0, 0xe5fb55ec2fbab2a7
        .quad   0xda64ef556907c255, 0xf7e3e43ef4b34dc3, 0x7bfa29436cd65f28
        .quad   0xbcd0f31be9565d14, 0x97f6184b17b6607d, 0xff45d16a44420910
        .quad   0xe5abb4f06e0bd1c0, 0xe0790dc1c93d3d52, 0x947bef030330d47d
        .quad   0xd1fe88f874c726ff, 0xef83be6bcba6404a, 0x185e68168d299e28
        .quad   0x95ef06978ea9a645, 0xbff0933c330f95fd, 0x6f1307774aa68fdf
        .quad   0xe8d2f226897fba5a, 0xa55887107eaa9c5e, 0x6df5ea0b27299485
        .quad   0xd8bbb4540b7bb4c1, 0xb293db83b40266f9, 0x56c64197c4f8e62f
        .quad   0xed9244dc5a400ea0, 0xaddcaa826a95fbbd, 0xa3fb3923b579e318
        .quad   0x61fd57c6745ff49d, 0xc3575286309157ca, 0x23a60cf8318800cc
        .quad   0x2003dfee241a4c5d, 0xe2f7e6b7fbe8da38, 0xeba0853d67e474c7
        .quad   0xb6a85841bc8d9d8c, 0x41615af492861f9b, 0x62217823a50b81b6
        .quad   0x76ae6459c6a56b9d, 0xdc7dced5ae6d5bd2, 0xb94e767d01696fdb
        .quad   0x0c15372fcba8bd20, 0xdf766a9a34ad3035, 0x4de3fca917f21eb3
        .quad   0x61628ce81160d550, 0xd4256e8b4f0ab618, 0x3a968e167d171646
        .quad   0x2eec8b9daf1ff303, 0xa06c56812363b1a7, 0x6bb3c5f9d697d16f
        .quad   0x18c77f332280a88c, 0xb5b3425a240b89ef, 0xf6a579ccfe0a6ce6
        .quad   0x262614e8dcdb9830, 0x3ac47998487db3f5, 0x7d26a6b3e1767c77
        .quad   0xb26194e8c86071ff, 0x8a3ced7560434cbd, 0x37eb5f2156369eba
        .quad   0xc1dd824504534eb4, 0xbdfa8eb6f80e06b2, 0x52c4db4dbef81cd8
        .quad   0x5b0b0e73358a0bb7, 0x7c8bd5803e6d061c, 0x3554bc0b04f632e3
        .quad   0xadc92920dddcae05, 0x19ac0a0f90396ddb, 0xe24ec2c72d7d2151
        .quad   0x07e755d510ebc11c, 0xa2705ae2dfbe4683, 0x167d02da0dc0ddab
        .quad   0x128844348822a901, 0x46577d2e97866adc, 0x9c3ef002ffc0df0b
        .quad   0x6d460fc4d506adbc, 0x8c3631e5aff8ad37, 0x528fdd434560e3e9
        .quad   0x9fb3bf65db0ee8da, 0xc28a34703176c434, 0xd462470dcaa4764f
        .quad   0xcb9f959bdde19800, 0x37170c406a161781, 0x8a0c7f19fa0c5be6
        .quad   0xa45d6180a2fdfdb6, 0xb196ec6d8980bddd, 0x630d0f62c6c0471b
        .quad   0x99fd29e8d79a89ff, 0xb108929aca14ff8b, 0xeab9b455b48c5c57
        .quad   0x0e1eee028fe0805e, 0x6761db89fc9c1a04, 0xb5ae85b2f2cebdc1
        .quad   0x3ac9fac388e4f2ab, 0x292a997ef46b018c, 0x926dccc3213e0975
        .quad   0x6ce8b1d900c8ecf9, 0x112e1c8e97463362, 0xa3da1dda41a4c9c1
        .quad   0xdf14cca200eec262, 0x6310113d809ee607, 0x447ebaa197baadd9
        .quad   0x9d359f70ba68f171, 0xd9a56ca7c006c03f, 0x26a66810cd31ddfe
        .quad   0x6cd356c49f7d30a1, 0x4d9a78831eb62018, 0x1f293e8a87f90e42
        .quad   0x9707b541433a5957, 0xfee72af101473b21, 0x20806baec8e6d1e7
        .quad   0x319e8e04251a6839, 0x22439f565df5c338, 0x2436e761e04a376d
        .quad   0xff62361494b6c998, 0xfa58c3e00bdbbaca, 0x6edf77ed730aa6ee
        .quad   0x34d874adba26f09a, 0x6acab4d0a7f4cbf5, 0x8f6f50006030475c
        .quad   0xff443946840ba4c1, 0x218ffabb4ffb7ea6, 0x03d947bc5ea2765d
        .quad   0x625c93066bb48f5e, 0xe47d00cea48d6dc7, 0x2de88e07b7a56ac9
        .quad   0x4516381bd58a7e63, 0x9e9891364a1562e5, 0x4ebd63a572016b9e
        .quad   0x4b0815b16fe5d077, 0x3996cde7e189fe85, 0x96eb1e49083c4224
        .quad   0x22915752e24d5cfb, 0xd50b636d1d741348, 0x06b441e9d53a0fd4
        .quad   0x4c6867aad246f018, 0x29c3215bca307204, 0xfed054c5f7a9ac6e
        .quad   0x4d3c4050464e9a78, 0x49469538b7c6f80f, 0xe615961294f898a4
        .quad   0x2d31912490e60718, 0x5d33b9c733592948, 0x391faf2fff4c4887
        .quad   0x4d91c150eb472172, 0xbec295cd6b145762, 0xf45dfb883a97998a
        .quad   0x2551e2ab4b1b79b6, 0xab0590db04259127, 0xa986898c71a8173b
        .quad   0x80025cdb13972ef4, 0x3c1a4bdb7ffa5962, 0x88a44e50398240d7
        .quad   0x83d32f41d5f1accc, 0x64b753dbc592faed, 0x7a70115f323bca6c
        .quad   0x12f071c1a427be6b, 0xdd58cb93649d5f48, 0xec7d11e8aa26702e
        .quad   0xbafe8851cffc9f37, 0x5ea7f510d68e2c0f, 0x74b1c8e8ee92740f
        .quad   0xf134ff83769bb9e6, 0x91df19e7f919cecf, 0x863eb48cca048789
        .quad   0x1ec9892f068279bd, 0x7de597c73fa59454, 0xeb62f1a6dacc65e2
        .quad   0xa239555d59daef15, 0x8e2eedcbe4bf7e55, 0x837d474336389f72
        .quad   0xb216b9742175fd7e, 0x8df18f04fe6842ea, 0xbe2e2cbe04ebee42
        .quad   0x8411a797c07e6b31, 0x0f1628280c5247c1, 0x255685c29eeac1e4
        .quad   0x4fffb45f576a0a03, 0x5e42df30e143ecdc, 0x7235e3e00d819d79
        .quad   0x33281581cc2bc32e, 0x0ae5302a2c6ebdcd, 0xe6a45d4e345a0520
        .quad   0xc77bdc7c5c8c1334, 0x2e86c0b01b711eb8, 0x61265511fd524c2f
        .quad   0x03ea3c63f86f5cdf, 0x11b7ce9811eb8891, 0x0b90a3054dc9e315
        .quad   0x9992702f959f732a, 0xaff92a504b7ffd6a, 0x2b112a362bb11002
        .quad   0x49985d2dd2f1ca7f, 0x72c16b962446b556, 0x7a442d89e9e39f58
        .quad   0xace8cb039c90aead, 0x7001538eeed28010, 0x9cbe3c1fef65097c
        .quad   0x6debb28d4233bbe0, 0x9ec45bdbf9f893d9, 0x830e46b1d60176be
        .quad   0x198bdc3b5975e1e1, 0x465bc7af9a2f1e6e, 0xd1016c4abd3e8190
        .quad   0x30b662c0a6c097f9, 0xfbd59626090c5d91, 0x10d837c9a3ea73fa
        .quad   0x7d71ff013b96e7b2, 0x4a1dc60271d0d2e1, 0xc277bd9ff254ac27
        .quad   0x247ba002d904cf2c, 0x5bc9d35d0f1d2c69, 0x390ac5764b25ce27
        .quad   0x47b5698de0521ab1, 0x345a7dd383d376c8, 0xe1419b297091ce9d
        .quad   0xebeafc57f0fa7ae2, 0xd2f238ef4501beb2, 0xc063f005f1a3d865
        .quad   0xb0a87a29acfdae8d, 0x28bb0cc0198ac897, 0x0ae112485f208b66
        .quad   0x858af0b88dd1b5e8, 0xd534855070cb3204, 0x642fd62b71ed6624
        .quad   0xae75463a04298f14, 0xbb91b104eb9be3a1, 0x7f7119dacf617750
        .quad   0xeaf1531e124e2d59, 0xf30f95cd58a9c661, 0x336b5a14eaa586ba
        .quad   0x305500c36cd4455e, 0xef6149ef391e88d0, 0xf80ecfa551af8161
        .quad   0xecea120159f5f224, 0xa7ce1091bef8938d, 0x8de74d9e8eb92748
        .quad   0xd5659320695b3b02, 0x92fffbc5f8164cbe, 0xded385bba14ec814
        .quad   0x34559c89ed76bb0d, 0xf64fe00b5823d518, 0x3293654416a44554
        .quad   0x2b2a968dc197bf68, 0x57041cb8b584e5ba, 0xbd592602253470ee
        .quad   0x503a73a8426fcb83, 0x9ba1545d097849bf, 0x3b603b32dcbfd05e
        .quad   0x052625ac585c1738, 0x6bdd834a9fe43ad2, 0x09fc236a64957b45
        .quad   0x66570ad9af34fbc9, 0x9737ff94d63290fa, 0x4156c201c935441f
        .quad   0x520bb194dd0a1126, 0xe5c25670146257da, 0x1ead549c89d6b8c4
        .quad   0x110fee152a9efabf, 0x895451fca70b22f4, 0x7d172e90b7fee310
        .quad   0xc8400cfa4fab23fc, 0xcd83854cb31aa9fc, 0xf974c4b05e10dccd
        .quad   0x30dacba42cd941cb, 0xbe838aa0b0c82a0d, 0x2dacd8a0702b0441
        .quad   0xeefb8ad0d10c091d, 0xba10e62a93091df5, 0x8373dec7ee1946ca
        .quad   0x6e5e032aa70a4169, 0xd065e8cb366db9bd, 0xe9c025607a6689e6
        .quad   0xf89421dc29357265, 0xb9f738ead6435abd, 0xd35a0732c25fd791
        .quad   0x43bfa746c7ae9739, 0x6d70b6f79e753b5d, 0xd212832c2e0c7b25
        .quad   0x13a8392ddaa4ccb6, 0x88635a4be5edf15e, 0x1f32058cca605f8e
        .quad   0xf405a85b31acce08, 0xa3a8e842ec9d4b44, 0xabf2dc26d97f4128
        .quad   0x08ef0e3e98324015, 0x7de98c6719cadeef, 0x5e5803a16d5e13d2
        .quad   0x7605e880cc239643, 0x8e556adcedc004ac, 0x7e0017769da235d3
        .quad   0xa5f2d45532d3c7a0, 0x3eb1e6f7f6c5f5b7, 0x1a578c40f34b59dd
        .quad   0x5ad2fcd5dd6a8b75, 0x05dec0dcb45de0c2, 0x9dfdfc73762762eb
        .quad   0xccb7bfb9badb9542, 0x16968c6d570c78a8, 0x673a1032373bfc30
        .quad   0x31cff3ae97401a88, 0x5046d3e8d21f2ccc, 0x55f017a0cf2a46bb
        .quad   0xa296fa3f0dbd30f6, 0xb1ebd3a636349280, 0x8aab7d4ff69197f4
        .quad   0xfdebf0fefec4fcb4, 0x86f5fb1e381ecfc6, 0x9387fdd9bea5e96c
        .quad   0xd5971beb315ef20b, 0x5e678c8f071223e3, 0x9c0b49ea12001ac0
        .quad   0x0baac3c6f76211e0, 0x358a1be413cda290, 0xffecb8a358ef3ab9
        .quad   0x5a32a307ea4b70b5, 0xcb542a020de514a5, 0x974c776424436a66
        .quad   0xa3e26e049950cae9, 0xbf20969d2bcfaeff, 0xa5bcd1bee1d3b411
        .quad   0xc3d56c3e76b72c71, 0x56bbd3ad5d96d33a, 0xf763188bfbb4db95
        .quad   0x5032ddbfd61709de, 0xc119d3e307bbbaf3, 0x8ea9849bab9b0fbb
        .quad   0xdb43d543562b907c, 0x3c17f42e0604af83, 0x58ba5faed1613035
        .quad   0x06a9e27c20876c2d, 0xb3949f23932b1b60, 0x2541d71f74f0ca81
        .quad   0xe442ecd93cc4eaac, 0x2427bf88c26a89f6, 0x19169e29d5a092b7
        .quad   0xe9b7173fa2eeec7e, 0xcc4f8e9069f1045f, 0xd8d5430d5d688306
        .quad   0xb5136db1145406c2, 0x36c2c0369d8b377e, 0x5077c6b33e2b45d1
        .quad   0x95b7e137b8538557, 0x25d75275d353a874, 0xbc8ed104e015aa72
        .quad   0x66eff7aad46b2388, 0x05c3d1943f777487, 0x76372b458ba09b34
        .quad   0x09fa4ca7af8879c2, 0x3bd6a453ff6d4460, 0x415e34b7172a4bfe
        .quad   0x2dd347be39d1844d, 0xa0caf6951ca530ca, 0x00f0ea36e3ea2542
        .quad   0xb15fed90ceaeaeba, 0x4a721e7667921b53, 0xbaaaddaf1388f6bf
        .quad   0x2e3c2ff78f676441, 0x3d028b32c8807ff2, 0xec3695c6eb724d7d
        .quad   0xb747881c9899d353, 0x1df29268062c835d, 0x70fd6e1166d6f624
        .quad   0x9e1ebf416a5a4efd, 0x27ea2ce88a08395d, 0x5fee88f684f5c13d
        .quad   0x01b1464b40829964, 0x8865b1aefd21a0a1, 0x6e68e4e04af11ffa
        .quad   0xa2e2104c51884b16, 0x81125432e8cad503, 0x65b5c84cf5cde250
        .quad   0x137f9d04ee481d75, 0x3f01b045cf7525ee, 0x7e7d8843d8f36008
        .quad   0x376c5dcc94e31207, 0xb41d6b03255bd235, 0xfbb39c1afd619383
        .quad   0x6dcd5ba667bfe562, 0x68eb9d44e3e12eed, 0x6d60bb68590113e6
        .quad   0x10fb4261b775e0f8, 0xae9ea3e8b2d02f57, 0xce1edf53511bb7ed
        .quad   0x86870b87d7160a47, 0x86f9a59f2f160a1d, 0x32b3e0830c271ab5
        .quad   0x9ad2ef3ed30b1ff4, 0x01ee786203eb8f3f, 0xb45ba33e7488d5b1
        .quad   0x1365027279a8b16c, 0xe3c2e18e95940cf1, 0xae6e5d28fca38d5a
        .quad   0x48704d0cba6be1cf, 0x9df4f38a541b544f, 0x35025309b55c2d66
        .quad   0x7a80819278773a14, 0x510246324d9f3c49, 0x2ffb06c92bd628f7
        .quad   0x261e8733e0949c60, 0xbd3ddf73716b5c78, 0xfe31c802d03f2266
        .quad   0x73a8b90d18dd7966, 0xb49a5e5b3961d57c, 0x1c62d44e07e9780a
        .quad   0xbe99a90c06733c92, 0x8a75cfcba69b4164, 0x5887ef2900f45330
        .quad   0x3acbf70f2896c95e, 0x26e3b9fdfd2ffdc8, 0x085a2836807bd8e0
        .quad   0xd44f4fdf08e0f50a, 0x92b53b3d4bbf855e, 0xc5674fc280a77d74
        .quad   0xd1ea86a22b6c133f, 0xa3f43f5d19f5dc74, 0x76a66fb15b4f69aa
        .quad   0xefdba7b637cfa2ab, 0x0d1a5b9b910b8f6e, 0xb412a632f3dca6da
        .quad   0xa4ed819bd13545b7, 0x24b1fd6c01f350af, 0x8384a3745e152d15
        .quad   0x94691da101f047fc, 0xac47d41620b2c5e6, 0x5f1f1e335bdd79ca
        .quad   0x9bbb708444507418, 0x4ef6bf97665e691b, 0x742fd5489c641091
        .quad   0x67eac7430ea7d323, 0x5495ff393db469d9, 0xa0c8ad2fffbb2c79
        .quad   0x586e4ce5612810c5, 0xdcbd7d27dc07c178, 0x4d8750de3584f5ce
        .quad   0x51d998b54cb99e94, 0xc3be38a2c9eeefe5, 0x1ad96c4eb0d3cddf
        .quad   0x3acad1c94f5d4250, 0xb73e0d1d12ee094b, 0xfd388f0ff355f96e
        .quad   0xc350611a77cb2eb6, 0xdcd2cc1e88014761, 0x3f4f4e397c6f86bd
        .quad   0x781370d5e2187cee, 0x2541b62c297e3539, 0xea9ae0e5450296a3
        .quad   0x93c7b249040d827f, 0x4f25ed61e022c4e6, 0x1277f7c45a2fc3c9
        .quad   0xd40677ecdd354bfd, 0xedebf4f8e816a051, 0x985dc8d3b0dc2872
        .quad   0xb08fb39ab32a37ed, 0xd1b92059f5d89d2b, 0xad00744f4fd5e85d
        .quad   0x620998c05bc5eb37, 0x1dabff410efc4672, 0xb4d9ce83aaabb9d5
        .quad   0xd03a2746060bb867, 0x43a477d784df6b43, 0x5677fcb1071967d4
        .quad   0x83845dd4e41f918d, 0xd77709ad83ee4956, 0x60c5e66acf1cd05d
        .quad   0xec56f18668d02e74, 0x2602c89a07e31abf, 0xae2cd035ea03d05b
        .quad   0x0b6e8ceac5d2efd0, 0x0b7090c56376d2b7, 0x02812d2fdfaec0b6
        .quad   0xaa75360d9d5a2ee7, 0x0eb5198ac7cc9520, 0xde81a01ebe502138
        .quad   0x207900761ad472ab, 0xe7febbc49d85a5ad, 0xe5042500898c65c2
        .quad   0x15cdc8d12649ce5a, 0x0ddd743e17ca3a1b, 0xcdee8c9a5ee56032
        .quad   0x2f52b70a91b12d7d, 0x287b26b7655db1f4, 0x9d8661d69a1ceb56
        .quad   0x2ec1a45d4d282592, 0x00f54333b1293980, 0xdb6f8ec901afbe11
        .quad   0xf66c320788cf6301, 0x3b7be72809faf63f, 0x4af6401d821381a3
        .quad   0x862762c0193c62ce, 0x8e59f7d34445108e, 0xf28644260b162bf0
        .quad   0x37e6e1dffd05c608, 0xf720fcb0ba45c1b7, 0x15ee830906f75c80
        .quad   0x601ee6bacb0d9ba4, 0xa00aae0bcf4da60c, 0x272cfa10f6d36cdd
        .quad   0x72097d8a2139a12b, 0xef249b6abf86ccd9, 0xc49a610f52d04d28
        .quad   0x8ae0f948cf3d05fe, 0x7e1d4ccb17d0e4e8, 0x3b7a478c29122a01
        .quad   0x4e1d8cc825ff5dee, 0x0140058619649cc7, 0xe32e84e2df04ed3b
        .quad   0x2ae05f2824501ffc, 0x738e4fb2e57226c2, 0xf5dc5dd7be27ffa3
        .quad   0x31af6220270ee221, 0x4d3af6ccda068843, 0xa0c6fcb7dc148162
        .quad   0xe595da215fcf2c2d, 0x7c4616dfab7fb209, 0x5b47f104cfd4077a
        .quad   0x1479d54631e1f742, 0x19b3d95890c0f8cd, 0x3807b67bbef366be
        .quad   0xf92fb0c12014322a, 0xb19c36a898bfe249, 0xf9d45f800340a553
        .quad   0xa8dcd64116d99afd, 0x8a60f0a314f4c2a9, 0x70fd1b934dc0a79f
        .quad   0x09c87f78c26893fd, 0x7dcd60d00fc70120, 0x7163b914cf45550c
        .quad   0x5c0d590a02a70800, 0x0491c08774699f95, 0x61878fb4fb4bfe42
        .quad   0x9d309a2d78dc3d90, 0x75bfefe469fc9b7d, 0xc4764b2fe38f360a
        .quad   0x99a2aeb3e15ed60e, 0x4415dd53126feb61, 0xde22343caa1163d4
        .quad   0x40b5bce5c8d3c275, 0x5238908f1b4c9eab, 0x92ee5edc7a8e1788
        .quad   0x5775b8e4757a72c9, 0xbd52e97be31f5347, 0x18c9ca07a3339baf
        .quad   0x80061fcf2a63dd54, 0x1a2b1abebb150057, 0x2c4b2ed49eac787d
        .quad   0xde5e279cde81f4b4, 0x36de681402bc3381, 0x15553906fadbe6c7
        .quad   0xf4567972d36ad91d, 0xc89ec02c43db4b81, 0xcc38cbc08384d6fa
        .quad   0x1525971a41061b4e, 0x9669bf96b57745fc, 0xbb22f87591576a1f
        .quad   0x3bf825573c301cf7, 0xb0b61ea9d9b112ba, 0x602ff0667ecd0407
        .quad   0x4befd4e4bbdcaaea, 0x670b4515f6c86d26, 0x0aecd1177a31d435
        .quad   0x0f6fd584bb19ca32, 0xed330ad3a9bbdb2c, 0x60ca2a2780eb9568
        .quad   0xf38ca5b80dc8755f, 0x58a0e1a7ee51c49a, 0x7c8a2e8e0b39977c
        .quad   0x8b2945e89a737dee, 0x9d381442ab37b918, 0x5569a4c70bdec049
        .quad   0x7afaa66f7e44544f, 0x4127a6a6ebeb409c, 0xc17410a4097e2afe
        .quad   0x1f328f7f0fbdb045, 0x2a33536f5cfcf61b, 0x3a07dfa284a9d9ac
        .quad   0x335063307ce26add, 0xe5f4b31fd72bb240, 0x78b43cb07e6a9d30
        .quad   0x0377f01916bb4fa5, 0x8a9674692d78438b, 0x853c18c408b8a7fb
        .quad   0x019b2aac06c5d5f7, 0x0149c185bab9add6, 0x9e3817790818d277
        .quad   0x53a216901973e495, 0x9b77453e3e7e386b, 0xd2764bc0b688477b
        .quad   0xb9631c1649ea6fe6, 0x177f63dfe30e8eb0, 0x3bd8ae50e2289b75
        .quad   0xa1a08411729e6a2b, 0x56cd48e8c7370ba0, 0xeae93e0febb97078
        .quad   0x00aa074a9e7aa107, 0x43c79df762f1e4ef, 0x6ac784c0a86518f5
        .quad   0x35ed4e7cbd4c9bf5, 0x445d064174a5ec26, 0x6158625e6d6fb486
        .quad   0xc6b679aa2718cb90, 0xcb51668199670dd2, 0x45c95c67fb8872f3
        .quad   0x2e6b74a24c14eff7, 0xab8e35641dabb936, 0xf549179cfdaf5808
        .quad   0x5eaa3cb56bd527b3, 0xe87c1a810b11c88b, 0xd9429d0c40ed1457
        .quad   0xf3eaa75c8e3349f4, 0xac3643b95c49af8e, 0xe413b624853af991
        .quad   0xe1a22583b9c8ef9f, 0x860c4e4866f3dc2a, 0x9fc1136138e178be
        .quad   0x35bcb355b5d893c2, 0x327e2be7d762fd17, 0x6be81756ecf92290
        .quad   0xc36e80037e33886c, 0x7aa4718d99fe4e6e, 0x73e14535cd275d97
        .quad   0xee0b3f22d0061ff2, 0x0f212a9f98ee15fd, 0x558b0f7daa51976c
        .quad   0x20bed91dc672eedb, 0x09862404ab5a8b6d, 0xd081cf74c308d305
        .quad   0x2ed9ebd23d1752a9, 0x221f3487341febe2, 0x719ad0cfcc793cc3
        .quad   0xcd4a08a338ef4b30, 0x17dd89ec66cf4fe1, 0x937e5b871f8eb5cc
        .quad   0xb1fc1a9bbc23c1dc, 0x835aca9f16d7b34e, 0x59069bfc4901dbde
        .quad   0xb1afdf172c6ff58d, 0x22de78ae7478da0f, 0xe5ea56cb957d553a
        .quad   0xc5e9f752efe57db5, 0xff3c9bd5e21bb456, 0x006e3561bd807113
        .quad   0x0eecfe8194934442, 0x3611cefc46b1fdfb, 0xb4fc37f8548c3607
        .quad   0x3ca5611dfeb79c12, 0x2d6e0f2a04a39230, 0x97eba6444bdfac68
        .quad   0x6ecff167cf4ab6f4, 0x23c7c136b57d4a10, 0xb0e94d0c961efad5
        .quad   0xa95ac28e717695b6, 0x3a7a913cc9cb5892, 0xc75abf922ba200ac
        .quad   0xa7c8d4e5d65e84f5, 0xda94b5c570b172f0, 0x88c5fe3d077b9153
        .quad   0x5b4ac09b2bc65334, 0x7106b758ff93b6d0, 0x0407fec8daf93353
        .quad   0x283db10a52c3637d, 0x840d6b253fa5f5b7, 0x331fd60e4132c4be
        .quad   0x42780194d160b8f7, 0x3ece55868de7e85b, 0x788c7a85dc87ca19
        .quad   0x2c3844adee9638f1, 0xea7d01729bedb813, 0x6ae8694e88e853d1
        .quad   0x61d664a5d830ff38, 0x724b89588b28d591, 0x6e53aefd50ee583f
        .quad   0xe28c9ff2570c95a4, 0x24e6308d70bb06e4, 0x02bfa5acf8eca32e
        .quad   0x532fd3189d866a9a, 0x011355dfe973efcc, 0x4feecc638c28c5d1
        .quad   0x4b641950338391a7, 0x70afc0a8592e0f4f, 0xdf972b4a8bdab56d
        .quad   0x4c16dcfb980e261d, 0x74e820fe35b12e08, 0xac8a56dd9fbe3a5b
        .quad   0x5b3e094e69722c6a, 0x823abc959d98cc8b, 0x1944b3caac7a5104
        .quad   0xc127a4211dc1ffe5, 0xa27cd56abf2d1758, 0x19153038e1a57d40
        .quad   0x33eb39e25d9dca44, 0x9f4744ee2796847f, 0xd55f88ca481f4c76
        .quad   0xf22ae0a905f2803a, 0x1a8164bfbd2e2a93, 0xe1c036311aed50b3
        .quad   0xbca024bdf78a0579, 0xaebfe19d9fa81aa8, 0x8f53f5b20df4cbdb
        .quad   0x6dafb546ab5b9fc0, 0x39871e0dde85882c, 0x593f6197959f942e
        .quad   0x41b785d2efa4065c, 0xf01cbb079a74554c, 0xf7fd4396492cb24a
        .quad   0xaa58e7b62ff0a59b, 0xeae5821863a5f4c0, 0xc4b122e74961bd7c
        .quad   0xbc61062d2af6d7c7, 0x1b9e6f194134ad42, 0xfb2d0e65043c8034
        .quad   0x3fbf5df97e8364ee, 0x370590564bff8489, 0x648683914c7298ad
        .quad   0xa4afcd09d7a58a28, 0x7c4fd888eb92a9e4, 0x6afb5f67b7cb3a9b
        .quad   0xcb5d63e5585d35d5, 0x72426ed70ff149f3, 0x9cf51748fa33ce1c
        .quad   0x71ef180092d30c0c, 0xf3cdd4c1d2871f52, 0x1ce0a7f7a7640cd7
        .quad   0x4618228197ee7934, 0xbcb66c27bb9b4724, 0xe1f70d141df107dc
        .quad   0xe098bff869231fcb, 0x64a9ff14d6f8f637, 0xc68e73ad1f9aed1f
        .quad   0x08ebcd5131d7297d, 0x42ec8e2b01bde6b4, 0x84b2da9a15634746
        .quad   0xdcde9a4ac114816e, 0x854bf46b23809f10, 0x84d847fc99f298ea
        .quad   0x6c84990033e6b13a, 0x051234c8e7201c36, 0x02f1468cc2c5c70b
        .quad   0x67f21fc28ff4d698, 0x9eb35bd794fa930a, 0x61dad6294dc8f4b6
        .quad   0x3802a4a237eff63b, 0x3334185e0682c0ea, 0x919d61d14943823b
        .quad   0xb6bcab7ce59a5938, 0x95561158bfc46573, 0x66fb829f67fe8bc7
        .quad   0xf7af311dfb0cbd47, 0xf47dfd4ffcf6eae9, 0xb368185f97bdb49b
        .quad   0x91ce591aeac779fc, 0xf56804981b5221dc, 0x576dffe7c2e10b35
        .quad   0x44f26779c5d03360, 0xaab37105d841eb5f, 0xfd5b600cda27a0ea
        .quad   0xb4c3465900bd26c8, 0xcca57089e5f6a4ca, 0xbb93f0c5cbab7202
        .quad   0x634876798cdea679, 0x1df4478efbb49c93, 0xf3b811dce51412a9
        .quad   0x3fca67b7380d2c48, 0xc4de6126356fa2ff, 0x522db78ad3f00422
        .quad   0x105124fb571d2ac0, 0xc7196e6962387f6f, 0x38b1ac268e4f0226
        .quad   0xad7b4a4efb0bc296, 0x07084cd6e56a42ac, 0x6f4ac709431a5cec
        .quad   0x9680e05c6ceb8fd4, 0xc1430ab04277cef0, 0xc96a98e07ceb643d
        .quad   0xba72f4bd31a19bfe, 0x218de739aa19e28c, 0xe9c04f07f78171bd
        .quad   0x96a729731d8284ae, 0xf96e228003092624, 0x98acc513889aac67
        .quad   0xa90d51d231e93a02, 0xb837f8b17a8a5f3e, 0xfa7f07f824c54f0d
        .quad   0x8a37cff4241964db, 0x4c86287bd7cd4a1d, 0xf0c0c697fbfb8c4c
        .quad   0x916d3dd2effd2f87, 0xb206511a6b455bed, 0xad6841590ae8ef47
        .quad   0x28fa7a6785f648e0, 0x75c64a9c508ae12a, 0x06e0de558c9d9f4e
        .quad   0x3b46079af7410d3d, 0x5520c21203db384a, 0xf86db27703be52d9
        .quad   0x34ef3a1b1de9063d, 0x0bc0bdeca2d95041, 0x20fc47c7b7e9914d
        .quad   0xb7e6345602058126, 0x15c472b9d1a932a5, 0x03eee32682bd9f61
        .quad   0x289aeace01345c77, 0x751a2f0d5d1a15a6, 0x79b003ed68227c26
        .quad   0xb23eea98bc047cef, 0xea259b762a9a85bf, 0x0eba6b505a8dc6f7
        .quad   0xe293d5b8b4a9e3c2, 0xae3b00af8828943e, 0xafec242d9a78a463
        .quad   0xf777869eec613e79, 0x554b3ef02fcfa073, 0x3430383ee7f064dc
        .quad   0x68f6b7f32c16738f, 0xd61f2dc0ea28214e, 0x7825ec1786b39092
        .quad   0xc2a2f5992986bdec, 0x7d2b97f723f55a16, 0x7758d11c0ccba188
        .quad   0x31819869a71afbba, 0x47ce72659b166ca2, 0xe8f47e98109a4324
        .quad   0x2e2905f3546ae423, 0x9f0800dc24ec2b51, 0xdb475ce080271a4a
        .quad   0xac7c3801249f1dce, 0xf70f7b09c16ace2e, 0xef2c239bd83ef42a
        .quad   0xcdfacad9b5066bd8, 0xd07e40b4c2670fa4, 0xcad01b76a5ec3846
        .quad   0xbdc01c3ef7ce7183, 0x4c4c4dd8657c8df4, 0xa1c7073bd5ade1d7
        .quad   0x326f2188619b92ec, 0x5df72e748e7e0ccb, 0xef42e8586c9034fa
        .quad   0xaa5dd02532f48eac, 0xfdcfcd66f8a2aade, 0x14c813af57add005
        .quad   0x32a9761756b888c8, 0xce70236a13ae5d1d, 0x97e582949264ae09
        .quad   0x70e886d2d37d6951, 0x02a792d8e9fa9602, 0x699d10e61442dc6b
        .quad   0x31c01e2e6757af17, 0x7b806266a04a94d0, 0xe631e551f5296315
        .quad   0x8caed26280b30f8b, 0x2f86bb53b6ec2e38, 0xcc6ab1e0d501c3a7
        .quad   0x1a59b46da64f2d37, 0x17bd222be9b02595, 0x73d36ad46eacbff6
        .quad   0x27520b0e1bb97978, 0xfc7105ffc3af1d3f, 0x7ca0ed47877001e3
        .quad   0x2b0fe668c5c5d2a7, 0x0465b57ceeffa00a, 0x381a34074e92431b
        .quad   0x19093daedb7f587b, 0x137560d6555723ca, 0x7cc71bfb43785d8b
        .quad   0x8ff009e85194cab0, 0x7dc70720b1a39813, 0xb0d32e40c0c63c14
        .quad   0xa4e1e81b673a3507, 0xf1b074b23cb2ab63, 0x0817ab8b9ac8bcce
        .quad   0x30cc9b3b056a8c16, 0x5d2ad64d611c07b5, 0x42f7978e1b8d705f
        .quad   0xffc07e90d30bc180, 0x34fec116d9be078d, 0x4cd2f061161814e0
        .quad   0xd57d8744133785fe, 0x1b2312223e976f6c, 0x19f4144d91dbd7a8
        .quad   0xcab83d6d9fbd360f, 0xe68f7dafebe16e8d, 0x6dbfc871e58928c6
        .quad   0x6819c5aba20f6d43, 0xf9bc298dcda36a11, 0xe174fad630ed2dc1
        .quad   0x7ad12f78344573a7, 0xf303a9af3c309287, 0x936c5c7f4fb50bdd
        .quad   0x9e04fa4cb380584d, 0x4c4ab5e0516ae3dc, 0xe1ee1163cce89b48
        .quad   0xc44507747298f4ff, 0x57ed2d18e2fd5bba, 0x0a3e28946bc7dc9d
        .quad   0x2d1ea7cf38d06503, 0x253eb205c5413e80, 0x0a8b987a753aa406
        .quad   0x7eb196cca3debbfc, 0x4ead1e0dc604b641, 0x336db20b62a0b755
        .quad   0x52525c194a159fcf, 0x4d79238e59840eed, 0xe5923ab55d000868
        .quad   0x3efcc220df9012a1, 0xaf776e1a3dd62f31, 0x1c7c9c9dfa5c6e66
        .quad   0x5f19bf45ba7886fe, 0xe48bb6e4494ac345, 0xb0c131029e4cad91
        .quad   0xa7218ac7089f7d9f, 0xf524edde01e9c1c4, 0xb4d2dca015f09236
        .quad   0xc3919871d0fcf059, 0xf43d7709deaa6d2c, 0x45ac978adfb5fc1f
        .quad   0x17c8e7e8de13bfeb, 0x6f0205c6d9a4cf4b, 0x84c0516ec279b21c
        .quad   0x6827a684b83d563e, 0x6ea0327694878773, 0xe2367a167ee978b5
        .quad   0xbaf2608cac1f4685, 0x99806fc47bc505a6, 0x7fd85d2beaf80602
        .quad   0x8506d6ba6a689d0f, 0x366474665822c74a, 0x95fd67c7f794c0a4
        .quad   0x2b1c0e5a613b6d98, 0xda581acd69eec09c, 0xf9a1a01c133bd7cb
        .quad   0xc1c0d88f19f790db, 0xfc0b0fde8222fec1, 0xac6a6f7742f95901
        .quad   0xa28fb678dc970928, 0x8591dd7022ed4741, 0xc3d93e7bfc720b0d
        .quad   0xd7c15bf992d3e866, 0x544f38ef2d33d019, 0x30502078c4a090c7
        .quad   0xf732e5e0cdae1117, 0x8440a0fb21eb3f3f, 0xc1bc818a640c4f57
        .quad   0xa792c4182100177c, 0xc21450ea260fe522, 0x87f2a04f92aeb899
        .quad   0xd4afebe895071fb8, 0x3df8c5451204b259, 0x9461029bbb8793f7
        .quad   0x2eb93d02c1af5f51, 0x2c095c5d78d69153, 0xe317d127bc571ddc
        .quad   0xab33eef175d43d66, 0x470dc0c4e2390197, 0x266c87e5d6cb8a3b
        .quad   0xce0ca8e5c2d1f7f5, 0x42082b03cace59f0, 0x6eabd0390e7db348
        .quad   0x18271798acfca02b, 0x84d921ecb8557e59, 0x7434eca42efdfd94
        .quad   0x25532f75eef13e4d, 0x90bfab2303ae48b3, 0xc0393b99a6473d7b
        .quad   0x6af1c919fd05f6b8, 0x3d3fbd98fcc6a651, 0x896b31eb25150ccc
        .quad   0xe8162fe054cc7d10, 0x48bbb943dbc565a2, 0x21ab4f496e4b2cd4
        .quad   0x9ca9c90633c69081, 0xb41f01a070cc3424, 0x28752cff89291183
        .quad   0xdebb20b73d78dbec, 0x218c5ed27daec1ae, 0x79301c496bee5438
        .quad   0xcb106758b36405a8, 0x0897b3b83c70b69b, 0xdb430c4633b581b5
        .quad   0xa04a223b15a3851b, 0x71d81d56ce1d6a22, 0xe072e9eb72ea472c
        .quad   0xae4ef094674f94cf, 0x80b2f800f33d4ef7, 0x7208987c702292f8
        .quad   0x01e93cd242896627, 0x1c57b346d2743c8d, 0x5a047fd710787c91
        .quad   0xfe9f826ce6ac6b3c, 0x99df4b2f5aab591c, 0x486edbfc853eb05a
        .quad   0x060573b5bbe5016c, 0x0de4d6bb2c0d2d5c, 0x81496bdc9094108f
        .quad   0xe9206e1239b759fb, 0x59446e968ea1001b, 0x6959b8816c4a24d3
        .quad   0xa6d552e7b155a672, 0x494b7109d9282d26, 0x4d73cb3a5732126f
        .quad   0xd77eda777d2b16e4, 0x4da7d473fee3dcb6, 0x3934a21d9c6e4ad7
        .quad   0x2734b79815a6975e, 0x698b189a58407043, 0xbacf5a7e9b7c0a7a
        .quad   0x6d3d90519c56a589, 0x9f554e357c0d9b98, 0xf266c047e71f8918
        .quad   0xc6f18ede245602a9, 0x428dc1f964050ae0, 0xe234443984745b44
        .quad   0x2ffcea049866f7a4, 0x9733420145a346cf, 0x134c2e69d8a5f22e
        .quad   0xbfcdd9832d595fe4, 0xc882674372d4a6ab, 0x1d0e2298d338d40b
        .quad   0xcdb36cf6035bbf84, 0x16ba80acd5f68336, 0x092efe703136f892
        .quad   0x0a3972ec6814785b, 0x41d169747480da0b, 0x6790b4f45985cf04
        .quad   0x2a886260b24e9530, 0xf3b5ce15e06a7d22, 0x524f775bad4c46e9
        .quad   0xb11644dab52ebe48, 0x7b996450a07b3a57, 0x9fabb7c4ee3d9d17
        .quad   0x18bd125b90b50ca7, 0x122ffff3956d0dfc, 0x79087df5329d59df
        .quad   0x4169b0c25894b82e, 0x3ba6367ba33b2c97, 0x6b011f2b732d2829
        .quad   0xffcd39de24b8f3b9, 0x432bc7905f0f5c28, 0xd213322669a0a94d
        .quad   0xa428db170b0ecd3a, 0x7d31a6726fa58e4e, 0xd1b5be865bee1a42
        .quad   0x12a31ff8d09e7cff, 0x523fda59ebf9b177, 0x012d1d0ad516bfe6
        .quad   0x88476f166f597420, 0x7c52e0e4d0e12ae2, 0x0136d0274b6a6ea5
        .quad   0xbd2b2ca91bde8a00, 0x211837795cbb44c6, 0x575b301908b0fe75
        .quad   0xbbf20180cba9cff6, 0x6b78036571e18da1, 0xef08741af7fbbe5b
        .quad   0xdee4e5bac555b601, 0xb3817e4a76ba3e31, 0xf7f3968d243b8586
        .quad   0xa6bb78cdd07fbec1, 0x2cdf9966a564613a, 0x9dc1f87a639570a3
        .quad   0xaff60cf5393bb312, 0x0ba536e692795981, 0x3aa4e1cc64e6a12b
        .quad   0x4022b2e709694934, 0x09b5bbf388495e7f, 0xaa5f9887fc524829
        .quad   0x3d3bb84e85ba4eea, 0x64a815e82be28908, 0x13891544c32bd681
        .quad   0x358cb31910c186a3, 0x8d64e2e3a93d2223, 0xc2c1d71874ab7f10
        .quad   0x4f756e025ad90928, 0xe0e5e3f474a0e35e, 0x6af7d43259d9d1c3
        .quad   0xe21b259f1ff60feb, 0xba3dfcaa4d7bd19a, 0xd689b062b7446d40
        .quad   0x2198b1d786642c70, 0x3a00b38f905f3a39, 0x50ac3d61118ba2b4
        .quad   0x48ca6f70d5fa23cf, 0x9ca13653ebe83300, 0xff46a67e4aa8385f
        .quad   0x835b2432c9820a4d, 0x3cd675be0b1a1da8, 0x72d169e88b205a49
        .quad   0x2de005f36a3e14bc, 0x054e1dea7e5f7afa, 0xab9c1c9fcebd3edf
        .quad   0x65fd2885653af52e, 0xc54d0a42d08c77c4, 0x7cf27506b160ca7c
        .quad   0x25f289b63e666aed, 0x337261670c8616e8, 0x3b7489b85f8aaa6b
        .quad   0xc67d59b17232613a, 0x4009ea68e2a1e289, 0x8ac2bab0842cdca2
        .quad   0xf875af18664d5b85, 0x58eea4c116514274, 0xab0efa32a255cd74
        .quad   0x3a335f9b778fb304, 0xc624233be1c292cc, 0x74e1b809c8512f48
        .quad   0x7980e7c1df145624, 0x3c7cc4376e3dc69a, 0xe24d368672234f5b
        .quad   0xade3960c8b0668f9, 0x992a18f60a9ecdc9, 0x6c8564a294d9f22b
        .quad   0x719d00370e4fc6b0, 0x196da9f3078e14ff, 0x157d5f209a577752
        .quad   0xd96d4c5fa0259659, 0x1c304e6384768fe7, 0xdb9a88eba22cd38f
        .quad   0x142228a4ec755db2, 0x66527c5a7e22d6a8, 0x3a4f8ef5ad6bf3e4
        .quad   0x4bd4abca04b34e62, 0xaa44c5381b131ee5, 0x1a46f2fc5c0bada0
        .quad   0x5b3e77e2c95b1373, 0xb1926da0a0887672, 0xeb48d595db378156
        .quad   0x0add7aab0689ee61, 0x1f391f4e7f2c25b5, 0x7b3cd20e95d1eedf
        .quad   0xc76a25961294c1e9, 0xfd84b7130369e731, 0x48bf039b75283106
        .quad   0x9ddcbd43aae1cea6, 0x65f3eafb83225aa7, 0xacfc54fcd6853bcb
        .quad   0x7d310bc02c7d36cd, 0xf693f468436aa395, 0xa75bc4fe0b8d6116
        .quad   0xe3141931e9694f1a, 0x27ca7c57f9007e1d, 0x2750ef8fc1df10e6
        .quad   0x9f37cce79ffd3256, 0x293fb5023b0b3cea, 0xf87313cb6780833e
        .quad   0x577b6abc77468e70, 0x24a6c1f6d42ee953, 0xbb24e0890028f973
        .quad   0x636edc6dbbc9c0bf, 0x3c6bf57cefd89295, 0x654799cc0ca09ed3
        .quad   0x4bb35202bf37aa15, 0x191240b063dc02a4, 0xfb7b3133b65ad5da
        .quad   0xc9972060299d4d06, 0x3d90604aa4916f5e, 0xd4c75eddefd2d1c0
        .quad   0x0303726dcb587cf9, 0x9c44c0bf7771facd, 0xcf3709fabfd060d6
        .quad   0xcd22e7cb38ee6ad0, 0x3d2f6c321e19117f, 0x323e7049f17c029f
        .quad   0x085aab6b234dac94, 0x9a0fdb55c153fe76, 0x720ec16aaa90de2b
        .quad   0xddec03510f33f459, 0x6633e6af41c4fd4f, 0x2083c0c8921ed388
        .quad   0x040eadc61fef7f11, 0xf78d0dec3a65b44e, 0x79f6e19fe33b1eba
        .quad   0xba61a728ae3608f3, 0xc2fc8893ba008662, 0x9f7b3d01a8b79045
        .quad   0x9632b0c65044cdf3, 0x63f60fa85db2d610, 0xf4c45c3da4c00842
        .quad   0xe8fb72e516ba8ecd, 0xd0055f10e98c2fe9, 0x3e7459ccd1f2969e
        .quad   0xe39e1dd6df9bf1d9, 0xbd0ceec8d9e03116, 0x285187b4ec0dc0b5
        .quad   0x04bd91a81873e33c, 0x84614dc43a2994c5, 0x0454f7d2a0a35ea0
        .quad   0xe5f32179934d77cc, 0x9bfcb818708f9de7, 0xf05d5bf53b7e31c8
        .quad   0x74d4148b56e26297, 0x5dc5f057c054b815, 0xaefcb44f9c22f789
        .quad   0x5aa64cb2f427d73e, 0x143ba5b29b2f49b3, 0xfb8ec9ed9e45ba55
        .quad   0xfb9cf681ac274417, 0xf86a1262d15118a6, 0x5f90a5f1284a45b2
        .quad   0x081adc918ae2c69e, 0x724b9b1ec9a54bed, 0x4c69faf5c42b97f7
        .quad   0xb18d8e7a3175b278, 0xc337b6b02b64157b, 0x0da8842ede245287
        .quad   0x92882c23e8d6d251, 0x3a26bb0e40f0dbbc, 0x0d690eadead1391d
        .quad   0xe35cb0d7da3c7c64, 0xe0667e0afc8a9ac6, 0x053bded602b44bd4
        .quad   0x36a2580c56838c35, 0x94f20e2eeed2d9d8, 0xeeca02761e0a67ec
        .quad   0xb252dffaf3ccf491, 0x8b009f38391c1252, 0x8b303fd3b3cd7243
        .quad   0x90243d36b5a50e3c, 0xce39786f6b6051ca, 0x523f2d513ec93026
        .quad   0x4e71c73c93a2f9db, 0xe064caf817b99cf2, 0x53932b17998ba9e0
        .quad   0x96b24e22709df220, 0xc7e2686c6f5f345d, 0x3779a6d666bbbf7d
        .quad   0x9c2392d2bc3bb816, 0x2c2efdd72c1c7529, 0xa8a8b40b7ca2a107
        .quad   0x68de2524e4c3ede1, 0x6d2943d8566d011d, 0xb4025ad8cb408488
        .quad   0x4916822ad9d3de5d, 0x7768860266f8536a, 0x1d1282be967ede45
        .quad   0x1ef6c30809777389, 0xc45ce6510ac7b9a0, 0xa57e3b6cc345e372
        .quad   0xd55874fd66af19a3, 0x8111a1886726f749, 0x01f824cf826d3fe4
        .quad   0x7a93b67dd086daef, 0xba63fc9db5510f55, 0x935cec0f00fcdaec
        .quad   0xb6062caff668c4c4, 0x565cb8111ec1d6b6, 0xf67ab1c6ee917604
        .quad   0xfcf45fa2e5704fde, 0x3d31e6cea82afc54, 0xb814d513eea56785
        .quad   0x25670f6e81c240f6, 0xd841dc6c528cf150, 0x5148c1eb7f5a7fee
        .quad   0x94263f4b7df6fc8d, 0x30bf0dea974db7cb, 0x574c31e7ca903157
        .quad   0x23f194564b6aadd1, 0x5b88d3bc66ec7a4d, 0x45e53966abfb7695
        .quad   0x53522a885bfed246, 0x4e3d296a2c703a44, 0xf9144d96a818fb04
        .quad   0xd125540f714280d7, 0xc32f55a344cb3938, 0xa37e658754550187
        .quad   0x0e011dc7879d616c, 0xad43581644221004, 0x4aeb63de527cb6a0
        .quad   0x1b99c9facb977393, 0x642d079676a7b5be, 0xd50e107297794165
        .quad   0xbd4c1bbaecf61b9b, 0x6314de5ec0bb3df4, 0xb3e652294332195a
        .quad   0xa6b2ba3c4a6afb7e, 0x8089d4339d7b80cf, 0x18900fff93115953
        .quad   0x88bb96b2eee78e51, 0x6fa48f13811bbeb1, 0xc629da2259f77ec3
        .quad   0x2208bf7c10bfa005, 0x3729716bba2fa97e, 0xa991190354d6e207
        .quad   0x479042b4c7b80307, 0x7de682a3951758e0, 0x69c7e108ddca7d6a
        .quad   0x8090c7ba12622c90, 0x8f0a3488a1f3215b, 0x46aa19597dd9e852
        .quad   0x5edd0f68fd0110b7, 0x46c623ade1a38347, 0x0d029acdd5a1ef2f
        .quad   0xda137a787e5f1ba6, 0xfc9da617150b6347, 0x7a0d1eb1782b5dc6
        .quad   0xdbdd0e108d96cc9a, 0x3077c6da1503a821, 0xa49449cd90151f19
        .quad   0xb6075f9b29dfd3e1, 0xba8d5a91ddf79809, 0x8b15548c83810c46
        .quad   0x7444788e3a80fe55, 0x46e8d710b2f20050, 0xb4d8cbd9599b1603
        .quad   0x0700b276969f9da4, 0xf8a32bb32547cbaf, 0x0de2b02085e1e684
        .quad   0xfefd5a3a6a95b1df, 0xd15d8f24443201a8, 0x78d77f1ec72ff736
        .quad   0x45eb904ea76daafa, 0x5b0a4852a13df7ac, 0x078681ff2f94dc56
        .quad   0x97bc2a039abd1eac, 0x9fa97827528be617, 0x281ddc1469110089
        .quad   0x991733b743b3cbe2, 0x5e9b2c90aa683eb2, 0xa0adf0157fa7e70a
        .quad   0x5023b45ea4b55563, 0x65a42c923339e8bd, 0xa3026d3692a927ea
        .quad   0x0109fb25ec204326, 0xefa8b99d29d12f24, 0x5c2cd6149aebb8a3
        .quad   0xe9c6d0d0790d1367, 0xd921da49d474de98, 0x4a70ffb69da8bde3
        .quad   0x0108992c5735fcb9, 0xfcd93d58cd550e04, 0xf4032f90d84e5820
        .quad   0x2ce6b1e9375a881e, 0xb353c3d5a805e27e, 0x4068e7e91b4e102b
        .quad   0x1dcb82a847fe74ad, 0x6c3405e878774d30, 0x2b925a8c1693946e
        .quad   0xe41a1bd1691a02b3, 0x72ba3796af28b495, 0x29055f9a374780a5
        .quad   0x52ed384fa9da78d7, 0xe1a559f3b23be8ba, 0x1ec040750cb6df9d
        .quad   0x17a6d625d5f2f556, 0xbe4fdf154f1f00b6, 0x4a68c9d3e1ed575d
        .quad   0x199a6c55afed79fd, 0xc6c9d6dfb0959fd8, 0x76d5d08ab03dd31a
        .quad   0x336fcb9ea3c45366, 0x2a6df15c52cb51e4, 0xff24fae71984a079
        .quad   0xfe29de4f08e65878, 0xb1419d33198966ad, 0x7a925816323e1f24
        .quad   0xa9c599d24666aa86, 0xa4b74ea63db40d8b, 0xab27e53236ff29fa
        .quad   0x6c690f9ff9f99c1e, 0x2d3f3f330e293e58, 0x02d0e362072e2810
        .quad   0x3e5d99b4e91e8b87, 0x20de58f36a78f9b4, 0x2e28f477d7b63f74
        .quad   0xebc6acb512b4fbc5, 0xcac7aad2d0d20daf, 0x9b112d42a3db86b1
        .quad   0x494b561495825bd3, 0x61bc5e580ab84fa4, 0x3a550c84a8da0800
        .quad   0x139b840598fae7c3, 0x6b6e66bad6a9a93e, 0x9cd21e149f229504
        .quad   0xa6cdb147ccf12883, 0xf227558313107645, 0x2a5cf21fc13f2d6c
        .quad   0xe6c4fba83c25db1d, 0x84d7108840f9d9d6, 0x6e35e68ea02cc802
        .quad   0x7518a64655443d0e, 0x14f06f3c1d45498e, 0x4b04efb44e5ef353
        .quad   0xcd54b7d9d1362bb2, 0x8c754c454383b210, 0xd9ee6d06ad274fe3
        .quad   0x8dc5a7f49ec77761, 0xf00da180e965c0ba, 0x56a99891c203d897
        .quad   0xe1227af80cd53750, 0x9f97988d6f644ba6, 0x1f781c9222a69b11
        .quad   0xbd3abeced902a2f6, 0xfdd65f2bc6ada033, 0x0f0476e674d41951
        .quad   0xdc3ba25c689e629c, 0xa1afdad6203c97f9, 0x05c91342dbd2d498
        .quad   0x8ca54389dc54dea5, 0x4c4add4f15ba3d5c, 0x255b0ed1fed1929d
        .quad   0x78e075a61dad22cb, 0xa85ec2e91002d946, 0x5dd7d3fa2ba483f0
        .quad   0x13847c1ca69d06a3, 0x56bbf7f851fbe873, 0x61922bbdacca919f
        .quad   0x2cef67f253ef246d, 0x2805cc9d101ef58b, 0xf83d1c6ac91a6cfd
        .quad   0xdb254a61ffd3d0ac, 0xbdddb69c4682fd9f, 0x906416a152a2fb03
        .quad   0x0af411beb70677f4, 0x3f111ffa6f9ed915, 0x40fad1a2ea015a92
        .quad   0x41f3c2dbd9d532bf, 0x494da3547c8eebc4, 0x53db2d134de505ef
        .quad   0xde4fc29e4e009ad5, 0x3b51a4bdb041ffdf, 0xc94edea29339c6f9
        .quad   0x410f2c1e4a550a26, 0xb3e8cfa4a87ed321, 0x02c3bafec9dee14c
        .quad   0xb3f0f79cf550b95b, 0xa7234c507c3e5e26, 0xbcc69d6cd3e87770
        .quad   0xcc33c8717681e7e7, 0x6fc1005e47320d94, 0xb8968f38da6e4561
        .quad   0x8c1e8ad238b57483, 0xb0ccd7bd21c6a6e1, 0xc94913d84d42f7ca
        .quad   0xde728432e29e1c3c, 0x9db07bb11d6f2153, 0x409ebc923485d36a
        .quad   0x9bbcd1e055b0195d, 0x16111284df5dbc88, 0x74bff0b7cf021684
        .quad   0xb24ff7b0ec164afa, 0xa4775a44319c5b08, 0x6b195b135b20e4fb
        .quad   0x6e1e12acbac8e35b, 0x77574d5540ea2947, 0xec36da495cf696d2
        .quad   0x32f085068ede756f, 0x9f2bd44b4f7fcd4f, 0xaa4471ede0274f73
        .quad   0xe3a48ca5f819bf5c, 0x10f215f8851d2df0, 0x73090d2a6a954f4b
        .quad   0xa74666df8762b22d, 0x70f3e3a5c6f54362, 0x4bd581d77bb0290f
        .quad   0x136dda37d18dcba7, 0x4b73a2dd01d89744, 0x2e15cd3295d2a0cd
        .quad   0x6497829790c4423f, 0xd2cab861b8a93297, 0x5bd94a6260588113
        .quad   0xf45422df9e67a158, 0x0b633f2a92ed4f0f, 0x763dab3cffdb805c
        .quad   0xa489eaa119b28cfa, 0x1378491c5445e983, 0x0addbe1ee7ca3607
        .quad   0xaf488e1aca878fdf, 0xbfa8c1940b3cec49, 0xc8f3a720c19845e8
        .quad   0x3cfdac3f24d438dd, 0x402f9ed5515b499c, 0x8ceaa2f66b778b90
        .quad   0x5390096c9d16e156, 0xff22001c0cf819dc, 0xd4e60b15312583c4
        .quad   0x440ce923f12fa5ca, 0x37b95c6e0617d046, 0x1f005a07fdf4e17c
        .quad   0x5b452cd6efbfabdb, 0xc824ee470a60cfb5, 0x345235d550c7ca9f
        .quad   0xe18b2db08b60c824, 0x3971aa68fff12293, 0x3dd1ccbfbad12ee7
        .quad   0xd911e83d9913e56d, 0x2090bb7b623b5cab, 0x22c9b4b9c002330b
        .quad   0xee572b014c04a348, 0x2c3912fa350256b4, 0x66d6708801f4e34d
        .quad   0xf321c7b5f9ce2776, 0xcda1b075aa273c33, 0x7f3d3b4626299718
        .quad   0x89eb2e7318450e1d, 0xa644afc11cc2fdc9, 0x962af365016271f5
        .quad   0x541314a25980c7fb, 0xab03fe0f0f90fa62, 0x09690bdd04d67ced
        .quad   0xcafeb5324ca4ef64, 0x72b977c12505bded, 0x3be56fd856d9c963
        .quad   0x6458a366c55a0b11, 0x8e1f8a2d1f2081be, 0xf61fb20c46cb9b22
        .quad   0xb422419575ec3eee, 0xbeffbcc64aff7af4, 0xf40e3aa3330a4013
        .quad   0x402505da0ec3c00e, 0x3942dc1d2d5ab098, 0x4c48701279305c0b
        .quad   0xad2c4fea56b80eb4, 0xa62105139048e96a, 0xfb8579c92a238506
        .quad   0x863ac9ac396547a0, 0x0ba904e9614f1c60, 0xc9a12bb9b38ecafd
        .quad   0xb676b8a710e77c42, 0x5c8ed577d19a5b44, 0x3b6a3ad7fe6ff48d
        .quad   0x360ee9234512c096, 0x2bc2576e48b3f8ef, 0xbe4de32b3d47321d
        .quad   0x75abbf92d101b731, 0x9ee44ab3463ec71c, 0x58f6e645ae68bd52
        .quad   0x17a93a23a407aaa3, 0x80da3d24b641c91c, 0x0d886960818a4d4c
        .quad   0x3ba1eb9738ef8c78, 0xc09514155cc7a6dd, 0xe0689e595b822f6f
        .quad   0xa01afa42f29ccb6a, 0x5ac7565e7668f7e9, 0x97326a5865c80049
        .quad   0xdcfb6dd51028f286, 0xfd80b3a8ba46b8b0, 0xd8a725e753a728a2
        .quad   0x3a45d0e62abc1c0c, 0x430592c4c2b8f47c, 0xdbc9501f07fb9b95
        .quad   0xe8051dbd7cf7c2fc, 0xbeeb3e68fdd98598, 0x054d2c5333e776dc
        .quad   0x91d14bbf6a19e14b, 0xfd2ea09eb69dd328, 0xfea64a820fd7f043
        .quad   0x45f268130d3a3559, 0x5356c97909f1b813, 0x5b4db2b14f1985c3
        .quad   0x906ca75fa5e32cab, 0x4ea437ee458433bd, 0xe05d95d5f8e5e78d
        .quad   0xf70d3bb13c9ca8e5, 0x9c2420ac363c9793, 0xc3bdac4c6efcac03
        .quad   0x411097b86d50a3cb, 0x47d00f6f1834e0a1, 0x1a15e9ade509c065
        .quad   0xe1c110a73a2ffc53, 0x4c8e84425fbffb4e, 0xfb10434bfd1f2bc1
        .quad   0x6670903d4ecc034b, 0xa065d82f476aea85, 0x83a11d746475fffb
        .quad   0x789368f9ce6f0ae9, 0xf4ba733fb5dd41c6, 0xbe5a6c97627c0e9d
        .quad   0x9a911f59d161cc78, 0xe9e9e4bc2241762e, 0x2cf26d1483f7f061
        .quad   0x643399fe843e8a20, 0xd64482a4631cb2e1, 0xdeb8db7dd7319506
        .quad   0x718ebc5e2f1426ec, 0x53c331035510b7e4, 0x7ce8225c4586719b
        .quad   0x5eddc86f0638f548, 0x90317d46cd0a3be5, 0x22cf1387edf1e993
        .quad   0x5b364547e468b49c, 0x337dead0cfc63955, 0xeec168e053ff230a
        .quad   0x5b9239192807c4b4, 0x3250226ef4bd4637, 0xbded29c7b58df138
        .quad   0x951a279946c67c49, 0x6d03c7973e1f0c7b, 0x1ccfc34045591bd2
        .quad   0x0dde3690f91f8ae5, 0x3055c896d07d29ff, 0x8c0c3161b1ef96ac
        .quad   0xad8c5f35814511b7, 0xdfbbd44a4f6d96f0, 0x2f597a99d5130595
        .quad   0xfbc4d3a2fac2348b, 0x10c43683ed60de0e, 0xa76a2fd3378522de
        .quad   0x7fc2b0ac6a2e30c1, 0x60fbbd6e8b7e82f5, 0xb99d1ed588531bfa
        .quad   0xfd4d9a3fc1fb7657, 0xd60beb2e065aa774, 0xbca592609ea1d4c5
        .quad   0xe48bb7d82bf58ac7, 0xf31c90cd86b54543, 0x281a64979ec8478a
        .quad   0x3feb588fb030964f, 0x697d766d1bdb55a2, 0x38b1ca9780ff2d65
        .quad   0x87fec3edf563f9e2, 0xbf65b337acd1f56a, 0xa121d8bf0d0b79ac
        .quad   0x85afaf6336e5031f, 0xd808b60c0f958156, 0x8c0d1dd68df8d9bc
        .quad   0x86aa4b7871b6e68a, 0x3795355abc6b0045, 0xce42ecb264c3c484
        .quad   0xe090bbaa9118b033, 0x6142cce564cfeadb, 0x922e2e3c286ecd2f
        .quad   0x5a4ffb9df7182777, 0x7e888fb50f0f4941, 0xc6b76412ed6e85cb
        .quad   0x11b4887989f8c704, 0x0e3d6d3d23824826, 0x782dab4642028542
        .quad   0x4592f11e09c2b5f4, 0x15e3d3cadecfef7d, 0x927f09bea5adb055
        .quad   0xe64b79915b0fedbc, 0x54b57ef115aa61ab, 0x3c7ee680c28c7bdf
        .quad   0x273adced2c21ca20, 0x7d0950f159a38117, 0xb435b5b4553581cb
        .quad   0x99438650b6b9a60c, 0xbb1cc507c55671b1, 0x1b4ae2ed15345a68
        .quad   0xad890043dd9fbf58, 0x9f9d4e443d198cf4, 0x7331129939d4fbac
        .quad   0xd830bb52aef2fbb9, 0x8d1e98d18741bdf1, 0x949703095a4edea5
        .quad   0x79b86eea078b5db1, 0x95b409efeb9faca1, 0x76ae2aa17fc661f7
        .quad   0x2a50f508f6413d5d, 0x6602920232eda033, 0x6496e8a23a03a842
        .quad   0xc0b52641ec823982, 0x783966271305d71f, 0x4985fbe53ff472ba
        .quad   0x1efb40c0fc7c7147, 0x61167fc0630a0ca3, 0xbb1cb6e0a50f806a
        .quad   0xb7c6694f7efc73c7, 0x74968bc18707259d, 0x81187f33721463a5
        .quad   0x8fc1afd375b6e4d7, 0x95d4448b43ede5ce, 0xf61280ccace0d8a3
        .quad   0xb3f4079dc343259a, 0xd1209ef44aafc2d7, 0xe6b44bb396e57bcf
        .quad   0x5b0d116cf3c45abf, 0xc8e81031b0d01e93, 0x5c8e166a5f1700c9
        .quad   0xb49e78b9320c5414, 0x2f14185f1f0316e5, 0x54e19aaab46a3978
        .quad   0xff75366cd7a51621, 0xf41891133476f2e5, 0x4bf890cb980defa3
        .quad   0x66d52baffdb81dac, 0x4ccdd8b88faffe5e, 0xf87a59025861c9d6
        .quad   0x2d724c7f27c50348, 0x41d0cf12804c227a, 0x5609ccb416d3dbc6
        .quad   0x849470070e94c16b, 0x823b50050337bf69, 0xe94c1b8938e4bfd3
        .quad   0xbbedacf5ed70ed50, 0xee2eab0b7cdb27b9, 0x6556f6250463d6ba
        .quad   0x1141e08d3c64a2b4, 0xca0bb60af764e793, 0x99ded2751cafe8ee
        .quad   0xe5fe2866a32490a6, 0x862630355fb10a74, 0x563fbdd399d86cec
        .quad   0x00348bf1d9d348a8, 0x6b73fffc899651fd, 0x51c51e3a7677089f
        .quad   0x8f68aa311ba21351, 0x801e61a513f8c76a, 0x0bbd034a025901c5
        .quad   0xbb8479cb6a218713, 0xf289d02a94dcec4a, 0xdbce9bc7b5c172c9
        .quad   0x77bde59cedc24447, 0xb9204fdfd6d2f85e, 0x48bcc55d7b00002b
        .quad   0x69f4bd97680b5eeb, 0xe03dd8aea409881d, 0x3fc3acc4b8abf42d
        .quad   0x02347ce6b2ed2a13, 0x8e1597cd18dc70e4, 0x0b43e92d42d3ee19
        .quad   0x84ce04a007b23456, 0x75e19193b71b4030, 0xa4facfdd70dca796
        .quad   0xe3bc61e475cc04cf, 0x897038b83b3b1a2f, 0x84daaebe20092ddd
        .quad   0x05ad7deccef3c919, 0xb608dfd6c17dd6e9, 0x0feaeaef78818bd2
        .quad   0x7f5ab2105a5a2adc, 0x540c0146b88765b5, 0x424ca5c61a3f402e
        .quad   0xb29b9fedeb874e84, 0x36a81790a19ef3ed, 0x91f4cd11cb282a37
        .quad   0x811129e3048d5c55, 0x3d7dac4afc485122, 0x481157ce40c80b88
        .quad   0x079ed5f251ee6235, 0x2ffb8c17d398b8f9, 0x2def65d36110ab21
        .quad   0xc4ab648d0424a5f3, 0x996baca25d813bbf, 0x1cdd124a592783b7
        .quad   0xa5a28fe3433f91e5, 0xebc53f092eed5ee3, 0xf95c2357c7ea68d0
        .quad   0x55ff8a17d808ee5f, 0x63c21e45fe2e1ce1, 0x06aa4e1b9c23ca8a
        .quad   0xd0d6486320ba5b5c, 0x6ccdd1439b4b0c80, 0x4d48c470ef3b08ab
        .quad   0x8e849cd500677e4b, 0x4d3d24208e171b7e, 0x0801a7ac8bfd261f
        .quad   0x3f51fdaa34fb83be, 0x56531f13a35b25d5, 0x262c9437dd69ed41
        .quad   0x4036e27e10058f27, 0x2f40dcb103b2835a, 0x9480a24fb89e8837
        .quad   0xd461c1e25f970fa6, 0x657565a2d56c3ce4, 0x7a31b2c5866f7af6
        .quad   0x7e9ff2796bf7583b, 0x3e930962be162ce1, 0xb7c6349157872def
        .quad   0x86b077a4d2139ac3, 0x0c3b769cc2117b0a, 0xc3d723b34cfa98b5
        .quad   0xa4de6d00c5978f5c, 0x9d16741d351ccc46, 0x0d77309c47aa08fc
        .quad   0xea902c88a8d7ad30, 0x2761b8e2f4dbf158, 0x17c84164997e0859
        .quad   0xc8cae604f0f4dae8, 0xd07ee7d8687ba4bb, 0xff460a3e28517491
        .quad   0xc6df517eb8eb07be, 0xec71860bec34be6a, 0xbcaeb7c97ec573c3
        .quad   0x353634e9696fa896, 0xe34d1d62768452d0, 0x8147932eddfe0b80
        .quad   0x9448afdf73b18307, 0x797e5e03b800ddf4, 0xc792b207e4b3aa9d
        .quad   0xc3f384ade53992a8, 0xc099cbb0b6928ba1, 0xf1ff6397a9d15078
        .quad   0x1b2c3d18b04d5e0e, 0x7523c5ab4f92fe4f, 0xe8c080b114e1f1e8
        .quad   0x8ecf812632417db8, 0x703c90f29487dd44, 0xbff7e8950027adf3
        .quad   0xc0ff5fda7384763c, 0x6f825715838546a9, 0xe994cd46c3a90765
        .quad   0x17b708675938bbdc, 0x4ba779ee698ff031, 0xb8464e123236ac69
        .quad   0xbb9f59ceb1ba6ab8, 0xccd9ab7773ef11c3, 0x4619adb0396798cd
        .quad   0x192fc6d2e12a12bd, 0x53939de4201e3dba, 0xe9c44cf68c98dde0
        .quad   0x0693e084fce25821, 0x2095e8a9ddbd01d2, 0x64feff8bc88cb739
        .quad   0xb5a9220af02201c1, 0x849a43ed6b9cdbd5, 0xf43d4a9a6202242a
        .quad   0xaa17c86324a8af2c, 0x96574ed9b47f411b, 0x19df0c413f368976
        .quad   0x59f3b848ddae48f2, 0x1790ad46c4fb3b32, 0xf1438612331af354
        .quad   0x4d5937b1ac19935a, 0x7b47919833794a34, 0x120c2433534ffa6e
        .quad   0x5fa0d7756c33b164, 0x59ae0a06c95b7861, 0x976aaaf266af8815
        .quad   0x0b0daa80185d17d6, 0x2285bb6936df3188, 0x81513a18aba4a237
        .quad   0xb2916f217f3c523f, 0x5f145375dcd9340a, 0xffa3bbbb3010eb1b
        .quad   0xe58cbb2a98c00778, 0x08aaf884a58fcb29, 0xb8b55cc1da6bf381
        .quad   0x909966e57b5f4a22, 0x4d10e09316e8f944, 0x4035f74ffa748bdc
        .quad   0xda8cccae932a0254, 0x8bcc056fd7fb8873, 0xa45be6beadd5f5df
        .quad   0xebf7a5cb751c6c12, 0xdb7043d74091888c, 0x2d967f10686f6f74
        .quad   0x235ef09b3fc227d3, 0x349341021eb43a03, 0x34d3cb8625f44ae0
        .quad   0x5ec5ca630bda5bd9, 0xa43b746db4813cd1, 0x8a8911c485abcfbe
        .quad   0x4137adef6315b550, 0x3d09939eade70969, 0xc8f39f7279c7eebc
        .quad   0x4970a949615b6b0d, 0x605d740a7362833c, 0x90c4ab8ec00807bc
        .quad   0x67439d842c5685bb, 0xffd9f991fb886542, 0xdf083df13aca2c8a
        .quad   0xd0f1351323742358, 0xb3d3a86721ea6744, 0x3582fa34541bff59
        .quad   0x02b3b72823f9ddfa, 0x229f5d8271a6dbab, 0x9b86f34a13e1a3c2
        .quad   0xafe0d7f5cdfb0dcb, 0x527284a98a7f66e5, 0x3978b91631cceeb1
        .quad   0x59ca8b8e35906d85, 0x77e22908048dfacc, 0x744636b28cd95248
        .quad   0x35b52d23f18a3d62, 0x5f120aa36a204410, 0xd50f0fa621245bae
        .quad   0xad95d029f3cfc145, 0x57ec3c24d1fbc492, 0x67f6832ae0ff9c40
        .quad   0x8e9efead7f7b5630, 0xfb717bdd10f31b2d, 0x3e5e9b5990885514
        .quad   0xa153b033e1a48109, 0x5b3ba3e16417a59f, 0x32062143f02f7946
        .quad   0x182b34257619bd34, 0x0971af03a24d7e89, 0x380260b854ccd451
        .quad   0x2a11f0086144ee47, 0xcc2b1acd89d67303, 0x0e86b3ab640cabe4
        .quad   0xdd1c919dec5c4bab, 0x51ec90bd24170ae1, 0x971ba62355631f87
        .quad   0x1356185aecc1afed, 0x7a4a40131c272c86, 0xc43a74797d1b4d8b
        .quad   0x7de7769c37bf63d3, 0x789ebabd8ad6e8e5, 0xbaa9d005ffa042e9
        .quad   0xec09299c03852b29, 0x40c5a24b733f2cf1, 0x788cd945a97cdb73
        .quad   0x0cf1f1fcd46070ed, 0x5a12bc3ba3db0c64, 0x826310b5b3a2333e
        .quad   0x58048208a58dddcb, 0x63212bede3bee247, 0xf2d32f94ed888021
        .quad   0xf872bcf98fca8724, 0xf6686a0b468cd0bc, 0x7777135070307149
        .quad   0x389ce71ade64def7, 0xc5339f5181e1bf49, 0x8994a320889bacb7
        .quad   0x29ad64d5d981bd22, 0xd3ac583fa5b825ef, 0xd3bf30b280caf060
        .quad   0x0a55c7697624ea5b, 0xf3378abb252202ad, 0x464ab7dff8ecad04
        .quad   0x38a3c35952b7e3d2, 0x344b143099824885, 0xd08f9523546fda18
        .quad   0x86d5ca118ad09aad, 0x1bc28a0b1e3a3350, 0x6c1fccc06b5bf3cb
        .quad   0x17e3bc4afaf12ad0, 0x7e7a22b9b52a8ed7, 0x932cce127a3cc36c
        .quad   0xca7135ac721e1096, 0x6d9e31c4c82a0bd9, 0x312fe120d5458789
        .quad   0x88cd0d7bb9776388, 0x22fe35716f193c5c, 0xaf8e9e2db3afa1d1
        .quad   0xb56898fff8d52f3f, 0x0ca04b05e115e554, 0x0d47b4587c8c426a
        .quad   0x9ca2ddb9f75a6a6c, 0x4942add469e5e6c0, 0x00bfcb209e42cc07
        .quad   0x13552b342f17046b, 0x76efd10074e87524, 0xeca78f8b2b02be06
        .quad   0x7706490b4d7f2624, 0xb78da2237a8bc1b6, 0xe12cad41a4d31087
        .quad   0xa96ceae5b1a24a50, 0xeb03616888375845, 0xe6633ad3f26c7838
        .quad   0x17e693c06c273ee8, 0x9fb1f8fb183478d4, 0x5970ac69f9185feb
        .quad   0x19ea39a3c5b76001, 0x57b4d2a5db1de6ec, 0x54e85ebf5eaa19e2
        .quad   0xa56d2890f1d441e1, 0x205140dfa159264b, 0x4ee2d17b088c9b0f
        .quad   0xee5d234711effaf2, 0x0a51398654a5e7c4, 0x82cae456ca0fc303
        .quad   0x534f434c8af1c100, 0xda5f7cb6ed14db3a, 0x1793d31bbfd8ab2f
        .quad   0xf463a36f91eac891, 0xeba2f20b1050bf9a, 0x5c5c3b6436ac4850
        .quad   0x2afb61526ce17c77, 0x206aa28b92df6857, 0x6f6c17fbbe60cb85
        .quad   0x64d0f1c68ad25837, 0xf1d24fef497a8f43, 0xcb61c81aeeb4649b
        .quad   0xde46f3d613f285a4, 0x5baff27e855c68e7, 0x70af6eda839ab7ec
        .quad   0x3cfdc1bb0c2a38e6, 0xea523aa77ce2d8cf, 0xbadb1fb491326064
        .quad   0x6a103dec965d259e, 0x532b65255cd7d073, 0xd9ffa1fd22d049c4
        .quad   0x24508f160f7df30f, 0x5d6fa30367bd09f6, 0xdffaa3fd34fa4ff7
        .quad   0xb1ba436f4a62a382, 0xe8b7393c9a5e8115, 0xf0578643ccd2c9ce
        .quad   0x32b07199490b795d, 0xcc8ec35344a939fc, 0x945bf442a1ee8089
        .quad   0x7a352b86ce2e0686, 0xcac4143f72d7eb7d, 0xff6375271e0f7f3e
        .quad   0x1b8d494cee906ef9, 0xf39633d913e3e2d6, 0x763b0cb43c708b68
        .quad   0x5c57b8764a328d76, 0xc78986172c44824b, 0xc5a9c6fc634f99f3
        .quad   0xfb7e2907546601db, 0x7a8314fca74ed34b, 0xb86942dfa07309b6
        .quad   0xdf031f657164bb5d, 0x657573eb707ce74d, 0x9a0497d756f7cc39
        .quad   0x849c5b7e8bde013c, 0x4c87d9369687218b, 0x2c75cf1ce7ad2689
        .quad   0x0afc6e2c2902c595, 0x76fe90b88db67a3c, 0xb0a7c5012a744a05
        .quad   0x3f757cecfc525cd9, 0xaafa1a29cb941807, 0x1ee7e7d64553094e
        .quad   0xfb521f4ff50178d0, 0x3407db87ef1402dd, 0x0796d73ff852a25e
        .quad   0x1debd52a56b86fef, 0x5b824a5723c3e95c, 0x4ab50e4f4170dbf5
        .quad   0xe7608cfe0f5fce17, 0x83e002d29d007221, 0x6cc2cf5b311dbc21
        .quad   0xd24f0b2caf7efd53, 0x686636b174f08953, 0x3b2e74fcf3a3e193
        .quad   0x0a6b4ee1b5195892, 0xc3b0f894299acc82, 0x31c93dcc9fe7c6b1
        .quad   0x7bc4a693e8639a7d, 0x30e5864cb57b469c, 0x8731d68dc4c76498
        .quad   0x48088ed8dd55e43e, 0x547bc466789882c0, 0xe679d690558664b6
        .quad   0xfbfe52cc3e44e034, 0xe2b4e60047507866, 0x5a826ecdbedaf6cb
        .quad   0x0eba81e4a5c40dfa, 0x2626e7125a196307, 0x3cb2d9c5b7ebc045
        .quad   0x70c7642b60e5a11e, 0x127e12b5af83b47b, 0x54a4b32ed9ca0bd5
        .quad   0x163a2a9852b689d3, 0x3293fffa2005a26b, 0x8cae4aa223c5048f
        .quad   0xe12e9d1dd7ee091f, 0x3cf9da7eb04bb51f, 0x6bacea7ab6504719
        .quad   0x58989a9241b0e431, 0xc6cbf8fbeccdb2fa, 0x1aecf5c67cb2079d
        .quad   0x545c35d52750c6f9, 0xc4bb78a6414eb4d0, 0x9e9b98411130e1c4
        .quad   0x43156cfeb90f1ce5, 0x7812b2e4cbce4e02, 0x6bc068d926046f93
        .quad   0x3585e64566de4e68, 0x36acb8febaa0f29e, 0xc7cede58312e7704
        .quad   0x3294ed7ee738eb0e, 0xeaba000c3475ba37, 0x30baf3a1b2c048c2
        .quad   0x71627e2058b5c2d8, 0xabc888a08ff7a923, 0x1103fc90549390da
        .quad   0xd4e25d5758d3c8d2, 0xb481b3e8ca67be9c, 0x9a004238e4a96231
        .quad   0x4993c1c56ae9ad35, 0xf25698ed73a44203, 0x2d961242069145b2
        .quad   0x776ad33c1a26e04b, 0x6e18454c9ec6c882, 0xe39af846ac2a73e0
        .quad   0xcd1dabb657afd397, 0x45367a1f2fa0784d, 0x0a8625e638afc31f
        .quad   0x1eb48ca898d7fd62, 0x15b870a26c1afe45, 0x699432d1cbe2301d
        .quad   0xfb987af64573d22a, 0xcb63f9fc47f7e74a, 0x4ed2eab34dad2775
        .quad   0x52ab17da943ecbfe, 0x8fe2876ac618e2b3, 0xbeeef022ec57857c
        .quad   0x6f11990e6baede4a, 0xf6a479f4739222e1, 0x58ac0385390c6317
        .quad   0x89ac713576a29101, 0xd5838254e02d1fc5, 0x2f1db1bcd9da4acc
        .quad   0xe5fa2140bff14ec3, 0x38a975c9cb1b29a5, 0xef6d820fc7a31734
        .quad   0x1704464b7c06e971, 0x94af761f11b6f7fe, 0xd3ef62d52e1c6af6
        .quad   0x59f9fc424f031e36, 0x99582acdb0fea8ac, 0xe369664282da4555
        .quad   0x24fb091c6fc184a5, 0xf8b2a6d4ddfc3380, 0x6dea53391cd953f7
        .quad   0x444ba84366d2c229, 0xc20de97a11a00bc6, 0x3bfac591514849af
        .quad   0xe361b329359f1a29, 0xa1e3e0edd6ddddf6, 0x05eb04cc4bf53254
        .quad   0x91227908d71a3a20, 0x07e029823a81361a, 0x3944ec84e8b54f8a
        .quad   0x2b4955aeda547fea, 0xd2ac8fcf41cad45b, 0x58981c87d57b427a
        .quad   0x61f57903a6b2cd7b, 0x9d431a23669229be, 0xeffedfba576e5ca3
        .quad   0xa2b7883e47571f97, 0xb90a072db656ddf5, 0xd6d98b06b62a007e
        .quad   0x8e30d483e650269e, 0x898e43b87583e559, 0xb897037ed1cb20b1
        .quad   0xd0eed13d6f1f7d21, 0xacf835c146b45efa, 0x31e73226242f3a86
        .quad   0x101397c4d8655c1d, 0x624ebd34de614d7e, 0x307c21c12f5da50c
        .quad   0x5496aa7f74f306aa, 0xdb967ea2129b8503, 0xb4748f62ec0bb876
        .quad   0x1f95c7a71c00667a, 0x18f146794b256e1c, 0x0ce290fdb59e9889
        .quad   0x9ae0c42fb2188bfa, 0x2c5dfabf78adb969, 0x0590724e01631c0f
        .quad   0x9532304ba1b36ea6, 0x22b92ae083fa036d, 0xb82704b6393d3a08
        .quad   0x9f5c56bea3352b84, 0x8c3b663d0407db2e, 0x7bc9c726237c33ab
        .quad   0xd1c238f9a5c9a7fb, 0xeef5920c12110a9b, 0xc13e6a6c82311756
        .quad   0x245f626f96ab0e84, 0x04a5b149bc744d0f, 0xdadc1621fbf733ee
        .quad   0x4ea5d87f62546573, 0x2a1308bb24d53e32, 0x687b005e497ad712
        .quad   0x709c2500545407e8, 0x79c580e57d7356d5, 0x5291a17f24f9d253
        .quad   0x821da02152ce33ea, 0xf71750f1c9f1a1ad, 0xfc1e0a12acc3caeb
        .quad   0xd020897c5356a981, 0x67cfdd9ab3bef8b3, 0x4b58196801fe88a3
        .quad   0x9d8b279d7befbc74, 0x1114e1f8bf7ce715, 0x374c2b318f00a566
        .quad   0x5001d8684a703317, 0x32e654de5e3dd329, 0xaf44ab588204e351
        .quad   0x5db7f214b919d25b, 0x3708c1320e1b4012, 0x755b03767830ba80
        .quad   0xd55069e6b8e4f54e, 0x182a0d4e53f93b3e, 0xe41cacf8bbb153ba
        .quad   0x6d9bd96d3e8412a6, 0x6ea1dfa5261f5634, 0x2eeac493627ca39e
        .quad   0x8c7e43a976f58417, 0x1141c45ce908565c, 0x4d9319a273b5b76e
        .quad   0x99c856cba59fc4ba, 0xee3f62123a851753, 0x1551017781c99167
        .quad   0xeb22b8d1dec3ce57, 0x92769a03a869710e, 0x36216ca60f0d4167
        .quad   0x2469826244aef9a2, 0x5a41b1fcb3e40693, 0x568ddf128e033e50
        .quad   0x8bf2f0631686ecb5, 0x21e2851a4ac03068, 0x766d77d5c7bf54d2
        .quad   0xf057eac2fdbb6c2b, 0x4025172a0a5186cd, 0xdfa7a7f2dbe54bc2
        .quad   0x262c7829c47ea73b, 0xaaf9eb60d1db7c36, 0x0b64a963b44c5ea0
        .quad   0x8a0c6a8c6bbfcfbc, 0x49e09d96e5c71f48, 0xdcd4ad65a30285da
        .quad   0x316235b40936d3cc, 0x458f9ee32c2cbe8d, 0x85901b82e2debf41
        .quad   0x032229112963738f, 0x39cad80e00ba3542, 0x32f0d0d267ffa5f2
        .quad   0x3e48ba18e8a8df40, 0xee6b8f423fa9ae2f, 0x1ae62fe11eb4d373
        .quad   0x08c826485d0e056e, 0xa6b47cee71c86090, 0xdcd85e7615cd6e61
        .quad   0x688ff0f391270b16, 0x66997ff2048e31ab, 0x8be75f98ff078128
        .quad   0x899b0d8e4efec485, 0x3bc9b79e0e91fed2, 0xe87499219ea73a5d
        .quad   0x1a19f1b96dc1dfe8, 0xd82b2e70d44b263c, 0xa0a5c3e45fb84278
        .quad   0xb0d2794e0d3b766b, 0xe02068a7ad749c7a, 0x23948db7dafc1256
        .quad   0xd6a0586e3915655b, 0x8783c7837267f206, 0xcdfc19f84fccf66b
        .quad   0x38b10a3352aeb0d7, 0xb2fcc53840e7b578, 0xb5331c4505f63748
        .quad   0x639944ce17523a2b, 0xfee565f1291074ca, 0xc0a6a42bf90df08c
        .quad   0x6f4996cb0d341bc5, 0x3e0d593bef7d658c, 0x1102b5f5613c5762
        .quad   0x44326c08caf4169e, 0x5c2adf44219ec79d, 0xf1543ed19eda31c7
        .quad   0x0c2a04fdf633b83f, 0xe1e0df67e2642f54, 0x9483dc384257a168
        .quad   0x77c65d8dc65f0fec, 0xcb4cf255fa07dfc4, 0x1536210c2d443b0b
        .quad   0xd37a2b89b266ac7a, 0xc5bf3579bb2f8ff5, 0x56287850a5f8ec62
        .quad   0xdabd024088f8d3dc, 0xa4b896dad7314db6, 0xa301894a5303ca4b
        .quad   0xa73474ef0741ae87, 0x1597d517864e8ef5, 0x3c71434fe6f03e13
        .quad   0xbf88e99d572265e7, 0x9de946ec63f820b6, 0xafbd1e19f093fd64
        .quad   0xecff7b048f2cda5a, 0x55cedf87ce9e41a2, 0x48e73c192deab113
        .quad   0x1eb54da7b4991b07, 0x0a8e7988762f565f, 0xdec30dc23683b091
        .quad   0x112e4039152654e8, 0x17a5366b86332cb0, 0x7509ca12fe0f3d4e
        .quad   0x6ba1a463a09a541c, 0xcdd1b584f024b3b5, 0xc6c887c75501750e
        .quad   0xd4fa443cb69383c3, 0xefc1d44d7d90e210, 0x43095cb12e7e68ce
        .quad   0x8b7dbbe5fe6b20e2, 0x1958bf0353f2b210, 0x5351d6a058469aa1
        .quad   0x9d1fb63046eddd7b, 0x07ea8b07b62628c7, 0xf00795a6c5dc6de3
        .quad   0x2ef9e10b30a9fc8d, 0xfd05a966e649fa06, 0x39c53199f6549ed4
        .quad   0x823a36b77d016512, 0x1f62a58820f7ea67, 0x034cc739349720ed
        .quad   0xd9653f2d56b9273f, 0xcf765dc69e67bfc6, 0x0d71970911d5f645
        .quad   0x75d951f2636a92ef, 0x8e69f602f892a930, 0xe5d459c630c78d11
        .quad   0x69c32f5997e1c1db, 0x7fc78e4914ee7fc1, 0x8a3f5b11fdb5cebf
        .quad   0x1e7438d72bbf7bc1, 0x83302125aa957d6b, 0x960f0b2961dd8cc7
        .quad   0x7724b824e4016000, 0xcbb324b2ddeab501, 0x592a880c1fde3640
        .quad   0x5300c2eb1bcbf228, 0x0805ef27cf289663, 0x195cd1ac99ebdba1
        .quad   0xa910b9f86f631c00, 0xe64a9815677fffcc, 0x946bef2d3d05dd26
        .quad   0xd82415eee6210719, 0x8081be891baf2a19, 0x9901550a73e1b00d
        .quad   0xc3d2ea22aaa9ef35, 0x6125a5bff5f9faee, 0x23d02bbe2def61cd
        .quad   0x85b7b66e28f18387, 0xd29fb06491ddf212, 0x66fd2b7bd26ea2e9
        .quad   0xe5fa0e7886e89b2b, 0xe330ce97c1da4b5e, 0xed3619bc6f8180e6
        .quad   0x55da752902e69bfd, 0xe9239f28604a5e97, 0xf236187a10ecdd47
        .quad   0x14da836b2b21a607, 0xb34e58f283488b72, 0x7e33c3700f1153d2
        .quad   0xd0b5b756e2823d5c, 0x019fc1c84b067ebf, 0x5b29f456c2f79bc2
        .quad   0x8b8cc6f94290486d, 0x6bac00797948474a, 0x0a6665483328d173
        .quad   0x1661d44a8e241e73, 0xf8cf6cee5788e8e9, 0x7989039e6d49d3c9
        .quad   0x46e943c703aafef2, 0x0de43bdb29de100a, 0x58e2aab3ba0eebf0
        .quad   0x8f49a1faa54c1336, 0xcb1a9e3ee29c38a0, 0xa5f50bf0d2be6199
        .quad   0x29ecb8a8f5aed7a4, 0xc351a873ccff0ab4, 0x939104f8131af78c
        .quad   0x70fab15ab520b2f8, 0x857c115325bf392e, 0x033fcf3fa98c6d66
        .quad   0x7da771f4fd984cb0, 0x937db36bec753223, 0xdbf04566c0925276
        .quad   0x8e2c54d4cad53987, 0x02cf11e494427679, 0x71918a80c6777d3f
        .quad   0x5baa9d491a90a831, 0x55b30730a2089ac6, 0xd373971c11c0c2ec
        .quad   0xdba7d125c9721545, 0x2d759193a7286147, 0xb2ec04bd6c199450
        .quad   0xdb6b5222b83db104, 0x018e703fc7343508, 0xa0a3e60837a35b95
        .quad   0xbd4b5c012553289f, 0xc75488e1dc665c30, 0x5afed301c1310d46
        .quad   0x9a5dd2d2f09c3f5d, 0x0eff0681bcf39645, 0xf63e002357f93757
        .quad   0xbac8df7207301751, 0x073f498fb75e45af, 0x7caf4b4bd6295950
        .quad   0x9106537cc1af3ed1, 0xf22956a8c7c07b85, 0xe928391f87b316bd
        .quad   0xa60f822bc2836fd4, 0x892cd073efb020f7, 0xca89cd8e6610a9a2
        .quad   0xa7d22dd5e6629aae, 0x2ea17e18215eda40, 0xe6b9338f6aa8d586
        .quad   0x9732e50a01e08e83, 0x368013ae27ebb440, 0x647ead58676296ab
        .quad   0xb7140ba580c4667a, 0x73fa1989b8d39b9a, 0xf2046399b93c4bc5
        .quad   0xc9578223ec0880e9, 0xb488a22019b9893d, 0xbb00ea1c27661a31
        .quad   0x5ba73d0508b338ca, 0x63bb280df0bf0de8, 0xf72fb3dd27b6ea2e
        .quad   0x319ff3bd5a6bbfda, 0x7b2a3e21ee50c48b, 0xe5b9299cb0f0a3b0
        .quad   0x263cb9aff85f8dd5, 0x6d7adf18f9674b11, 0x37495f0ce529541c
        .quad   0xbac77cec91d5a55d, 0xec49a0a9cd9945ec, 0xcde8a94d2a14d151
        .quad   0xb9b469099861977d, 0x722a1bc5e5527b75, 0xc0a331d5d314ad05
        .quad   0x9f3ca7fd7641d3f5, 0xaef265245b7668fe, 0xb32a2b26cbf7b219
        .quad   0x0b8cb1fafbc83e6d, 0xc60967f890241bf0, 0xc7c2babdaac5465a
        .quad   0xa5315708b8b1e792, 0x24989b0ff471ee55, 0xd286de8cf1a30128
        .quad   0x9826a090911753eb, 0xf209f38e45e94aad, 0xf538ebc143896235
        .quad   0x7711ab9cfb848199, 0x2d459b9d37f4785d, 0xaa45d7b4bcd77f4d
        .quad   0xef2c472d7fa52cbd, 0xddfdb3ae740199ad, 0x1d43f59fcf1829b0
        .quad   0x326d29f3dcfc689a, 0x8691f06d1063fdda, 0xdeb74ada0e285789
        .quad   0x653d3f4be8577cdd, 0x31af292ff566f2b3, 0x9567a3ac6e471cec
        .quad   0xd31790070e58e3cf, 0xe404afe5cb99eabb, 0x92856137a6ab8c13
        .quad   0x31911f71372af9aa, 0xde51ab2f85992a9f, 0xdd71ecd71bc3de2c
        .quad   0xec66ff19f3241d1a, 0x1377b711c4b2351f, 0xac63ddf8b3359adc
        .quad   0x0996ff65c9ad3905, 0x925ae0452bfc6c2a, 0x9548d540ded746e3
        .quad   0x5fe2b67f5b1c8cec, 0xa763475f72493393, 0x3137683e386f69a7
        .quad   0xb60b534900d4f6d7, 0x472d161ffe08f7dd, 0x058521abe49f6310
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x0000000000000000, 0x1010101010101010, 0x1010101010101010
        .quad   0x1010101010101010, 0x1010101010101010, 0x2020202020202020
        .quad   0x2020202020202020, 0x2020202020202020, 0x2020202020202020
        .quad   0x3030303030303030, 0x3030303030303030, 0x3030303030303030
        .quad   0x3030303030303030, 0x4040404040404040, 0x4040404040404040
        .quad   0x4040404040404040, 0x4040404040404040, 0x5050505050505050
        .quad   0x5050505050505050, 0x5050505050505050, 0x5050505050505050
        .quad   0x6060606060606060, 0x6060606060606060, 0x6060606060606060
        .quad   0x6060606060606060, 0x7070707070707070, 0x7070707070707070
        .quad   0x7070707070707070, 0x7070707070707070, 0x7070707070707070
        .quad   0x7070707070707070, 0x7070707070707070, 0x7070707070707070
        .quad   0x7f7f7f7f7f7f7f7f, 0x7f7f7f7f7f7f7f7f, 0x7f7f7f7f7f7f7f7f
        .quad   0x7f7f7f7f7f7f7f7f, 0x8080808080808080, 0x8080808080808080
        .quad   0x8080808080808080, 0x8080808080808080, 0x0101010101010101
        .quad   0x0101010101010101, 0x0101010101010101, 0x0101010101010101
        .quad   0x0d0905010c080400, 0x0f0b07030e0a0602, 0x0d0905010c080400
        .quad   0x0f0b07030e0a0602

