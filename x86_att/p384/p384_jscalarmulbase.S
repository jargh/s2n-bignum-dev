// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Jacobian form scalar multiplication for the P-384 generator
// Input scalar[6]; output res[18]
//
// extern void p384_jscalarmulbase
//   (uint64_t res[static 18],const uint64_t scalar[static 6]);
//
// Given a scalar n, returns a representation of n * G where G is the
// standard generator of the NIST elliptic curve P-384. The output is in
// Jacobian form with plain (not Montgomery) coordinates, like
// p384_jscalarmul: the triple (x,y,z) represents the affine point
// (x/z^2,y/z^3) when z is nonzero or the point at infinity (group
// identity) if z = 0. The coordinates are reduced mod p_384. Any 384-bit
// scalar can be used (it is reduced mod n_384 first). If the result is the
// point at infinity (the scalar is a multiple of n_384) then the output has
// z coordinate zero.
//
// The method is a signed comb with four tables and twelve columns, with
// all 48 table lookups done at once by byte-plane selections:
//
//  - The scalar is reduced to k = n mod n_384. If k is even it is replaced
//    by K = n_384 - k and the result is negated at the end, else K = k, so
//    K is odd and 1 <= K <= n_384.
//
//  - With B = (K - 1) / 2 + 2^383, K = sum_i (2 * B_i - 1) * 2^i over the
//    384 bits B_i (i = 0..383), a representation with all digits +1 or -1.
//    Bit i = 96 * s + 12 * u + j is tooth u (0..7) of column j (0..11) in
//    table s (0..3).
//
//  - Column j contributes 2^j * (T_0 + T_1 + T_2 + T_3) * G where, with
//    b_u the tooth bits, T_s = sum_u (2 * b_u - 1) * 2^(96*s+12*u).
//    Flipping all the bits negates T_s, so table s holds only the 128
//    points with b_7 = 1: entry e (bits e_0..e_6) of table s is the point
//    (2^(96*s+84) + sum_{u<7} (2 * e_u - 1) * 2^(96*s+12*u)) * G.
//    Each entry is stored as (x/2, y/2 + H), where 2 * H = 2^384 - 1 mod
//    p_384, so that the negated point is the bitwise complement of the
//    y part.
//
//  - The columns are accumulated by Horner's rule from the top: with A_j
//    and B_j the sums of the points looked up for column j in tables 0
//    and 1 and in tables 2 and 3, R_12 = 0 and R_j = 2 * R_(j+1) + A_j +
//    B_j, so that R_0 = K * G. The state after column j is the pair
//    U_j = R_(j+1) + A_j, V_j = R_(j+1) + B_j, and column j - 1 computes
//    U_j + V_j = R_j and adds A_(j-1) and B_(j-1) to it. All five
//    additions of a column share one denominator, and the state is two
//    points over the common Jacobian z coordinate W. In fact the state
//    holds -U_j and -V_j: column 11 negates its sums, the lower 11 columns
//    are looked up negated, and the final addition computes
//    -((-U_0) + (-V_0)) = R_0.
//
// No addition before the last is exceptional: the multipliers of G being
// added are signed-digit numbers in disjoint 12-bit blocks with odd lowest
// digits, so they are nonzero and distinct, and too small to be congruent
// mod n_384. The final addition gives the point at infinity exactly when
// K = n_384, i.e. n is a multiple of n_384, and then z = 0.
//
// The column computations are those of the ARM version (the same
// sequences of field operations, in an order scheduled for x86). Every
// field operation is a call of a local routine: copies of bignum_mul_p384,
// bignum_sqr_p384, bignum_add_p384, bignum_sub_p384 and bignum_half_p384,
// a negated addition without the final reduction, and a dot product
// a * b + c * d with a single reduction. The 48 lookups are done first:
// the table is stored as byte planes (byte b of the 128 entries of a table
// in 128 consecutive bytes), so one AVX2 pass of shuffles (vpshufb) over a
// table selects, for each of the 48 byte positions, the bytes of the 12
// entries needed from it, and a byte transposition gives the entries. All
// table lookups read the whole table, and the code has no data-dependent
// branches or memory addresses.
//
// This version uses the BMI2 and ADX instruction set extensions (MULX,
// ADCX and ADOX), like bignum_mul_p384, and AVX2 for the table lookups.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar
// Microsoft x64 ABI:   RCX = res, RDX = scalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_jscalarmulbase)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_jscalarmulbase)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_jscalarmulbase)
        .text
        .balign 64

// The stack frame of the main code: the result pointer, the flip mask, the
// recoded scalar B, the indices and negation masks of the lookups (16 bytes
// per table, byte j for column j), the state (xU, yU, xV, yV, W) and the 48
// looked-up entries, entry (j,s) of column j and table s at BUF + 1152 * s
// + 96 * j (x, then y at +48). The offsets are written as numerals since the
// AWS-LC FIPS delocator rejects nested expressions.
#define RES 0
#define FLIPM 8
#define BW 16
#define CTL 64
#define NEGM 128
#define STATE 192
#define BUF 432

#define NSPACE 5048

// Offsets of the constants that follow the 49152 table bytes in the
// read-only object p384_jscalarmulbase_table

#define KOFF 49152
#define C70OFF 49280
#define SHUFOFF 49312
#define H2OFF 49344

S2N_BN_SYMBOL(p384_jscalarmulbase):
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
        CFI_CALL(Lp384_jscalarmulbase_standard)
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

S2N_BN_SIZE_DIRECTIVE(p384_jscalarmulbase)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmulbase_standard)

Lp384_jscalarmulbase_standard:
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

// Load the scalar and reduce it mod n_384 by one conditional subtraction
// (any 384-bit number is below 2 * n_384): k = n - n_384 unless that
// borrows

        movq    0(%rsi), %r8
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

// If k is even, replace it by K = n_384 - k (flip = 1), else K = k; the
// mask -flip is saved for the final negation

        movq    $0xecec196accc52973, %rbx
        subq    %r8, %rbx
        movq    $0x581a0db248b0a77a, %rcx
        sbbq    %r9, %rcx
        movq    $0xc7634d81f4372ddf, %rdx
        sbbq    %r10, %rdx
        movq    $-1, %rbp
        sbbq    %r11, %rbp
        movq    $-1, %rdi
        sbbq    %r12, %rdi
        movq    $-1, %rax
        sbbq    %r13, %rax
        movl    %r8d, %r14d
        notl    %r14d
        andl    $1, %r14d
        negq    %r14
        movq    %r14, FLIPM(%rsp)
        testq   %r14, %r14
        cmovnzq %rbx, %r8
        cmovnzq %rcx, %r9
        cmovnzq %rdx, %r10
        cmovnzq %rbp, %r11
        cmovnzq %rdi, %r12
        cmovnzq %rax, %r13

// B = K DIV 2 + 2^383

        shrdq   $1, %r9, %r8
        shrdq   $1, %r10, %r9
        shrdq   $1, %r11, %r10
        shrdq   $1, %r12, %r11
        shrdq   $1, %r13, %r12
        shrq    $1, %r13
        bts     $63, %r13
        movq    %r8, 16(%rsp)
        movq    %r9, 24(%rsp)
        movq    %r10, 32(%rsp)
        movq    %r11, 40(%rsp)
        movq    %r12, 48(%rsp)
        movq    %r13, 56(%rsp)

// The indices and negation masks of the 48 lookups

        leaq    CTL(%rsp), %rdi
        leaq    BW(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmulbase_digits)

// The 48 lookups, 12 from each table

        leaq    S2N_BN_SYMBOL(p384_jscalarmulbase_table)(%rip), %r15
        leaq    432(%rsp), %rdi
        leaq    0(%r15), %rsi
        leaq    64(%rsp), %rdx
        leaq    128(%rsp), %rcx
        leaq    KOFF(%r15), %r8
        CFI_CALL(Lp384_jscalarmulbase_lookup)
        leaq    1584(%rsp), %rdi
        leaq    6144(%r15), %rsi
        leaq    80(%rsp), %rdx
        leaq    144(%rsp), %rcx
        leaq    KOFF(%r15), %r8
        CFI_CALL(Lp384_jscalarmulbase_lookup)
        leaq    2736(%rsp), %rdi
        leaq    12288(%r15), %rsi
        leaq    96(%rsp), %rdx
        leaq    160(%rsp), %rcx
        leaq    KOFF(%r15), %r8
        CFI_CALL(Lp384_jscalarmulbase_lookup)
        leaq    3888(%rsp), %rdi
        leaq    18432(%r15), %rsi
        leaq    112(%rsp), %rdx
        leaq    176(%rsp), %rcx
        leaq    KOFF(%r15), %r8
        CFI_CALL(Lp384_jscalarmulbase_lookup)

// Column 11, then columns 10, 9, ..., 0

        leaq    STATE(%rsp), %rdi
        leaq    1488(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lp384_jscalarmulbase_begin)
        leaq    STATE(%rsp), %rdi
        leaq    1392(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lp384_jscalarmulbase_column)
        leaq    STATE(%rsp), %rdi
        leaq    1296(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lp384_jscalarmulbase_column)
        leaq    STATE(%rsp), %rdi
        leaq    1200(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lp384_jscalarmulbase_column)
        leaq    STATE(%rsp), %rdi
        leaq    1104(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lp384_jscalarmulbase_column)
        leaq    STATE(%rsp), %rdi
        leaq    1008(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lp384_jscalarmulbase_column)
        leaq    STATE(%rsp), %rdi
        leaq    912(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lp384_jscalarmulbase_column)
        leaq    STATE(%rsp), %rdi
        leaq    816(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lp384_jscalarmulbase_column)
        leaq    STATE(%rsp), %rdi
        leaq    720(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lp384_jscalarmulbase_column)
        leaq    STATE(%rsp), %rdi
        leaq    624(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lp384_jscalarmulbase_column)
        leaq    STATE(%rsp), %rdi
        leaq    528(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lp384_jscalarmulbase_column)
        leaq    STATE(%rsp), %rdi
        leaq    432(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lp384_jscalarmulbase_column)

// The final addition, written to the output

        movq    RES(%rsp), %rdi
        leaq    STATE(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmulbase_last)

// Negate y (p_384 - y) if flip = 1 and y is nonzero

        movq    RES(%rsp), %rdi
        movq    48(%rdi), %rax
        movq    56(%rdi), %rcx
        movq    64(%rdi), %rdx
        movq    72(%rdi), %r8
        movq    80(%rdi), %r9
        movq    88(%rdi), %r10
        movq    %rax, %r11
        orq     %rcx, %r11
        orq     %rdx, %r11
        orq     %r8, %r11
        orq     %r9, %r11
        orq     %r10, %r11
        negq    %r11
        sbbq    %r11, %r11
        andq    FLIPM(%rsp), %r11
        movq    $0x00000000ffffffff, %rbx
        subq    %rax, %rbx
        movq    $0xffffffff00000000, %rbp
        sbbq    %rcx, %rbp
        movq    $0xfffffffffffffffe, %r12
        sbbq    %rdx, %r12
        movq    $-1, %r13
        sbbq    %r8, %r13
        movq    $-1, %r14
        sbbq    %r9, %r14
        movq    $-1, %r15
        sbbq    %r10, %r15
        testq   %r11, %r11
        cmovnzq %rbx, %rax
        cmovnzq %rbp, %rcx
        cmovnzq %r12, %rdx
        cmovnzq %r13, %r8
        cmovnzq %r14, %r9
        cmovnzq %r15, %r10
        movq    %rax, 48(%rdi)
        movq    %rcx, 56(%rdi)
        movq    %rdx, 64(%rdi)
        movq    %r8, 72(%rdi)
        movq    %r9, 80(%rdi)
        movq    %r10, 88(%rdi)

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
S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmulbase_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p384_jscalarmulbase)
#endif

// ****************************************************************************
// Local routine: the indices and negation masks of the 48 lookups.
// Arguments: %rdi = output (16 bytes per table s at %rdi + 16 * s, byte j
// the entry index for column j; the masks at %rdi + 64 + 16 * s, 0xff to
// negate), %rsi = B (6 words). The tooth bits of column j in table s are
// bits 96 * s + 12 * u + j of B (u = 0..7); with w the 8 tooth bits and
// t = bit 7 of w the index is w AND 127 if t = 1 else 127 - (w AND 127),
// and the entry is negated iff t = 1 for j < 11 and iff t = 0 for j = 11.
// The loop over j shifts B right by one bit per column, so the tooth bits
// are always tested at bits 96 * s + 12 * u. The 8 vectors are kept in
// %xmm0-xmm7: each step shifts a vector right by one byte and puts the new
// byte at the top; after 12 steps a shift by 4 more bytes puts the byte of
// column j at byte j (bytes 12..15 zero).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmulbase_digits)

Lp384_jscalarmulbase_digits:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        movq    0(%rsi), %r8
        movq    8(%rsi), %r9
        movq    16(%rsi), %r10
        movq    24(%rsi), %r11
        movq    32(%rsi), %rbx
        movq    40(%rsi), %rbp
        vpxor   %xmm0, %xmm0, %xmm0
        vpxor   %xmm1, %xmm1, %xmm1
        vpxor   %xmm2, %xmm2, %xmm2
        vpxor   %xmm3, %xmm3, %xmm3
        vpxor   %xmm4, %xmm4, %xmm4
        vpxor   %xmm5, %xmm5, %xmm5
        vpxor   %xmm6, %xmm6, %xmm6
        vpxor   %xmm7, %xmm7, %xmm7
        vpxor   %xmm9, %xmm9, %xmm9
        xorl    %esi, %esi
Lp384_jscalarmulbase_digits_loop:
        xorl    %ecx, %ecx
        btq     $20, %r9
        adcl    %ecx, %ecx
        btq     $8, %r9
        adcl    %ecx, %ecx
        btq     $60, %r8
        adcl    %ecx, %ecx
        btq     $48, %r8
        adcl    %ecx, %ecx
        btq     $36, %r8
        adcl    %ecx, %ecx
        btq     $24, %r8
        adcl    %ecx, %ecx
        btq     $12, %r8
        adcl    %ecx, %ecx
        btq     $0, %r8
        adcl    %ecx, %ecx
        movl    %ecx, %eax
        shrl    $7, %eax
        subl    $1, %eax
        xorl    %ecx, %eax
        andl    $127, %eax
        shlq    $56, %rax
        vpinsrq $1, %rax, %xmm9, %xmm8
        vpsrldq $1, %xmm0, %xmm0
        vpor    %xmm8, %xmm0, %xmm0
        shrl    $7, %ecx
        negq    %rcx
        shlq    $56, %rcx
        vpinsrq $1, %rcx, %xmm9, %xmm8
        vpsrldq $1, %xmm4, %xmm4
        vpor    %xmm8, %xmm4, %xmm4
        xorl    %ecx, %ecx
        btq     $52, %r10
        adcl    %ecx, %ecx
        btq     $40, %r10
        adcl    %ecx, %ecx
        btq     $28, %r10
        adcl    %ecx, %ecx
        btq     $16, %r10
        adcl    %ecx, %ecx
        btq     $4, %r10
        adcl    %ecx, %ecx
        btq     $56, %r9
        adcl    %ecx, %ecx
        btq     $44, %r9
        adcl    %ecx, %ecx
        btq     $32, %r9
        adcl    %ecx, %ecx
        movl    %ecx, %eax
        shrl    $7, %eax
        subl    $1, %eax
        xorl    %ecx, %eax
        andl    $127, %eax
        shlq    $56, %rax
        vpinsrq $1, %rax, %xmm9, %xmm8
        vpsrldq $1, %xmm1, %xmm1
        vpor    %xmm8, %xmm1, %xmm1
        shrl    $7, %ecx
        negq    %rcx
        shlq    $56, %rcx
        vpinsrq $1, %rcx, %xmm9, %xmm8
        vpsrldq $1, %xmm5, %xmm5
        vpor    %xmm8, %xmm5, %xmm5
        xorl    %ecx, %ecx
        btq     $20, %rbx
        adcl    %ecx, %ecx
        btq     $8, %rbx
        adcl    %ecx, %ecx
        btq     $60, %r11
        adcl    %ecx, %ecx
        btq     $48, %r11
        adcl    %ecx, %ecx
        btq     $36, %r11
        adcl    %ecx, %ecx
        btq     $24, %r11
        adcl    %ecx, %ecx
        btq     $12, %r11
        adcl    %ecx, %ecx
        btq     $0, %r11
        adcl    %ecx, %ecx
        movl    %ecx, %eax
        shrl    $7, %eax
        subl    $1, %eax
        xorl    %ecx, %eax
        andl    $127, %eax
        shlq    $56, %rax
        vpinsrq $1, %rax, %xmm9, %xmm8
        vpsrldq $1, %xmm2, %xmm2
        vpor    %xmm8, %xmm2, %xmm2
        shrl    $7, %ecx
        negq    %rcx
        shlq    $56, %rcx
        vpinsrq $1, %rcx, %xmm9, %xmm8
        vpsrldq $1, %xmm6, %xmm6
        vpor    %xmm8, %xmm6, %xmm6
        xorl    %ecx, %ecx
        btq     $52, %rbp
        adcl    %ecx, %ecx
        btq     $40, %rbp
        adcl    %ecx, %ecx
        btq     $28, %rbp
        adcl    %ecx, %ecx
        btq     $16, %rbp
        adcl    %ecx, %ecx
        btq     $4, %rbp
        adcl    %ecx, %ecx
        btq     $56, %rbx
        adcl    %ecx, %ecx
        btq     $44, %rbx
        adcl    %ecx, %ecx
        btq     $32, %rbx
        adcl    %ecx, %ecx
        movl    %ecx, %eax
        shrl    $7, %eax
        subl    $1, %eax
        xorl    %ecx, %eax
        andl    $127, %eax
        shlq    $56, %rax
        vpinsrq $1, %rax, %xmm9, %xmm8
        vpsrldq $1, %xmm3, %xmm3
        vpor    %xmm8, %xmm3, %xmm3
        shrl    $7, %ecx
        negq    %rcx
        shlq    $56, %rcx
        vpinsrq $1, %rcx, %xmm9, %xmm8
        vpsrldq $1, %xmm7, %xmm7
        vpor    %xmm8, %xmm7, %xmm7
        shrdq   $1, %r9, %r8
        shrdq   $1, %r10, %r9
        shrdq   $1, %r11, %r10
        shrdq   $1, %rbx, %r11
        shrdq   $1, %rbp, %rbx
        shrq    $1, %rbp
        addq    $1, %rsi
        cmpq    $12, %rsi
        jne     Lp384_jscalarmulbase_digits_loop
        movl    $0xff000000, %eax
        vpinsrq $1, %rax, %xmm9, %xmm8
        vpsrldq $4, %xmm0, %xmm0
        vmovdqu %xmm0, 0(%rdi)
        vpsrldq $4, %xmm1, %xmm1
        vmovdqu %xmm1, 16(%rdi)
        vpsrldq $4, %xmm2, %xmm2
        vmovdqu %xmm2, 32(%rdi)
        vpsrldq $4, %xmm3, %xmm3
        vmovdqu %xmm3, 48(%rdi)
        vpsrldq $4, %xmm4, %xmm4
        vpxor   %xmm8, %xmm4, %xmm4
        vmovdqu %xmm4, 64(%rdi)
        vpsrldq $4, %xmm5, %xmm5
        vpxor   %xmm8, %xmm5, %xmm5
        vmovdqu %xmm5, 80(%rdi)
        vpsrldq $4, %xmm6, %xmm6
        vpxor   %xmm8, %xmm6, %xmm6
        vmovdqu %xmm6, 96(%rdi)
        vpsrldq $4, %xmm7, %xmm7
        vpxor   %xmm8, %xmm7, %xmm7
        vmovdqu %xmm7, 112(%rdi)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmulbase_digits)

// ****************************************************************************
// Local routine: the 12 lookups of one table. Arguments: %rdi = output
// (entry j at %rdi + 96 * j, x then y at + 48), %rsi = the x byte planes
// of the table (plane b, byte b of the 128 entries, at %rsi + 128 * b,
// b = 0..47; the y planes follow at + 24576), %rdx = the 16 index bytes,
// %rcx = the 16 negation mask bytes, %r8 = the constants KOFF.. of the
// table object. One pass over the 96 planes selects, in each of the 16
// byte lanes, the byte of the entry of that lane's index: the plane is
// taken as 8 groups of 16 bytes, vpshufb with the control (idx XOR 16 g)
// + 0x70 picks byte idx - 16 g of group g if idx lies in it and gives 0
// otherwise, and the 8 results are combined by XOR. The y bytes are
// complemented under the mask. The selected bytes (32 per plane, x and
// y) are stored in a frame of 48 rows, and transposed in 3 blocks of 16
// planes by the local routine transpose.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmulbase_lookup)

Lp384_jscalarmulbase_lookup:
        CFI_START
        CFI_DEC_RSP(1544)
        vmovdqu (%rdx), %xmm0
        vinserti128 $1, %xmm0, %ymm0, %ymm0
        vpxor   %xmm7, %xmm7, %xmm7
        vmovdqu (%rcx), %xmm6
        vinserti128 $1, %xmm6, %ymm7, %ymm7
        vpxor   0(%r8), %ymm0, %ymm8
        vpaddb  128(%r8), %ymm8, %ymm8
        vpxor   32(%r8), %ymm0, %ymm9
        vpaddb  128(%r8), %ymm9, %ymm9
        vpxor   64(%r8), %ymm0, %ymm10
        vpaddb  128(%r8), %ymm10, %ymm10
        vpxor   96(%r8), %ymm0, %ymm11
        vpaddb  128(%r8), %ymm11, %ymm11
        movq    %rsp, %rdx
        movl    $48, %ecx
Lp384_jscalarmulbase_lookup_loop:
        vmovdqu 0(%rsi), %ymm1
        vpshufb %ymm8, %ymm1, %ymm1
        vmovdqu 32(%rsi), %ymm3
        vpshufb %ymm9, %ymm3, %ymm3
        vpxor   %ymm3, %ymm1, %ymm1
        vmovdqu 64(%rsi), %ymm3
        vpshufb %ymm10, %ymm3, %ymm3
        vpxor   %ymm3, %ymm1, %ymm1
        vmovdqu 96(%rsi), %ymm3
        vpshufb %ymm11, %ymm3, %ymm3
        vpxor   %ymm3, %ymm1, %ymm1
        vmovdqu 24576(%rsi), %ymm2
        vpshufb %ymm8, %ymm2, %ymm2
        vmovdqu 24608(%rsi), %ymm4
        vpshufb %ymm9, %ymm4, %ymm4
        vpxor   %ymm4, %ymm2, %ymm2
        vmovdqu 24640(%rsi), %ymm4
        vpshufb %ymm10, %ymm4, %ymm4
        vpxor   %ymm4, %ymm2, %ymm2
        vmovdqu 24672(%rsi), %ymm4
        vpshufb %ymm11, %ymm4, %ymm4
        vpxor   %ymm4, %ymm2, %ymm2
        vperm2i128 $0x20, %ymm2, %ymm1, %ymm3
        vperm2i128 $0x31, %ymm2, %ymm1, %ymm4
        vpxor   %ymm4, %ymm3, %ymm3
        vpxor   %ymm7, %ymm3, %ymm3
        vmovdqu %ymm3, (%rdx)
        addq    $128, %rsi
        addq    $32, %rdx
        subl    $1, %ecx
        jnz     Lp384_jscalarmulbase_lookup_loop
        leaq    160(%r8), %rdx
        leaq    0(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmulbase_transpose)
        addq    $16, %rdi
        leaq    512(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmulbase_transpose)
        addq    $16, %rdi
        leaq    1024(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmulbase_transpose)
        vzeroupper
        CFI_INC_RSP(1544)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmulbase_lookup)

// ****************************************************************************
// Local routine: byte transposition of 16 rows of 32 bytes. Arguments:
// %rsi = the rows (row r at %rsi + 32 * r), %rdi = the output, %rdx = the
// byte shuffle SHUF3. For w = 0..11 the 16 bytes w of the low halves of
// rows 0..15 are stored at %rdi + 96 * w and those of the high halves at
// %rdi + 96 * w + 48. In each half: 4 x 4 dword transposes of each group
// of four rows, a fixed byte shuffle within each dword quadruple, and
// 4 x 4 dword transposes again. Only the vector registers %ymm0-ymm5 and
// %ymm15 are modified (and the frame).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmulbase_transpose)

Lp384_jscalarmulbase_transpose:
        CFI_START
        CFI_DEC_RSP(392)
        vmovdqu (%rdx), %ymm15
        vmovdqu 0(%rsi), %ymm0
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
        vmovdqu %ymm0, 0(%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 32(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 64(%rsp)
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
        vmovdqu %ymm0, 96(%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 128(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 160(%rsp)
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
        vmovdqu %ymm0, 192(%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 224(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 256(%rsp)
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
        vmovdqu %ymm0, 288(%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 320(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 352(%rsp)
        vmovdqu 0(%rsp), %ymm0
        vmovdqu 96(%rsp), %ymm1
        vmovdqu 192(%rsp), %ymm2
        vmovdqu 288(%rsp), %ymm3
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
        vmovdqu %xmm0, 0(%rdi)
        vextracti128 $1, %ymm0, 48(%rdi)
        vmovdqu %xmm1, 96(%rdi)
        vextracti128 $1, %ymm1, 144(%rdi)
        vmovdqu %xmm2, 192(%rdi)
        vextracti128 $1, %ymm2, 240(%rdi)
        vmovdqu %xmm3, 288(%rdi)
        vextracti128 $1, %ymm3, 336(%rdi)
        vmovdqu 32(%rsp), %ymm0
        vmovdqu 128(%rsp), %ymm1
        vmovdqu 224(%rsp), %ymm2
        vmovdqu 320(%rsp), %ymm3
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
        vextracti128 $1, %ymm0, 432(%rdi)
        vmovdqu %xmm1, 480(%rdi)
        vextracti128 $1, %ymm1, 528(%rdi)
        vmovdqu %xmm2, 576(%rdi)
        vextracti128 $1, %ymm2, 624(%rdi)
        vmovdqu %xmm3, 672(%rdi)
        vextracti128 $1, %ymm3, 720(%rdi)
        vmovdqu 64(%rsp), %ymm0
        vmovdqu 160(%rsp), %ymm1
        vmovdqu 256(%rsp), %ymm2
        vmovdqu 352(%rsp), %ymm3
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
        vextracti128 $1, %ymm0, 816(%rdi)
        vmovdqu %xmm1, 864(%rdi)
        vextracti128 $1, %ymm1, 912(%rdi)
        vmovdqu %xmm2, 960(%rdi)
        vextracti128 $1, %ymm2, 1008(%rdi)
        vmovdqu %xmm3, 1056(%rdi)
        vextracti128 $1, %ymm3, 1104(%rdi)
        CFI_INC_RSP(392)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmulbase_transpose)

// ****************************************************************************
// Local routine: column 11 (ARM's p384_comb_begin0 and p384_comb_begin1).
// Arguments: %rdi = the state (xU, yU, xV, yV, W, 48 bytes each),
// %rsi = the four entries of column 11 (x_s at %rsi + 1152 * s, y_s at
// + 48), %rdx = h2 = (2^384 - 1) MOD p_384.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmulbase_begin)

Lp384_jscalarmulbase_begin:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_DEC_RSP(480)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
// lB = sub x1 x0
        leaq    0(%rsp), %rdi
        leaq    1152(%rbp), %rsi
        leaq    0(%rbp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// LA = sub x3 x2
        leaq    48(%rsp), %rdi
        leaq    3456(%rbp), %rsi
        leaq    2304(%rbp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// X01_ = add x0 x1
        leaq    96(%rsp), %rdi
        leaq    0(%rbp), %rsi
        leaq    1152(%rbp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_add)
// X23_ = add x2 x3
        leaq    144(%rsp), %rdi
        leaq    2304(%rbp), %rsi
        leaq    3456(%rbp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_add)
// dd6 = sub v1 v0
        leaq    192(%rsp), %rdi
        leaq    1200(%rbp), %rsi
        leaq    48(%rbp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// W = mul LA dd0
        leaq    192(%rbx), %rdi
        leaq    48(%rsp), %rsi
        leaq    0(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// mA = mul LA dd6
        leaq    240(%rsp), %rdi
        leaq    48(%rsp), %rsi
        leaq    192(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// W2_ = mul W dd1
        leaq    48(%rsp), %rdi
        leaq    192(%rbx), %rsi
        leaq    192(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// mA2 = mul mA dd7
        leaq    192(%rsp), %rdi
        leaq    240(%rsp), %rsi
        leaq    240(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// W3_ = mul W dd2
        leaq    288(%rsp), %rdi
        leaq    192(%rbx), %rsi
        leaq    48(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// tA = mul X01_ dd3
        leaq    336(%rsp), %rdi
        leaq    96(%rsp), %rsi
        leaq    48(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// tB = mul X23_ dd4
        leaq    96(%rsp), %rdi
        leaq    144(%rsp), %rsi
        leaq    48(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// eB = sub v3 v2
        leaq    48(%rsp), %rdi
        leaq    3504(%rbp), %rsi
        leaq    2352(%rbp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// sA0 = add v0 v1
        leaq    144(%rsp), %rdi
        leaq    48(%rbp), %rsi
        leaq    1200(%rbp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_add)
// sB0 = add v2 v3
        leaq    384(%rsp), %rdi
        leaq    2352(%rbp), %rsi
        leaq    3504(%rbp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_add)
// xA0 = sub mA2 tA
        leaq    432(%rsp), %rdi
        leaq    192(%rsp), %rsi
        leaq    336(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// mB = mul lB eB
        leaq    192(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    48(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// xU = sub xA0 tA
        leaq    0(%rbx), %rdi
        leaq    432(%rsp), %rsi
        leaq    336(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// sA = sub sA0 (&p384_comb_h2)
        leaq    0(%rsp), %rdi
        leaq    144(%rsp), %rsi
        movq    %r12, %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// sB = sub sB0 (&p384_comb_h2)
        leaq    48(%rsp), %rdi
        leaq    384(%rsp), %rsi
        movq    %r12, %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// xAt = sub xU tA
        leaq    144(%rsp), %rdi
        leaq    0(%rbx), %rsi
        leaq    336(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// yU = dot sA W3_ mA xAt
        leaq    48(%rbx), %rdi
        leaq    0(%rsp), %rsi
        leaq    288(%rsp), %rdx
        leaq    240(%rsp), %rcx
        leaq    144(%rsp), %r8
        CFI_CALL(Lp384_jscalarmulbase_dot)
// mB2 = sqr mB
        leaq    0(%rsp), %rdi
        leaq    192(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmulbase_sqr)
// xB0 = sub mB2 tB
        leaq    144(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// xV = sub xB0 tB
        leaq    96(%rbx), %rdi
        leaq    144(%rsp), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// xBt = sub xV tB
        leaq    0(%rsp), %rdi
        leaq    96(%rbx), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// yV = dot sB W3_ mB xBt
        leaq    144(%rbx), %rdi
        leaq    48(%rsp), %rsi
        leaq    288(%rsp), %rdx
        leaq    192(%rsp), %rcx
        leaq    0(%rsp), %r8
        CFI_CALL(Lp384_jscalarmulbase_dot)
        CFI_INC_RSP(480)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmulbase_begin)

// ****************************************************************************
// Local routine: one column (ARM's p384_comb_stage0 and p384_comb_stage1),
// updating the state. Arguments: %rdi = the state (xU, yU, xV, yV, W),
// %rsi = the four entries of the column, %rdx = h2.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmulbase_column)

Lp384_jscalarmulbase_column:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_DEC_RSP(768)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
// eA = sub v1 v0
        leaq    0(%rsp), %rdi
        leaq    1200(%rbp), %rsi
        leaq    48(%rbp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// eB = sub v3 v2
        leaq    48(%rsp), %rdi
        leaq    3504(%rbp), %rsi
        leaq    2352(%rbp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// sA0 = add v0 v1
        leaq    96(%rsp), %rdi
        leaq    48(%rbp), %rsi
        leaq    1200(%rbp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_add)
// sB0 = add v2 v3
        leaq    144(%rsp), %rdi
        leaq    2352(%rbp), %rsi
        leaq    3504(%rbp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_add)
// d0 = sub x1 x0
        leaq    192(%rsp), %rdi
        leaq    1152(%rbp), %rsi
        leaq    0(%rbp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// d1 = sub x3 x2
        leaq    240(%rsp), %rdi
        leaq    3456(%rbp), %rsi
        leaq    2304(%rbp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// d = sub xV xU
        leaq    288(%rsp), %rdi
        leaq    96(%rbx), %rsi
        leaq    0(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// ee = sub yV yU
        leaq    336(%rsp), %rdi
        leaq    144(%rbx), %rsi
        leaq    48(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// sU = add xU xV
        leaq    384(%rsp), %rdi
        leaq    0(%rbx), %rsi
        leaq    96(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmulbase_add)
// x01 = add x0 x1
        leaq    432(%rsp), %rdi
        leaq    0(%rbp), %rsi
        leaq    1152(%rbp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_add)
// x23 = add x2 x3
        leaq    480(%rsp), %rdi
        leaq    2304(%rbp), %rsi
        leaq    3456(%rbp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_add)
// sY = add yU yV
        leaq    528(%rsp), %rdi
        leaq    48(%rbx), %rsi
        leaq    144(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmulbase_add)
// g = mul d0 d1
        leaq    576(%rsp), %rdi
        leaq    192(%rsp), %rsi
        leaq    240(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// Z = mul W d
        leaq    624(%rsp), %rdi
        leaq    192(%rbx), %rsi
        leaq    288(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// sA = sub sA0 (&p384_comb_h2)
        leaq    672(%rsp), %rdi
        leaq    96(%rsp), %rsi
        movq    %r12, %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// sB = sub sB0 (&p384_comb_h2)
        leaq    96(%rsp), %rdi
        leaq    144(%rsp), %rsi
        movq    %r12, %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// lA = mul d1 Z
        leaq    144(%rsp), %rdi
        leaq    240(%rsp), %rsi
        leaq    624(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// lB = mul d0 Z
        leaq    240(%rsp), %rdi
        leaq    192(%rsp), %rsi
        leaq    624(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// Q = mul d g
        leaq    192(%rsp), %rdi
        leaq    288(%rsp), %rsi
        leaq    576(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// mR = mul ee g
        leaq    288(%rsp), %rdi
        leaq    336(%rsp), %rsi
        leaq    576(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// mA = mul lA eA
        leaq    336(%rsp), %rdi
        leaq    144(%rsp), %rsi
        leaq    0(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// mB = mul lB eB
        leaq    0(%rsp), %rdi
        leaq    240(%rsp), %rsi
        leaq    48(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// W' = mul W Q
        leaq    48(%rsp), %rdi
        leaq    192(%rbx), %rsi
        leaq    192(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// Q2_ = sqr Q
        leaq    144(%rsp), %rdi
        leaq    192(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmulbase_sqr)
// f0 = half Q2_
        leaq    240(%rsp), %rdi
        leaq    144(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmulbase_half)
// f1 = mul Q f0
        leaq    144(%rsp), %rdi
        leaq    192(%rsp), %rsi
        leaq    240(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// tR1 = mul sU f0
        leaq    192(%rsp), %rdi
        leaq    384(%rsp), %rsi
        leaq    240(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// W2_ = sqr W'
        leaq    240(%rsp), %rdi
        leaq    48(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmulbase_sqr)
// mA2 = sqr mA
        leaq    384(%rsp), %rdi
        leaq    336(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmulbase_sqr)
// W3_ = mul W' W2_
        leaq    576(%rsp), %rdi
        leaq    48(%rsp), %rsi
        leaq    240(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// tA = mul x01 W2_
        leaq    624(%rsp), %rdi
        leaq    432(%rsp), %rsi
        leaq    240(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// tB = mul x23 W2_
        leaq    432(%rsp), %rdi
        leaq    480(%rsp), %rsi
        leaq    240(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// xA0 = sub mA2 tA
        leaq    240(%rsp), %rdi
        leaq    384(%rsp), %rsi
        leaq    624(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// xA = sub xA0 tA
        leaq    384(%rsp), %rdi
        leaq    240(%rsp), %rsi
        leaq    624(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// xAt = sub xA tA
        leaq    240(%rsp), %rdi
        leaq    384(%rsp), %rsi
        leaq    624(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// mB2 = sqr mB
        leaq    480(%rsp), %rdi
        leaq    0(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmulbase_sqr)
// yA = dot sA W3_ mA xAt
        leaq    624(%rsp), %rdi
        leaq    672(%rsp), %rsi
        leaq    576(%rsp), %rdx
        leaq    336(%rsp), %rcx
        leaq    240(%rsp), %r8
        CFI_CALL(Lp384_jscalarmulbase_dot)
// mR2 = sqr mR
        leaq    240(%rsp), %rdi
        leaq    288(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmulbase_sqr)
// xB0 = sub mB2 tB
        leaq    336(%rsp), %rdi
        leaq    480(%rsp), %rsi
        leaq    432(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// xR0 = sub mR2 tR1
        leaq    480(%rsp), %rdi
        leaq    240(%rsp), %rsi
        leaq    192(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// xB = sub xB0 tB
        leaq    240(%rsp), %rdi
        leaq    336(%rsp), %rsi
        leaq    432(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// xR = sub xR0 tR1
        leaq    336(%rsp), %rdi
        leaq    480(%rsp), %rsi
        leaq    192(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// xBt = sub xB tB
        leaq    480(%rsp), %rdi
        leaq    240(%rsp), %rsi
        leaq    432(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// xRt = sub xR tR1
        leaq    432(%rsp), %rdi
        leaq    336(%rsp), %rsi
        leaq    192(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// a = sub xA xR
        leaq    192(%rsp), %rdi
        leaq    384(%rsp), %rsi
        leaq    336(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// b = sub xB xR
        leaq    672(%rsp), %rdi
        leaq    240(%rsp), %rsi
        leaq    336(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// nAR = nadd xA xR
        leaq    720(%rsp), %rdi
        leaq    384(%rsp), %rsi
        leaq    336(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_nadd)
// nBR = nadd xB xR
        leaq    384(%rsp), %rdi
        leaq    240(%rsp), %rsi
        leaq    336(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_nadd)
// yB = dot sB W3_ mB xBt
        leaq    240(%rsp), %rdi
        leaq    96(%rsp), %rsi
        leaq    576(%rsp), %rdx
        leaq    0(%rsp), %rcx
        leaq    480(%rsp), %r8
        CFI_CALL(Lp384_jscalarmulbase_dot)
// yR = dot mR xRt f1 sY
        leaq    0(%rsp), %rdi
        leaq    288(%rsp), %rsi
        leaq    432(%rsp), %rdx
        leaq    144(%rsp), %rcx
        leaq    528(%rsp), %r8
        CFI_CALL(Lp384_jscalarmulbase_dot)
// PP = mul a b
        leaq    96(%rsp), %rdi
        leaq    192(%rsp), %rsi
        leaq    672(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// f1n = sqr PP
        leaq    144(%rsp), %rdi
        leaq    96(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmulbase_sqr)
// W' = mul W PP
        leaq    192(%rbx), %rdi
        leaq    48(%rsp), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// dA = sub yR yA
        leaq    48(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    624(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// dB = sub yR yB
        leaq    288(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    240(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// mU = mul dA b
        leaq    240(%rsp), %rdi
        leaq    48(%rsp), %rsi
        leaq    672(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// mV = mul dB a
        leaq    48(%rsp), %rdi
        leaq    288(%rsp), %rsi
        leaq    192(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// n1 = mul xR f1n
        leaq    192(%rsp), %rdi
        leaq    336(%rsp), %rsi
        leaq    144(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// P3 = mul PP f1n
        leaq    288(%rsp), %rdi
        leaq    96(%rsp), %rsi
        leaq    144(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// xU = dot nAR f1n mU mU
        leaq    0(%rbx), %rdi
        leaq    720(%rsp), %rsi
        leaq    144(%rsp), %rdx
        leaq    240(%rsp), %rcx
        leaq    240(%rsp), %r8
        CFI_CALL(Lp384_jscalarmulbase_dot)
// xV = dot nBR f1n mV mV
        leaq    96(%rbx), %rdi
        leaq    384(%rsp), %rsi
        leaq    144(%rsp), %rdx
        leaq    48(%rsp), %rcx
        leaq    48(%rsp), %r8
        CFI_CALL(Lp384_jscalarmulbase_dot)
// nUn = sub n1 xU
        leaq    96(%rsp), %rdi
        leaq    192(%rsp), %rsi
        leaq    0(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// nVn = sub n1 xV
        leaq    144(%rsp), %rdi
        leaq    192(%rsp), %rsi
        leaq    96(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// yU = dot yR P3 mU nUn
        leaq    48(%rbx), %rdi
        leaq    0(%rsp), %rsi
        leaq    288(%rsp), %rdx
        leaq    240(%rsp), %rcx
        leaq    96(%rsp), %r8
        CFI_CALL(Lp384_jscalarmulbase_dot)
// yV = dot yR P3 mV nVn
        leaq    144(%rbx), %rdi
        leaq    0(%rsp), %rsi
        leaq    288(%rsp), %rdx
        leaq    48(%rsp), %rcx
        leaq    144(%rsp), %r8
        CFI_CALL(Lp384_jscalarmulbase_dot)
        CFI_INC_RSP(768)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmulbase_column)

// ****************************************************************************
// Local routine: the final addition (ARM's p384_comb_last) of the two
// points of the state. Arguments: %rdi = the output (X, Y, Z), %rsi = the
// state.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmulbase_last)

Lp384_jscalarmulbase_last:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_DEC_RSP(344)
        movq    %rdi, %rbp
        movq    %rsi, %rbx
// d = sub xV xU
        leaq    0(%rsp), %rdi
        leaq    96(%rbx), %rsi
        leaq    0(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// e = sub yV yU
        leaq    48(%rsp), %rdi
        leaq    144(%rbx), %rsi
        leaq    48(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// sU = add xU xV
        leaq    96(%rsp), %rdi
        leaq    0(%rbx), %rsi
        leaq    96(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmulbase_add)
// sY = add yU yV
        leaq    144(%rsp), %rdi
        leaq    48(%rbx), %rsi
        leaq    144(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmulbase_add)
// q = sqr d
        leaq    192(%rsp), %rdi
        leaq    0(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmulbase_sqr)
// ZZ = mul W d
        leaq    96(%rbp), %rdi
        leaq    192(%rbx), %rsi
        leaq    0(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// e2 = sqr e
        leaq    240(%rsp), %rdi
        leaq    48(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmulbase_sqr)
// u = mul d sY
        leaq    288(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    144(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// c = half q
        leaq    0(%rsp), %rdi
        leaq    192(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmulbase_half)
// t1 = mul c sU
        leaq    144(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// oo = mul u c
        leaq    96(%rsp), %rdi
        leaq    288(%rsp), %rsi
        leaq    0(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// X0_ = sub e2 t1
        leaq    0(%rsp), %rdi
        leaq    240(%rsp), %rsi
        leaq    144(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// XX = sub X0_ t1
        leaq    0(%rbp), %rdi
        leaq    0(%rsp), %rsi
        leaq    144(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// Xt = sub XX t1
        leaq    0(%rsp), %rdi
        leaq    0(%rbp), %rsi
        leaq    144(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_sub)
// Y0 = mul e Xt
        leaq    144(%rsp), %rdi
        leaq    48(%rsp), %rsi
        leaq    0(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_mul)
// YY = add Y0 oo
        leaq    48(%rbp), %rdi
        leaq    144(%rsp), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmulbase_add)
        CFI_INC_RSP(344)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmulbase_last)

// ****************************************************************************
// Local copy of bignum_mul_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmulbase_mul)

Lp384_jscalarmulbase_mul:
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
        movq    %r8, %rax
        shlq    $32, %rax
        movq    %r9, %rbx
        shldq   $32, %r8, %rbx
        movq    %r10, %rcx
        shldq   $32, %r9, %rcx
        movq    %r11, %rdx
        shldq   $32, %r10, %rdx
        movq    %r12, %rbp
        shldq   $32, %r11, %rbp
        movq    %r13, %rsi
        shldq   $32, %r12, %rsi
        movq    %r13, %r14
        shrq    $32, %r14
        xorl    %r15d, %r15d
        subq    %rax, %r15
        sbbq    %rbx, %rax
        sbbq    %rcx, %rbx
        sbbq    %rdx, %rcx
        sbbq    %rbp, %rdx
        sbbq    %rsi, %rbp
        sbbq    %r14, %rsi
        sbbq    $0, %r14
        addq    (%rsp), %r15
        adcq    8(%rsp), %rax
        adcq    16(%rsp), %rbx
        adcq    24(%rsp), %rcx
        adcq    32(%rsp), %rdx
        adcq    40(%rsp), %rbp
        adcq    $1, %rsi
        adcq    $0, %r14
        addq    %r8, %r15
        adcq    %r9, %rax
        adcq    %r10, %rbx
        adcq    %r11, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %rbp
        adcq    $0, %rsi
        adcq    $0, %r14
        addq    %r8, %rbx
        adcq    %r9, %rcx
        adcq    %r10, %rdx
        adcq    %r11, %rbp
        adcq    %r12, %rsi
        adcq    %r13, %r14
        movl    $0, %r8d
        adcq    %r8, %r8
        movq    %rsi, %r9
        shlq    $32, %r9
        movq    %r14, %r10
        shldq   $32, %rsi, %r10
        movq    %r8, %r11
        shldq   $32, %r14, %r11
        xorl    %r12d, %r12d
        subq    %r9, %r12
        sbbq    %r10, %r9
        sbbq    %r11, %r10
        sbbq    $0, %r11
        addq    %rsi, %r12
        adcq    %r14, %r9
        adcq    %r8, %r10
        adcq    $0, %r11
        addq    %rsi, %r10
        adcq    %r14, %r11
        adcq    $0, %r8
        addq    %r12, %r15
        adcq    %r9, %rax
        adcq    %r10, %rbx
        adcq    %r11, %rcx
        adcq    %r8, %rdx
        adcq    $0, %rbp
        movl    $0, %r13d
        adcq    $-1, %r13
        movq    $0xffffffff00000001, %r9
        andq    %r13, %r9
        movl    %r13d, %r10d
        movq    %r13, %r11
        negq    %r11
        subq    %r9, %r15
        sbbq    %r10, %rax
        sbbq    %r11, %rbx
        sbbq    $0, %rcx
        sbbq    $0, %rdx
        sbbq    $0, %rbp
        movq    %r15, (%rdi)
        movq    %rax, 8(%rdi)
        movq    %rbx, 16(%rdi)
        movq    %rcx, 24(%rdi)
        movq    %rdx, 32(%rdi)
        movq    %rbp, 40(%rdi)
        CFI_INC_RSP(48)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmulbase_mul)

// ****************************************************************************
// Local copy of bignum_sqr_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmulbase_sqr)

Lp384_jscalarmulbase_sqr:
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
        movq    %r8, %rax
        shlq    $32, %rax
        movq    %r9, %rbx
        shldq   $32, %r8, %rbx
        movq    %r10, %rcx
        shldq   $32, %r9, %rcx
        movq    %r11, %rdx
        shldq   $32, %r10, %rdx
        movq    %r12, %rbp
        shldq   $32, %r11, %rbp
        movq    %r13, %rsi
        shldq   $32, %r12, %rsi
        movq    %r13, %r14
        shrq    $32, %r14
        xorl    %r15d, %r15d
        subq    %rax, %r15
        sbbq    %rbx, %rax
        sbbq    %rcx, %rbx
        sbbq    %rdx, %rcx
        sbbq    %rbp, %rdx
        sbbq    %rsi, %rbp
        sbbq    %r14, %rsi
        sbbq    $0, %r14
        addq    (%rsp), %r15
        adcq    8(%rsp), %rax
        adcq    16(%rsp), %rbx
        adcq    24(%rsp), %rcx
        adcq    32(%rsp), %rdx
        adcq    40(%rsp), %rbp
        adcq    $1, %rsi
        adcq    $0, %r14
        addq    %r8, %r15
        adcq    %r9, %rax
        adcq    %r10, %rbx
        adcq    %r11, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %rbp
        adcq    $0, %rsi
        adcq    $0, %r14
        addq    %r8, %rbx
        adcq    %r9, %rcx
        adcq    %r10, %rdx
        adcq    %r11, %rbp
        adcq    %r12, %rsi
        adcq    %r13, %r14
        movl    $0, %r8d
        adcq    %r8, %r8
        movq    %rsi, %r9
        shlq    $32, %r9
        movq    %r14, %r10
        shldq   $32, %rsi, %r10
        movq    %r8, %r11
        shldq   $32, %r14, %r11
        xorl    %r12d, %r12d
        subq    %r9, %r12
        sbbq    %r10, %r9
        sbbq    %r11, %r10
        sbbq    $0, %r11
        addq    %rsi, %r12
        adcq    %r14, %r9
        adcq    %r8, %r10
        adcq    $0, %r11
        addq    %rsi, %r10
        adcq    %r14, %r11
        adcq    $0, %r8
        addq    %r12, %r15
        adcq    %r9, %rax
        adcq    %r10, %rbx
        adcq    %r11, %rcx
        adcq    %r8, %rdx
        adcq    $0, %rbp
        movl    $0, %r13d
        adcq    $-1, %r13
        movq    $0xffffffff00000001, %r9
        andq    %r13, %r9
        movl    %r13d, %r10d
        movq    %r13, %r11
        negq    %r11
        subq    %r9, %r15
        sbbq    %r10, %rax
        sbbq    %r11, %rbx
        sbbq    $0, %rcx
        sbbq    $0, %rdx
        sbbq    $0, %rbp
        movq    %r15, (%rdi)
        movq    %rax, 8(%rdi)
        movq    %rbx, 16(%rdi)
        movq    %rcx, 24(%rdi)
        movq    %rdx, 32(%rdi)
        movq    %rbp, 40(%rdi)
        CFI_INC_RSP(48)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmulbase_sqr)

// ****************************************************************************
// Local copy of bignum_add_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmulbase_add)

Lp384_jscalarmulbase_add:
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

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmulbase_add)

// ****************************************************************************
// Local copy of bignum_sub_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmulbase_sub)

Lp384_jscalarmulbase_sub:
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

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmulbase_sub)

// ****************************************************************************
// Local copy of bignum_half_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmulbase_half)

Lp384_jscalarmulbase_half:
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

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmulbase_half)

// ****************************************************************************
// Local routine: z = p_384 - (x + y) if x + y <= p_384, else
// 2 * p_384 - (x + y), for x, y < p_384 (so 0 <= z <= p_384).
// Arguments: %rdi = z, %rsi = x, %rdx = y.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmulbase_nadd)

Lp384_jscalarmulbase_nadd:
        CFI_START
        movq    0(%rsi), %rax
        addq    0(%rdx), %rax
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
        sbbq    %rsi, %rsi
        movq    $0x00000000ffffffff, %rdx
        subq    %rax, %rdx
        movq    $0xffffffff00000000, %rax
        sbbq    %rcx, %rax
        movq    $0xfffffffffffffffe, %rcx
        sbbq    %r8, %rcx
        movq    $-1, %r8
        sbbq    %r9, %r8
        movq    $-1, %r9
        sbbq    %r10, %r9
        movq    $-1, %r10
        sbbq    %r11, %r10
        sbbq    $0, %rsi
        movl    $0xffffffff, %r11d
        andq    %rsi, %r11
        xorl    %esi, %esi
        subq    %r11, %rsi
        subq    %rsi, %rdx
        movq    %rdx, (%rdi)
        sbbq    %r11, %rax
        movq    %rax, 8(%rdi)
        sbbq    %rdx, %rdx
        andq    %rsi, %r11
        negq    %rdx
        sbbq    %r11, %rcx
        movq    %rcx, 16(%rdi)
        sbbq    $0, %r8
        movq    %r8, 24(%rdi)
        sbbq    $0, %r9
        movq    %r9, 32(%rdi)
        sbbq    $0, %r10
        movq    %r10, 40(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmulbase_nadd)

// ****************************************************************************
// Local routine: z = (a * b + c * d) MOD p_384 for a, b, c, d < 2^384, with
// one reduction. Arguments: %rdi = z, %rsi = a, %rdx = b, %rcx = c, %r8 = d.
// The two 12-word products are formed as in bignum_mul_p384 and added; the
// top bit h of the sum (bit 768) is folded in as h * c^2 where c = 2^384 -
// p_384 (no carry out since a * b + c * d < 2^769 - 2^386 + 2), and the
// 768-bit result is reduced by the code of bignum_mul_p384.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmulbase_dot)

Lp384_jscalarmulbase_dot:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(160)
        movq    %rcx, 96(%rsp)
        movq    %r8, 104(%rsp)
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
        movq    %r8, 48(%rsp)
        movq    %r9, 56(%rsp)
        movq    %r10, 64(%rsp)
        movq    %r11, 72(%rsp)
        movq    %r12, 80(%rsp)
        movq    %r13, 88(%rsp)
        movq    96(%rsp), %rsi
        movq    104(%rsp), %rcx
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        movq    %r8, 112(%rsp)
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
        movq    %r9, 120(%rsp)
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
        movq    %r10, 128(%rsp)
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
        movq    %r11, 136(%rsp)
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
        movq    %r12, 144(%rsp)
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
        movq    %r13, 152(%rsp)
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
        movq    0(%rsp), %rax
        addq    112(%rsp), %rax
        movq    %rax, 0(%rsp)
        movq    8(%rsp), %rax
        adcq    120(%rsp), %rax
        movq    %rax, 8(%rsp)
        movq    16(%rsp), %rax
        adcq    128(%rsp), %rax
        movq    %rax, 16(%rsp)
        movq    24(%rsp), %rax
        adcq    136(%rsp), %rax
        movq    %rax, 24(%rsp)
        movq    32(%rsp), %rax
        adcq    144(%rsp), %rax
        movq    %rax, 32(%rsp)
        movq    40(%rsp), %rax
        adcq    152(%rsp), %rax
        movq    %rax, 40(%rsp)
        adcq    48(%rsp), %r8
        adcq    56(%rsp), %r9
        adcq    64(%rsp), %r10
        adcq    72(%rsp), %r11
        adcq    80(%rsp), %r12
        adcq    88(%rsp), %r13
        sbbq    %r14, %r14
        movq    $0xfffffffe00000001, %rax
        andq    %r14, %rax
        movq    $0x0000000200000000, %rbx
        andq    %r14, %rbx
        movq    $0xfffffffe00000000, %rbp
        andq    %r14, %rbp
        movq    $0x0000000200000000, %r15
        andq    %r14, %r15
        andl    $1, %r14d
        addq    %rax, (%rsp)
        adcq    %rbx, 8(%rsp)
        adcq    %rbp, 16(%rsp)
        adcq    %r15, 24(%rsp)
        adcq    %r14, 32(%rsp)
        adcq    $0,  40(%rsp)
        adcq    $0, %r8
        adcq    $0, %r9
        adcq    $0, %r10
        adcq    $0, %r11
        adcq    $0, %r12
        adcq    $0, %r13
        movq    %r8, %rax
        shlq    $32, %rax
        movq    %r9, %rbx
        shldq   $32, %r8, %rbx
        movq    %r10, %rcx
        shldq   $32, %r9, %rcx
        movq    %r11, %rdx
        shldq   $32, %r10, %rdx
        movq    %r12, %rbp
        shldq   $32, %r11, %rbp
        movq    %r13, %rsi
        shldq   $32, %r12, %rsi
        movq    %r13, %r14
        shrq    $32, %r14
        xorl    %r15d, %r15d
        subq    %rax, %r15
        sbbq    %rbx, %rax
        sbbq    %rcx, %rbx
        sbbq    %rdx, %rcx
        sbbq    %rbp, %rdx
        sbbq    %rsi, %rbp
        sbbq    %r14, %rsi
        sbbq    $0, %r14
        addq    (%rsp), %r15
        adcq    8(%rsp), %rax
        adcq    16(%rsp), %rbx
        adcq    24(%rsp), %rcx
        adcq    32(%rsp), %rdx
        adcq    40(%rsp), %rbp
        adcq    $1, %rsi
        adcq    $0, %r14
        addq    %r8, %r15
        adcq    %r9, %rax
        adcq    %r10, %rbx
        adcq    %r11, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %rbp
        adcq    $0, %rsi
        adcq    $0, %r14
        addq    %r8, %rbx
        adcq    %r9, %rcx
        adcq    %r10, %rdx
        adcq    %r11, %rbp
        adcq    %r12, %rsi
        adcq    %r13, %r14
        movl    $0, %r8d
        adcq    %r8, %r8
        movq    %rsi, %r9
        shlq    $32, %r9
        movq    %r14, %r10
        shldq   $32, %rsi, %r10
        movq    %r8, %r11
        shldq   $32, %r14, %r11
        xorl    %r12d, %r12d
        subq    %r9, %r12
        sbbq    %r10, %r9
        sbbq    %r11, %r10
        sbbq    $0, %r11
        addq    %rsi, %r12
        adcq    %r14, %r9
        adcq    %r8, %r10
        adcq    $0, %r11
        addq    %rsi, %r10
        adcq    %r14, %r11
        adcq    $0, %r8
        addq    %r12, %r15
        adcq    %r9, %rax
        adcq    %r10, %rbx
        adcq    %r11, %rcx
        adcq    %r8, %rdx
        adcq    $0, %rbp
        movl    $0, %r13d
        adcq    $-1, %r13
        movq    $0xffffffff00000001, %r9
        andq    %r13, %r9
        movl    %r13d, %r10d
        movq    %r13, %r11
        negq    %r11
        subq    %r9, %r15
        sbbq    %r10, %rax
        sbbq    %r11, %rbx
        sbbq    $0, %rcx
        sbbq    $0, %rdx
        sbbq    $0, %rbp
        movq    %r15, (%rdi)
        movq    %rax, 8(%rdi)
        movq    %rbx, 16(%rdi)
        movq    %rcx, 24(%rdi)
        movq    %rdx, 32(%rdi)
        movq    %rbp, 40(%rdi)
        CFI_INC_RSP(160)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmulbase_dot)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The read-only object p384_jscalarmulbase_table (49392 bytes): the four
// tables (the bytes of ARM's p384_jscalarmulbase_alt_table), then the
// constants of the lookups and h2. Table s (s = 0..3) holds the 128
// entries (x/2, y/2 + H) MOD p_384 described above as byte planes: byte b
// (b = 0..47) of the x part of entry e at 6144 * s + 128 * b + e, and of
// the y part at 24576 + 6144 * s + 128 * b + e. The constants: at KOFF
// the four 32-byte vectors [16 * 2g in all bytes | 16 * (2g + 1) in all
// bytes] (g = 0..3), at C70OFF 32 bytes 0x70, at SHUFOFF the byte
// shuffle of the transposition, at H2OFF h2 = (2^384 - 1) MOD p_384.
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p384_jscalarmulbase_table), %object
.size S2N_BN_SYMBOL(p384_jscalarmulbase_table), 49392
#elif defined(__APPLE__)
.const_data
#endif

        .balign 64
S2N_BN_SYMBOL(p384_jscalarmulbase_table):

// x planes of table 0
        .quad   0x213d0acac85443b5, 0x6ce1af2b6e4bacb9
        .quad   0x11ef8ca67d325f83, 0xbda6b0db30240bf5
        .quad   0x4ba75fa17ebea758, 0x9f4eb1ad8ed904fe
        .quad   0x29a4713e06c6ace8, 0x7f6a84a642bb63a7
        .quad   0xd22d84377191690e, 0xbe44b01ce4b26fe4
        .quad   0x09ca8b05ecf61e78, 0xc0aa5a0723a881af
        .quad   0x352c6963e67bcfdd, 0x0d2d1dad0b41383d
        .quad   0x22b7f7d9e808ade0, 0x575525f2f176882f
        .quad   0x2ffe735a75bae569, 0x43384cd444e49926
        .quad   0x23d2640167caaca2, 0x2e4d3e2e94a3ff66
        .quad   0x977aece3567a7923, 0x2efe69969dbdd40d
        .quad   0xb55ac35b432016ee, 0x7d200227e8b95cdb
        .quad   0xdc4dc6371ce950fd, 0x5283d8ffd0221978
        .quad   0xc26da2b1e8ccc448, 0x7965ab64994858e4
        .quad   0x09c9b3951294e2f4, 0x3c687afb8cf4063c
        .quad   0x4b8b97e82416effc, 0xf3304cb2ea8f5afc
        .quad   0x630a32ae22571d47, 0x7bad87a77ab65cfd
        .quad   0x5bedf55e631a1ffb, 0x5f6b22adbc33f517
        .quad   0xb25e98a355809898, 0x2f1e61542ba31b17
        .quad   0xb461f18f07eb2bec, 0xdae5d7b75f6edc11
        .quad   0x74b4004e857cd024, 0xa79caa077c26deee
        .quad   0xc8823da0f31b7392, 0x1addc6cdec39c230
        .quad   0xe69a441f77999d49, 0xb025cb27ac2363f4
        .quad   0x29361438702c4915, 0xec6054af384c9504
        .quad   0x3229266e8152f01e, 0x611d582fd4220a40
        .quad   0x59bc429048634a31, 0x0bfc38a65c7900d7
        .quad   0xdbd2de3543a94c12, 0xf7a434531f6238be
        .quad   0x9911b43a25ea3314, 0x5fe85e005602294e
        .quad   0xa61c0f912b2f6fbe, 0x0874443ea4fed92a
        .quad   0x4f0d244e4ab6fc37, 0xf90fe5d418c46f6e
        .quad   0x2e133da9eabe85b6, 0x27a31dcaab02f7aa
        .quad   0x3c52819fcf10c1cc, 0x423ec8ce644193fa
        .quad   0xc3e71f05943b6315, 0x8ea04c93ddce7923
        .quad   0x87b32ef1e0b4aa4b, 0xe9d22b24aa744ec9
        .quad   0xe2088ef48dfbe977, 0xe9068bd79e2d17ee
        .quad   0xbde679fcaa3aaba7, 0x8e4fa4feef26ba28
        .quad   0x09760eeb85c4235b, 0xf449a1914401379f
        .quad   0xc26b8e37774eb701, 0x630a036f10aa026f
        .quad   0xe4c5371c5cb2f6fa, 0x9c4c70ee332763dc
        .quad   0xb27872fd3ace5ca6, 0xf9c2ede90353b530
        .quad   0x9e021b37a19f8c2e, 0x2af05416e2ea2352
        .quad   0x7066292ed989c61f, 0x7def9c680fc0aac5
        .quad   0x701574ac35048cd3, 0x3b796944236e567f
        .quad   0x4c8b656306c8f993, 0x7734e4119f251ef8
        .quad   0xfc5cd41a54bc9682, 0x3e9cdf825b4fc09a
        .quad   0x781704de296023d1, 0x8914d48f9c1ac935
        .quad   0x9fde73796476479e, 0x06c798ff313814c6
        .quad   0x9063ed2c9db80504, 0x3748d9683d52e767
        .quad   0xadc9c261e0d98c02, 0x9a43f38854da08c5
        .quad   0x1bddd92c963f76da, 0xd2b7f546d5611fb0
        .quad   0x039556d62ec2b3e6, 0xba9fcd1e7418c177
        .quad   0xbcbb86c23a532856, 0xb0b8e713d9f52e3f
        .quad   0xbb80f2313e2da245, 0xdc8ca4438badc59e
        .quad   0x26b6714b434a995a, 0x8995d314632c9bf6
        .quad   0xaa5fa964d42eb671, 0x679196c08b41926f
        .quad   0xe29802f788e88454, 0x485dab9833fa8714
        .quad   0x48af368604e3bc4a, 0x9763cb4a1d952678
        .quad   0x56ead85f3b3f86a0, 0x7f6dc248b918d750
        .quad   0x19344407fae99685, 0xc02aff797c60cc7b
        .quad   0x06c13dcf20ee3f89, 0x70ac9704bb89fd37
        .quad   0xe1cb257ecba7c494, 0x2603d1238e025ad1
        .quad   0x680ed5228a5085cc, 0x3dd414d219443427
        .quad   0x612632866f7772cb, 0xdd7c5669639bed8a
        .quad   0x207a17736be84e37, 0x01c7c0ed40082de9
        .quad   0x1180550f297b084d, 0x92d6588b3e0ae5a3
        .quad   0x083dbdc00a7c5333, 0x2506f38630c23fd0
        .quad   0xf18f617ffbc35fd9, 0x87ed28f650c1aca6
        .quad   0x58f04c8e056f43e0, 0xc2754825cfc004e2
        .quad   0xb3689da622dd9171, 0x7ae12845ec6d2bf1
        .quad   0x3d1dec153ec8f07c, 0x08ed1bf9d501b787
        .quad   0xf6a470e68077425b, 0xa3458f9745bc7eb6
        .quad   0x9f34f4303c1203eb, 0x11e43362f30bf375
        .quad   0x1b5be49660e70eea, 0xa946d7a689d65ead
        .quad   0x52a490e4989b860b, 0x787929496b184f94
        .quad   0xdb67c22d4f50ce7e, 0xb2c6129b84363a61
        .quad   0xcff65b8def8b7948, 0x4c2ab682d18b824d
        .quad   0xb1c4cfc158c9ff5e, 0x4f83cc2a8ee36f3c
        .quad   0x7c7a3c4d4197d4ca, 0x41951e9bbe227bd4
        .quad   0xbe4b5103d65c5861, 0xd8358afa81acd259
        .quad   0xcd0c4b072801db9e, 0x8fe263914fc379cc
        .quad   0x32304d7c2c7af80e, 0x390379ec16640bd4
        .quad   0xdab01d4debf9c192, 0xb5b0e7317198dd9b
        .quad   0x34d04ae2a4910b5d, 0xa3fec65990a12995
        .quad   0x487398e916cb28ea, 0x04dd567fa9c8dd8a
        .quad   0xf88cae0e988c30cf, 0x49de1abbbb76b0d9
        .quad   0xed4e40c7be149477, 0x07d23321e21f993c
        .quad   0x3e09a6b4f55021dd, 0xbc18b4f17ad1dd34
        .quad   0xe736f6f002a43d7f, 0x942a8bf080ba663d
        .quad   0x42593b38109be7e3, 0x5b974b303b809260
        .quad   0xefd8fbc7a72f57eb, 0xc5873f407f8d85e3
        .quad   0x1eb5ed2e4c81c353, 0x9ff7aef8a4926138
        .quad   0xe6b463b115a475e8, 0x14d77822817a219f
        .quad   0x180489c2eac641c0, 0x8a97c328a554cc2d
        .quad   0x101280e524111155, 0xefd05878e61a8697
        .quad   0x40801ab91a9b7d08, 0x6bfbf5b3c9041651
        .quad   0x730b7dca7101bbb9, 0xddc999fc0383831a
        .quad   0x03dc942e8870eb93, 0x0931037e40beca7f
        .quad   0xb5ddabf499a00a88, 0xe9c3e127d0abe62c
        .quad   0xc01b5ac1a686c2d2, 0xa9b15e2b6684ad06
        .quad   0x46bba4585cf31522, 0xce4a9dcc3b862b4f
        .quad   0x54b8a8841756fa41, 0x32fc47da60d43356
        .quad   0x987a6ea4108a301b, 0xac28162ad856ec42
        .quad   0x7ceeb4ddee5750dd, 0xfc1234eb2251b950
        .quad   0xc78e72acc0d777b7, 0x5fae6f0ec86dbdb8
        .quad   0xe53331fb55c4413c, 0x3fce2e44fb2db063
        .quad   0xbc3423f5e346f024, 0xf48b9fe03610a523
        .quad   0x9f3f2eb29afa77a6, 0x506bef67ae759f94
        .quad   0x82692d7d9e8f4489, 0x24a54d4f2d4ec40a
        .quad   0x0315dd10d5195f4d, 0x1826b7a59be13b2c
        .quad   0x7cfea10c7b7118cb, 0x87d99f5d2e22f296
        .quad   0xc1292533d92fdfd5, 0x66d3b01e6c748838
        .quad   0x2ca86f166b20e1fc, 0x756e1069856386ca
        .quad   0xd34f4fd416f6d2b4, 0x55b1109092bfac3d
        .quad   0x69781ecd75f636c5, 0x5e49c54ea9f9a6f5
        .quad   0x89e634a736275745, 0x246031e60a4eb8b0
        .quad   0xb4b1383f21397934, 0x07f382aadc27b79e
        .quad   0x038390d7e299bce7, 0xd4a211fd50bd2d03
        .quad   0x0995a03dff621405, 0x6da34f86cd5b74b4
        .quad   0x033e297a3f9497fc, 0x9e98058f647be7de
        .quad   0x04e2a28fe09f7112, 0xfa1818ccdbe514c2
        .quad   0xecdca27306f7fc0d, 0x924a1ffb15cd05a6
        .quad   0x3545a28b11da1087, 0x6b1274c3ac9b219a
        .quad   0xbf0bf2069a9f3718, 0xd3cce9436ada3f85
        .quad   0x26f1883f54713816, 0xd234662d3ea30a63
        .quad   0x8ba661af40917614, 0x8459ee25f74f1a4c
        .quad   0xf4e01e49e9c990fd, 0x98b204bb9a660333
        .quad   0xb8295a95a839cadc, 0x070fe1a276a53b72
        .quad   0xc01fb57a15737fb6, 0x6f379b7286b76211
        .quad   0xcc46513d13150daa, 0x1f206c77593e9a83
        .quad   0x47dda052910cec99, 0xcabbd7b727ea684d
        .quad   0x8f27657ba4a29632, 0x962bf3341a9e5d28
        .quad   0x10096b1f6dbc631a, 0x4d7655a76f4c4f2b
        .quad   0x06cb56f82d0cf134, 0x7492cffda06c4f18
        .quad   0x140e21e125795020, 0x6a7fab3871b77d68
        .quad   0x5322d0024d1b7979, 0x60adaa9bd8eda0bb
        .quad   0x100c68afe46d162a, 0x19636c770bb40796
        .quad   0x02b6751de7dd183f, 0x72107bcd595e652b
        .quad   0xc88d028a4b137060, 0xc416d57a2672287d
        .quad   0x7442ed83e3944275, 0x6305f7e53511a82a
        .quad   0x155fab2bd2bb6b2f, 0xf63d4d2ed9ee7a54
        .quad   0x1637c24137c69840, 0xca52718d2c5c9b93
        .quad   0x9cb045f34d716fc4, 0x623cd171539e097b
        .quad   0x59665837e16feaa2, 0x91632ce2d86cbd7d
        .quad   0xa1a5a35bb34146ec, 0xe205dfad460a025f
        .quad   0x2befa97dadca960c, 0x83122829906f5594
        .quad   0xaec567a3fd426d1f, 0x7c6b9535f63246d6
        .quad   0xe21c78f1d3516c83, 0xa57afe3ad67043f7
        .quad   0x4069d650b1052dee, 0xa2a10bd50534485d
        .quad   0xa856e1aeeb1b9c7d, 0x36c0dcafeeb5524c
        .quad   0x709aadc86cebf7ce, 0x94e9a9b9732630c9
        .quad   0x8db773473b13fe0d, 0xb154bab42e1a37dd
        .quad   0x9a6cfc158699c62d, 0xcff80ff670a0dcd3
        .quad   0x3286d75805b335a7, 0x9ce6cf1752950363
        .quad   0x9cbcd4fe26dee9b4, 0x893633ad3de08d7b
        .quad   0x1e602726897b86b7, 0x779778b2e74aeede
        .quad   0x909f632cca94a4e2, 0xe2a27cc227a128ad
        .quad   0x1d3cacb548b95833, 0xab084127449ce9da
        .quad   0xb767fcd792add494, 0xd812cf55fc2b036f
        .quad   0xc3bedece902e2717, 0xa7e2f8fb12f208e6
        .quad   0xcfb441019201f6ee, 0xc31f29d279d3ca7f
        .quad   0x0ffd94440921bbe1, 0xf40ac2c39485658a
        .quad   0xff73a4a04f60a6bc, 0x5a1a8794eb604b7d
        .quad   0x0e7fc5ea61aee5bc, 0x68dcc7aad3053ff0
        .quad   0xda4e48664e0a12f9, 0x385d3672166d02e5
        .quad   0xc016c543205b1730, 0x5d25061f64b8ee00
        .quad   0x05c3041a83a3768f, 0xf22d6ed169082739
        .quad   0xf5b1276daed51c35, 0x6b4e7fb746d3f71b
        .quad   0x4fa7c1ca9e50bb6d, 0x3018f0a034005da5
        .quad   0xd450bf4ab8a94e33, 0xf2d4f8e762914528
        .quad   0x41e19aa38aad59bf, 0x32cd609b0b89b074
        .quad   0x48f3df97b24a67da, 0x89bc95a2f5f688fc
        .quad   0x2bd7269340a08e64, 0x3706fd7be447690f
        .quad   0x0c5d6c0a671450b7, 0x7c0e7befc55215f9
        .quad   0x7abb6df71f5282f4, 0xf56c1b58941dd3d1
        .quad   0x9ad3c29b13c2eb26, 0x9801bc17b78422e9
        .quad   0x9715724fe7b91aa6, 0xf083cfdf6851d3f5
        .quad   0x6f2ac934879bec41, 0xc43dae1334ff49e2
        .quad   0x0810b0099776897f, 0xf68974620de06fd8
        .quad   0x1df8f47784009612, 0x5dae523ea9cb8739
        .quad   0x5ba74e4843086024, 0x6b4c90ed7608a046
        .quad   0x3db3ad5b4d55bbe2, 0x1528cad677a4f435
        .quad   0xd57e245e025e051a, 0x919ea012658fd406
        .quad   0xffc293212c047172, 0x60603f8c2b8589f6
        .quad   0x579e08b1f44d8622, 0xbea57c2a9a1c380d
        .quad   0x96fc65391148a060, 0x513b4682c16eaad4
        .quad   0x486903cfbf40e3eb, 0x18b423f31e73aeff
        .quad   0x7781e374455f5cd9, 0x2239635b061c2eaa
        .quad   0xc289dfcc4502cc6f, 0xd701ba73a60fe951
        .quad   0x84e8ba70d0cbcb3a, 0x118f6b6660d1c1d7
        .quad   0xa225e8a7a0086370, 0x347c08f789a0f81d
        .quad   0xa096ee3bd8effea4, 0x5d97483d6673ea3d
        .quad   0x6a7aa021b09ea1d3, 0xc909acac2990d770
        .quad   0xff4e37ffa1e2e9d3, 0x839ccc9101e1ce53
        .quad   0x2541c5b8b4791964, 0xf4759baf25e58b78
        .quad   0x27b4d2e5ff525416, 0x710f9a036a3f0c42
        .quad   0x5d6852395cec6271, 0x7e8e0b928c6761a3
        .quad   0x50bc517f010adab1, 0x88d7f3689307e58f
        .quad   0xd4e53abd81851a0d, 0x00e67a2896d23052
        .quad   0x26e0957083a87939, 0x7dd0f59bb56b1d24
        .quad   0x7e6d88b1802fd44a, 0x55d0e3f87da26410
        .quad   0xd43da995bcdfa748, 0xd9ee20d6ae1dee74
        .quad   0x66c279cd5177ce6f, 0x63f53033540d92ed
        .quad   0x90ec09dbcb0845b6, 0xc73916da9e0f393f
        .quad   0xef595dbd4c2374e3, 0xf1cb8a52c1469226
        .quad   0xeaaec221130e3b65, 0x400e50b74d67b10e
        .quad   0x8034cdcfd42de451, 0x7dc9ccd9cd85acce
        .quad   0x0919bd05e037b40a, 0xac81dc9f2cdd6cde
        .quad   0xb9c3b3180ffafe13, 0x808966f119f82574
        .quad   0x59a647038e731ddb, 0x1dd47c43e973415b
        .quad   0x17fd4b8f2f2ec91b, 0x20677727ff2fd8c6
        .quad   0x7000b4ebba7a3002, 0x41a050524d93f095
        .quad   0xce982e67dad5564f, 0x282c83f045499643
        .quad   0xabc2b4b0323178c7, 0x18c580724c55fac1
        .quad   0xfbca63046f6e2c73, 0xacc5cb2b02285939
        .quad   0xc902f046b18c2ba3, 0x97564bdc2f5f74ea
        .quad   0x92f2d2ca938f1cd9, 0x63935acd0d718c47
        .quad   0x4a404d5a4162a8de, 0xac0595e652c93a8b
        .quad   0x1901234e6094dd0e, 0x11482996617e955f
        .quad   0x9b2b7ca1cb4f80ff, 0x34fcedf1968c9233
        .quad   0x44cbc0c8bbe040be, 0x798151cf5f596181
        .quad   0xe567ea8ab6dc4de4, 0xa52bcbcfef49671b
        .quad   0x308aa2802409783b, 0x670809b142eda383
        .quad   0x62671e9dda129241, 0xe74eaa3237b4261d
        .quad   0x3882637ced980fe2, 0xefa4bafeda03b17e
        .quad   0xa5fb4cf7a43ee0ec, 0x8786b5d0d4300e4d
        .quad   0x7cf031d2e31edbb7, 0xaba71713f3ca8d14
        .quad   0x64e9e5ba5cbacba0, 0xc01e42d62211f275
        .quad   0x0e80d26f091fc81b, 0xd37ed3c0ae6d6a50
        .quad   0xacacf88961384de8, 0x7c56301ff06ced24
        .quad   0xfb13df57b37f753a, 0x6c071529a521839c
        .quad   0x783533d351f91afe, 0x652bd107008155e1
        .quad   0xbb7e010658bb41c3, 0x5985f4ba5b91373f
        .quad   0x335a76bef75dd23f, 0x7946bcc3c2c847e1
        .quad   0x412cc7307fb9fdc7, 0x289be4249769fce5
        .quad   0x8bac7f0f0f50ce0a, 0x638609b7657b7f6c
        .quad   0x32310b31320cef06, 0x76b10e37bdb911d5
        .quad   0x36afb2173af66aa7, 0x0b8d7386fd11a55b
        .quad   0x7654de0ecfb4bef0, 0xd553a115acb94bdc
        .quad   0x2a4e4dba5a289c53, 0xf82352a9fb882409
        .quad   0x034ce36828c15604, 0x97b609a44d993dde
        .quad   0x4fa27d16c8df48d3, 0x61d66b8821744ac6
        .quad   0xefe4884385d4530c, 0x925ea3bd0ad919f5
        .quad   0xe8dee9021e31a8ab, 0x74cf2a8b533c6fe9
        .quad   0x9930e307aa328376, 0x81e2b8dcc5294825
        .quad   0x9ff143fe8c8d78a8, 0xaf7c6bb116d8e575
        .quad   0x0a40582ae1fcf6be, 0x220cedbf4a806144
        .quad   0x1f1262a1818d6162, 0x67291c742446a5cd
        .quad   0xc64bc082c2b84e82, 0x268c6a4089f085a0
        .quad   0x071b04dc72cc5ccc, 0xc5c2ae6490a118da
        .quad   0x72998f2ef6aa85bb, 0xdf2bfcbbe6dfaa14
        .quad   0xd3a20201b52ddf21, 0x10766c99161eebb0
        .quad   0x34c10fdb3268064f, 0xe6a99466c05581e8
        .quad   0xb4f883f4d8708bbe, 0x056cdc405250a234
        .quad   0x123466376a27c395, 0x58f8b2c2fa02b87f
        .quad   0xb470f38c8970238f, 0x3a9e10138d7be6d2
        .quad   0x36b1f930a465b561, 0xd680db60f627c12d
        .quad   0x9734376b8f71b403, 0x07dd056f82efdcfb
        .quad   0xb0420f7a93780cde, 0x1c9098cc6af84ef0
        .quad   0x24dfb75de7c78d77, 0xe2614309468d1b0a
        .quad   0x0cacac9f411efb51, 0x61be1a2c9197afd7
        .quad   0x9c4ef797c9eb17b3, 0xfee75a918b00e3b7
        .quad   0xecb250e68878ee73, 0xa6916f46a98fafca
        .quad   0x721507190d83df90, 0x41eb71ab4217bd48
        .quad   0xf5d07c460b008164, 0xe17d1c7d8172409d
        .quad   0x0af8ea66fb0a6e6a, 0x7b0ef61e3fb5d5e5
        .quad   0x4682ee3ad7b2c93e, 0xef92913a505e9cee
        .quad   0xfb8268656f4c69e4, 0x222dd5faca418403
        .quad   0x61d22a4dada35867, 0x8102619954b43e94
        .quad   0x5b05cf6cf402c93d, 0x5aec856d19d83826
        .quad   0x8ddb9dc8526ab5c8, 0xcaaad2dde428f6e5
        .quad   0x27adb6f483f8a7b7, 0xc3b38367e2652361
        .quad   0xf0837369640e6628, 0x4ce121efee00b7ba
        .quad   0x5ef14132ed8e32e9, 0xc3e676029405a1f0
        .quad   0x19fcb3833c9da64b, 0xa376713fca8b5427
        .quad   0xd37918fb7acd3eaf, 0xc38ba818fe7900f3
        .quad   0xe6fa1d32e98ed72c, 0x6d6af0d8047f85d6
        .quad   0x10b1c1d77be6ca54, 0x125b093cec7dd92f
        .quad   0x4dfbc9ee49fe6538, 0x7910946e4f34774e
        .quad   0xbd90442ece319496, 0x2783ade359c1e030
        .quad   0xacaa26a35f15b0e2, 0x872bbadb97be0b50
        .quad   0xd3946f62b42034ac, 0x8ef80890512e7d41
        .quad   0xda0f24d7176d245d, 0x7bf4854cec88e96f
        .quad   0x5239f80c852b1cf9, 0xd75bbe6a34de2ccd
        .quad   0x2cf6d9d73b4b7bc2, 0x925f8a8e4b6619ae
        .quad   0xe4c072bd0dd0740f, 0x43b25849baf98e36
        .quad   0xa5be5d505d987a83, 0x045f6a515ac85311
        .quad   0x7664273df2cf9369, 0x89b8e44fba28d6ff
        .quad   0x6c41a914dc1cdcda, 0x4386edd18ba7ffaf
        .quad   0x50fe4ab7c6b5a781, 0x39df598c432031b8
        .quad   0x0d56a4d71b2a1c21, 0xb7fa2cbb0be26248
        .quad   0xd239ac759cd85491, 0xf501bbe56ad4a7db
        .quad   0x9044ffa6a5ddbc82, 0x5791c020efc7ab41
        .quad   0x255ee0a197d06d6d, 0x8b5ee780f39ef4db
        .quad   0x305b7fcde7b0ff63, 0x9eceb48a9f3c8d20
        .quad   0x89c38a4089522c07, 0x9f76f35483ff14cb
        .quad   0x7a70903203f33713, 0x5366d0ea00aa06ae
        .quad   0xdff0f027263d892c, 0xf954962b1df6b357
        .quad   0xe0e0300fda81de94, 0xd390577cfc3f6d7c
        .quad   0x7866e57aa5b4dccd, 0xc75d733f72732b22
        .quad   0x9fc2b778ee66abd5, 0x69e74438d0c58fc2
        .quad   0x9aba3f95ea1f647f, 0xc217f216e4e5c59c
        .quad   0x6e4aacc6460bd4e2, 0x1ee82e87e7c6333a
        .quad   0x09cd57a7b6711508, 0x39fb50b7a67c08ac
        .quad   0x52d3115f6bcd2800, 0x964673024bd08043
        .quad   0x8a4a8fbcf9f2497b, 0x14cbd829c17acaa7
        .quad   0x7cff63d3dbe791dd, 0x843966d2c6d4276f
        .quad   0xb0e932676b14c931, 0x0c0dd6fc32ceed8e
        .quad   0x6562ca457d9f43a5, 0x02d356953568af0b
        .quad   0xd16571cab54a0752, 0x051cc051733bbfd1
        .quad   0x9d503db07e7c2088, 0x31e76fda30f9f66c
        .quad   0x55feffa85b219959, 0x0902e34ffc1455a6
        .quad   0x72864e105af136dc, 0x43e55f2a99549ad4
        .quad   0xe5af0b8773a99de9, 0x57364c19932ddc29
        .quad   0x150c210cfad0bb46, 0x1390234509e66e69
        .quad   0xf9eaffdc2a527afb, 0x1a3ea1483ead3497
        .quad   0x22569081a3dfe743, 0xd6863e0a44a43416
        .quad   0xb8eb5ccb510b82b8, 0xbdfdf6572bebff7c
        .quad   0x5119d0132ab4cab6, 0x4204f196f6f13308
        .quad   0x2a4b020b0b19fe3c, 0xf6254e1efb27dad6
        .quad   0x69459816268974bf, 0x1f82c1c8c4483048
        .quad   0x1259d40717e52db7, 0xa36796bec7c038fd
        .quad   0xe9262a2140fb0eab, 0x90688bcfdc7eeb02
        .quad   0x75675572237cf9c8, 0x26513dad0a0c7947
        .quad   0x1928cc5a29097ebe, 0x38c8f1256aa9bfdd
        .quad   0x48354103bcfd9ec1, 0x57da526aab2d53a0
        .quad   0x1dd8079fcfbcc508, 0x6ed338fe0bebdc27
        .quad   0x96db980795e00866, 0x58de90ba1bd642f3
        .quad   0xfcd03f0fabedfa4c, 0x0152a95778df9f55
        .quad   0x6934f3d04510bcbe, 0xc52176b6e81aed54
        .quad   0xc98e8bfb144d9cfe, 0x9ec699f89819fbbe
        .quad   0xfbb6d66895ea6842, 0x865834c56682a7de
        .quad   0xc4fb9fafebc8ad1f, 0xfb03ee816f55263e
        .quad   0x4c2ec5ca08313151, 0x2f80e4a1d746c3ca
        .quad   0x9ec0f4f7c474f838, 0xc7fe05764c0897a8
        .quad   0x2ee039fee9e2b757, 0x82c02cdf4248d82d
        .quad   0x67745515e12bc327, 0x717e79be157e2151
        .quad   0xacfa8c7f17dc3c25, 0x0cc180a916a21311
        .quad   0xca7399a32f4229a4, 0xb8e44e6232de7f3f
        .quad   0xeee2026d2e3a824b, 0xe4d0bc71c7bb5e33
        .quad   0xcd1cbb0dbbe7fbd5, 0xc7c78050def653d9
        .quad   0xe627b20cb24670ed, 0x8317aaae48e0028a
        .quad   0x1cbee2e3d6546e3f, 0x4ff0d700126f2df3
        .quad   0xc67543d9823169ec, 0xe2db03510fc18ec7
        .quad   0x441640a7a1adcddc, 0x335cc8663de68729
        .quad   0x9452a7da82229ea6, 0x308cda8fbc0030a7
        .quad   0xb4851f106169af61, 0xa4150461b32e5478
        .quad   0x9454303cbda4b695, 0x9b8e31e01d929c33
        .quad   0x246811f98e2789dd, 0x5606ef77d362e646
        .quad   0xed7446925397b552, 0xfeda0d5917d5e590
        .quad   0x754df662c23735a1, 0x0ab3cfe7d56f00b2
        .quad   0x3e6c2fcba06cbbf4, 0x568e5de7486c695b
        .quad   0x268f370eeedfead8, 0x16bd1d400f94fc84
        .quad   0xcd45cf6c0aafea5b, 0x167066aac5032860
        .quad   0x1a7a9b82c6a24466, 0x724b0bcebca7aa86
        .quad   0xa9ac6a326197fd40, 0xd1202da36b1e93de
        .quad   0x237f884d7a43d3f1, 0x8b01c92d00e34609
        .quad   0xb3f4a07aa8f8985d, 0x9d93a4fc1f680f21
        .quad   0x0b59dc8e22e34c02, 0x2c61bb48901b0d50
        .quad   0x831182c2fe78b18f, 0x7d0034ff4a80415f
        .quad   0x14fae0ce3313d762, 0xc03ecc1a4da4d839
        .quad   0x9cf46ee0fc9ef652, 0x85327424171bcb05
        .quad   0x38902c6cec37d903, 0x5702e3d0f63e7996
        .quad   0xd6901d5aab465196, 0xb41c06a6f26080b6
        .quad   0x8ea0e54a946559c7, 0xa8c800d5af3072eb
        .quad   0xdb631c7917421e62, 0x8a524f0232d3f0dc
        .quad   0x7236e652be32c1f4, 0x761e8cd3431f78fd
        .quad   0x6714ca5797fb674e, 0xe06c630fa0afe510
        .quad   0x7c90790b80e4ae5f, 0x1e6b8af3707f64f7
        .quad   0x519b35137119154c, 0xbde8c0e10eec25e4
        .quad   0xa59c3dbe08312a72, 0x56346867850c5326
        .quad   0xe1cf17a9f57f6045, 0xd6729ceeb8b4d456
        .quad   0x5e57ba1c13bdbaec, 0x093d95e50a4fe4f1
        .quad   0x2435552f5bb335e3, 0xca41dd3d7c0da8c4
        .quad   0x5680cc0744900617, 0xa43c1147503ff3da
        .quad   0x3ad269c06e51271a, 0xa27aa8247edaae37
        .quad   0xb0f79472dbcce055, 0x48fefd5cc40bfd53
        .quad   0x033a3d617e2741ee, 0x75aa46e310950584
        .quad   0x743a14dbf8f292b4, 0x8053c1931bf4fc0e
        .quad   0x052daad9f0dd112e, 0xa8fabc0ba6a06cdc
        .quad   0x528856af7bf4941a, 0x5aa1e59a5c2a3080
        .quad   0x7399c18b9103ec86, 0x0afbe29bf99d1c09
        .quad   0x81caf10f905dfe9e, 0xc49b15ce48be86ff
        .quad   0xb253b860729ee62d, 0x4f9c63887abfefe4
        .quad   0x3854e3d19f1d0e56, 0x83796248d2a118b5
// x planes of table 1
        .quad   0x44b9cf0de897e66e, 0x1c8cf5a3e779d61f
        .quad   0x018ae8ba03fd5a8c, 0xd95b127e02804998
        .quad   0x545d01e1364daf26, 0xd4993c17fb7b9903
        .quad   0xd4e556d9116f363b, 0x6a9ff69374508ca5
        .quad   0xf6b476af590a8ad3, 0x93a10ad673cdebdd
        .quad   0x15f330bd48c878a8, 0xc1d91180038798ac
        .quad   0xd4171b17db8fa12b, 0xff870bb93cfe6654
        .quad   0x019938d502fe6eed, 0x02083660b570b6c2
        .quad   0x68bf9154ac7041bd, 0x6ff6e3e9572680c3
        .quad   0x0cb04de4eb874b0e, 0x874bcd6e34901bf4
        .quad   0x6225cd9fab7df827, 0x184d2e372beaf871
        .quad   0x1444fac0691802bf, 0xd8588cbb7c42455c
        .quad   0x6ed784b19bf09c3f, 0xfa5b7072ef3b910c
        .quad   0x26d585d4f61cbf14, 0x6b9a6610ed77ce34
        .quad   0x2c7af6d85dfe7018, 0xf13dbfea5df1ad73
        .quad   0x89175d26f3666f8f, 0x8baa25fa546846cc
        .quad   0xff72cc0a60b763f1, 0xa8c2972e9c1b61d4
        .quad   0x61e4054bc673054e, 0x3bbc2abeb9120da8
        .quad   0x5a367aa4e6e978dc, 0x937a7215bdb514fa
        .quad   0x524a8e2e10a475c3, 0x31108faa918c07ec
        .quad   0x4e36d9c4d4d6d58f, 0xdaa97d89b7445b3d
        .quad   0x1d3b1df3d2c2ab04, 0xf49e1ff06e21d382
        .quad   0xc3c280a665ec332f, 0x017fd56908cca970
        .quad   0x01bcafa369a335ed, 0xb7b43ce3083b7c77
        .quad   0xb666bd8a61693319, 0xe1f5a922ce81842e
        .quad   0x195baab55d4149e9, 0x4c5f2a2e8a2f9807
        .quad   0x0deb7f29aaa81090, 0xb3cd82a69cb8c6f9
        .quad   0xf4ae7ba3d463c37a, 0xbe6d0b5dd27917e0
        .quad   0x1631ff78d700fcac, 0x95f310422c5bd29b
        .quad   0xd81e338320234410, 0xc08ad1f5dd787959
        .quad   0xf0702b26e9fb7dc2, 0xda874f80139335bc
        .quad   0xe3ecdf57e46d75f5, 0x821b08ae864d7c93
        .quad   0xf167820d8b95eddc, 0xb918a80a412a456b
        .quad   0x7a12f67b2dabb845, 0x35395ee8dcab52cd
        .quad   0x73b0916e8565b36a, 0x0cc4e5022f44ed4c
        .quad   0xc6cdb4b35cdfa2ca, 0x2ad7f199b63b0efb
        .quad   0x6e3beb9823b62d2d, 0xa1f2b867681aca9b
        .quad   0x7ca1b849cf49f191, 0xfe466e0d4d965887
        .quad   0x00f106b2bdbe5fa3, 0x0f3268b8d3b9a160
        .quad   0x26ca368d82997ecd, 0xf267556eba3512e8
        .quad   0xfc97726cc541805c, 0xb50c0774d815820d
        .quad   0x4125b1eb37aa18c4, 0xa26dd050bc0ada51
        .quad   0x0d13c9c6490c6fd5, 0x5e668d0d3b555d5c
        .quad   0x850361a33cea9811, 0x6a8abb04c966e249
        .quad   0x199a6e5899392265, 0x3a3a398f7938ac49
        .quad   0x528282d7eda5ce73, 0x9540c0b714226af2
        .quad   0x50756364437f39f8, 0x648c484196ed4b6a
        .quad   0xe3e50313c643a563, 0x35a890f4972a69c2
        .quad   0xbf7ce945014fdaf1, 0xbb9bb866e05405bf
        .quad   0xa7d19f0b9e3daa22, 0x70876667d8375709
        .quad   0xde111b146bdc53ca, 0xeb177394d64ecb9e
        .quad   0x11fee25ef5c2c663, 0x7632efcb22ea9c58
        .quad   0xc87dbccee7b34c1e, 0x2b0c1e50509ffa44
        .quad   0x1c71c7f1fefd00e5, 0x0a576526c14307a9
        .quad   0x92df4b4556718d14, 0x92b589a63341f33f
        .quad   0x98ba912933e2b5f2, 0xe4166fa073371eb1
        .quad   0x8056541a3e88331d, 0xb4f979608ecf52ea
        .quad   0x19c61a7fc231de6e, 0x97da778914924c25
        .quad   0x8b97796adde507ff, 0x7208973e127216ed
        .quad   0xf6003ff67e84aa05, 0x5dcc9ff604beae38
        .quad   0x60023c925ac91675, 0x3bab10ec89b93005
        .quad   0x1eaa70df3545c26e, 0x9fb002f072a88e5d
        .quad   0xd7ca60c04e3f29a2, 0x68995d411398e1a6
        .quad   0x018347fa117b7ece, 0x1d435c96b751a064
        .quad   0x31e7fc0576db3d3e, 0x493cb0b8a6834b29
        .quad   0x7288a11fa01b0960, 0xbb87d175f10e14dc
        .quad   0xe69b4d85c20e9448, 0x1cf77d170487329e
        .quad   0xb79a45c52e4d6d98, 0x5229cab711e7ab1b
        .quad   0x3394c7c3f0082e50, 0x40e3dfb5d4d86f63
        .quad   0x08e4d0c6c3dfa56e, 0xbfee40bde5e4259f
        .quad   0xb5f42f34d9ef7b46, 0xe4ba28167bc745f2
        .quad   0x346f73cbedfee2ae, 0xea6e5ace75d20770
        .quad   0x41d0d890ad13ee11, 0xd21ed6832f63967b
        .quad   0xcb7e0ca1d75323c3, 0x3648010732dccecd
        .quad   0xa037c0839d909276, 0x1d3c4a6c1bc821f0
        .quad   0xdb9d3fdb62f5c816, 0x17a19f3bb272bf7d
        .quad   0x0c6f4d81422778b3, 0x9bb951ab4cc41656
        .quad   0x9e027bee5ba43c02, 0x8af4fed6117e8942
        .quad   0x0f36d37dea308b04, 0xac2a36f81fe61f78
        .quad   0x2efcd6152e32b22a, 0x52e3c3936fcf81e6
        .quad   0x0f3b7ae4bc9a5d9a, 0x623993ffa7dfb11d
        .quad   0xb6dbbe76330ab305, 0x92623820ffd8b343
        .quad   0xf8b2d9c732e9eee5, 0xc69043be173e2c11
        .quad   0x30d5b6bc897e68d4, 0xd9c2966cce439890
        .quad   0xb05d7e14db9087db, 0x5d70b3bdc14b20dc
        .quad   0x0900aefd4a917128, 0xafb0a691b6fff451
        .quad   0xe6bcd67ad1a9aa35, 0xc621ed4cfbee88aa
        .quad   0xf8d76606865f904a, 0x50c381210bf7e8e2
        .quad   0xf18b08bddc1e8dbe, 0x8433428f847afd70
        .quad   0xd45fc80ed47ff239, 0x084160a55901c2bf
        .quad   0xb8b2a9b7284c142a, 0x5039d0abe6c492d6
        .quad   0x4e15e534f9165682, 0xa3cbbe34c1be4af3
        .quad   0x2f59563c6a836698, 0xfad6b5528ef4e752
        .quad   0x67da8aa6c55ae189, 0xf0f62e04a42ac323
        .quad   0x6c0cb5b3d947afb6, 0xeedf554a4ee446b0
        .quad   0xf56bfe5341cabda0, 0x789c6f8537dc4225
        .quad   0x63fa5cbb25cafe4d, 0x64f210836f102df5
        .quad   0x97194c2e39f4622c, 0xdcf2a13958e2fa19
        .quad   0xaa042ab43baad18b, 0xbd97d1a8036b067c
        .quad   0x80281aec56ea6b7a, 0x6c757c861f8212c2
        .quad   0x0732ed5691ae1f82, 0xf99f1f613df450b8
        .quad   0x1cf668c4ca52f60d, 0x87e0a286c53072eb
        .quad   0xc23a762ce80d00a2, 0xf34a76ecba9fa6e6
        .quad   0xdabf4b8125dca80a, 0xb49b68beb4cdaef8
        .quad   0x844d281609ccbd6e, 0xa7755a404f3a0be1
        .quad   0x72c6278c2a48dc32, 0xbb16edf7eab25700
        .quad   0xfa2bc3e7832e1cd5, 0xd3887bdb466b2cca
        .quad   0x401d2ffdb47b3f21, 0xda4415848c6e3c0f
        .quad   0x795c484f19a5f35d, 0x3fcf439af6f55938
        .quad   0x973f61e3793290bb, 0xace3d46eff9c7ef3
        .quad   0x544db540425e7b6f, 0x227baacb9e23ce57
        .quad   0x4da4f5c3fad3120d, 0x48444a43e916b4db
        .quad   0x57449af0ffe297d3, 0x69f4d75b1d876c63
        .quad   0x06f459b0c3271321, 0x1f061780b49a7033
        .quad   0xc1ba6663c596f0f6, 0x54411d48bc307b55
        .quad   0x944b1d6bbeaa173d, 0xe0088ac8da580f33
        .quad   0x961441376ce20c53, 0x36fb8a639d9e0800
        .quad   0x381651e1cd8e4d75, 0x426551a6386da1ea
        .quad   0xb535295ca8e2ca6c, 0x48527347fe2c80af
        .quad   0xa4354ad36e879140, 0x2ef80eb5c151e519
        .quad   0xdb94e92b22f7bfe1, 0xbe0fa25e299f76fb
        .quad   0x59b32a61eaec544d, 0xd77b2a9b7787c1fe
        .quad   0x41ccd4bae0281183, 0xa97c811ea2d1687f
        .quad   0xca948475ce6e6223, 0x079aeec137ce5e7d
        .quad   0x43fd774c46191c33, 0x09c2d4f729047040
        .quad   0x4be33a2d0d0ec807, 0xa1fb7b869b6630c6
        .quad   0xa37fa4764edaca3d, 0x61350c838e092a06
        .quad   0xed2192e6c444799a, 0x2df668d3657e98de
        .quad   0x86aca5761b28a37a, 0x51b9bb4f83eee887
        .quad   0x8bfe6fdb237b2b12, 0xcb655cbd3cfbc88f
        .quad   0x6e1fce0d9ee39eae, 0x7975e77094669927
        .quad   0xf89c1c3754901174, 0xabec339991a672c3
        .quad   0x1f575f4a0e67ef1c, 0xff11ff19e891d14b
        .quad   0xe759eab5723c7520, 0x8b8f3887d794c0a5
        .quad   0x5fd49f7aa842800f, 0xa8e9f9cb4bc42fdc
        .quad   0x55c56ad39f61987f, 0x099152600d311353
        .quad   0x8e6d909eb29e9204, 0x5f37a7fbffd768cd
        .quad   0x1cace8c236bd9311, 0xf8560de12ba6c804
        .quad   0x2700f374b66350ec, 0xfcda63758b169150
        .quad   0x8441761bfb5fb0dd, 0x273878bf0a53ba17
        .quad   0x43ba2416491ee153, 0x5eee4a421d56de1c
        .quad   0x1eec9345f2e15984, 0x11c96baf0ebf77c5
        .quad   0x6ab0f2dadb45eb38, 0xcd63ca0f5bae052f
        .quad   0xb1fed2dd31549abc, 0x4db027221af6503e
        .quad   0x010a6358e90806c8, 0x928d3a72b3b747cd
        .quad   0x507a43279c73077a, 0x1b99087ffd9e87bb
        .quad   0x1e3158ab9aa9a3ef, 0x4ca01b595eef85df
        .quad   0xe27ee3ead7f5070a, 0xd45803ad1f51b984
        .quad   0x158b479aa0877f33, 0xd0d7e382d9ee0c2a
        .quad   0xb5ae8bd7079877c5, 0x379f4326e9346167
        .quad   0x7f6f78adb25e3878, 0x037174e7c1653795
        .quad   0xcf77a3ce75433708, 0xd30729fcd06b1eae
        .quad   0xcb636e6c5f5c5c77, 0x777dee55a096a90c
        .quad   0xb0a036f3f9dc0932, 0x5cbe39908ab332fb
        .quad   0x890437c33b92d86b, 0x8599f0d2520a7d5e
        .quad   0x26e18954cb4aa40e, 0xadd37e192929affc
        .quad   0xb3c1dbce847f4018, 0xf7ee1508d8ecd02f
        .quad   0xd43805ec41bf223f, 0xa53ad4cb1552d122
        .quad   0xd7b89329329fd81d, 0x243fd8ef3b5495d2
        .quad   0xcf3fdc02e98d6a0a, 0xf31bf3fbb9c6afa0
        .quad   0xe0199071a2961815, 0xda66ac9c64e87ac1
        .quad   0x6ff2897b5e1f6315, 0x6bd11c28bd916122
        .quad   0x93f074a423baddfb, 0xa136ef6acd7915e8
        .quad   0x931e3e0d5b8b6940, 0x040201a73ad3394b
        .quad   0xfc6f08d542148031, 0xaa8793b2641b7b1f
        .quad   0x794b0029b129cce0, 0x67911152bf10a0e6
        .quad   0x5c37c909c625273c, 0x9629910ba792f953
        .quad   0x7224accd4766e757, 0x0a1e5408d260b27e
        .quad   0x600c3219f73e549b, 0xe3afb383ff7ef8d6
        .quad   0x94cd416853c712a9, 0x7c6c85de42e2b6fa
        .quad   0x7fc7b4615e7d6382, 0xe094cbee5de04592
        .quad   0x8ecb1e81673ffd61, 0xb8100c9f38a01407
        .quad   0x1ba51719a3eef0c4, 0xc33d6e4440c6b9b6
        .quad   0xc640a62572f00660, 0xbf7bc3876be2383b
        .quad   0x217755f40434903f, 0x751c366bd4709889
        .quad   0xe6194318bc5917e8, 0x27297ae8773d0a74
        .quad   0x8ab9df0996012adc, 0x4d9532f499117003
        .quad   0x801a61617354e292, 0x4ace8878b66887ee
        .quad   0x322c1a1ddadcbef5, 0x526cdd1100d1cfbf
        .quad   0xa7bf1c8065f958c6, 0x83db118b89c38d72
        .quad   0x3a882bea06ce256a, 0x66a9c16c5736395a
        .quad   0x54ace6faab7cecb7, 0xd26de69dc8c420df
        .quad   0xe9153cc34b3d4cb8, 0x2dc6790e0e779490
        .quad   0x9adf3c51ed58d040, 0x609b9845046edc40
        .quad   0xee3677607b1a2525, 0x03bae4f8a6d6c3d5
        .quad   0xb8d3e49f1d72285b, 0x6cc94ed83f6daccb
        .quad   0x17140baae7123dab, 0x3ec326e6c81f5b5a
        .quad   0x6589f514939af254, 0x5517d4e21ce649a4
        .quad   0x2d39334d88e26a26, 0x1c23b11961ca4af2
        .quad   0x792fb2bc1c9c1f3c, 0x5809c3ca01ecd2db
        .quad   0xbd9a93e6509e18ed, 0x2c71aec8861f8321
        .quad   0xbcae78404e4d7211, 0x6eb486fde251e62e
        .quad   0x04c6b92c611b5219, 0xedfa5bb8dc638065
        .quad   0x6a7949081b3a009d, 0x4b201e8f6a16e390
        .quad   0x1e2a6e7ed6e17d3f, 0xa12f1b844f3ee404
        .quad   0xbd364df35642761f, 0x2a65786d2ee93b8b
        .quad   0x9ec964068bdd832c, 0xe82a6cfa152641fd
        .quad   0xf3b6ab1ca6d072ba, 0x5a7982cc450b11dc
        .quad   0x18bc36ef3d7b907e, 0x5e112acfc9763f9b
        .quad   0x1aae3cd008bac837, 0x82495ba127ab67a7
        .quad   0xca38dbaf7d905c8f, 0xc72a0ef76a4c54c4
        .quad   0x547f85fbf0da40cc, 0xe8f13cc50ca94f2f
        .quad   0x0cc786ade8cc4eb0, 0x33652759e498509f
        .quad   0x60fbcbbb739b2753, 0x2e6a70655d868a34
        .quad   0xac10dc975625190b, 0x3b034a01e3988ab4
        .quad   0xb84d70279c346b7a, 0x21786d4979e49fc6
        .quad   0x8e6938251a434e93, 0xd9fbf4e1fcc169e0
        .quad   0x1d679128606a65fa, 0x74730a1bcd310b48
        .quad   0xb8009410b2aa4705, 0xa0f7a85afb12427c
        .quad   0x541f98ee011dce43, 0x0e3b9d5150d5c060
        .quad   0xbd93e8810453d716, 0x2d50471814958cc0
        .quad   0xa2bff9db4130ca03, 0x3e37865b9e0c84a5
        .quad   0xc0c09e0d2e1c6e64, 0x64040c1ac316e26e
        .quad   0x1313b2ae7ef498c2, 0x9d7b5e13c903f8d7
        .quad   0x2eba677b96fd0bc0, 0xdbb3164a570e2a5b
        .quad   0x7e00ab32af2049e3, 0x3436ffd64714cfef
        .quad   0xd9109c66eaae64a0, 0xd95861e820fb7bc1
        .quad   0xbc21089c65b37768, 0xbd5b5d75e7ce0f2d
        .quad   0x9b6d695477f17a7a, 0x5ebbd43be7cff36b
        .quad   0x3854f490d5a580f7, 0xbd09a724e3c453f7
        .quad   0x69d8ffd3311f6801, 0x99a286dd3ff0da3b
        .quad   0xc42c93c608828468, 0xecc99fa45c2dc655
        .quad   0x0ef79edf49ee866e, 0x27c899255f8e765d
        .quad   0x4f13cee3455dd31f, 0x14ef007f5397f4f1
        .quad   0x3db001aaad6dafb9, 0xe33ffeb672de76ab
        .quad   0xa66396344f7646cc, 0x4baf2d1a8e2f84cb
        .quad   0x8250905c0fea00ad, 0x0273b95ce4cf3990
        .quad   0xb99c2788b710f8f9, 0x028dd6324a3476ae
        .quad   0x5d78c0f3db633892, 0x2039462dc50c3857
        .quad   0xee12be91308e73df, 0x56edf8474ee43c03
        .quad   0x1620959e82f46254, 0x85ded56c23c4ad4b
        .quad   0xed64a1507ae133fd, 0x238f5138b5e508e1
        .quad   0x380b3775a058bb43, 0x969f4639c3f36c5b
        .quad   0x36109f1c14477e02, 0xc472c10a2157fcfc
        .quad   0x196bbc8638649208, 0x93a72bbc2f621830
        .quad   0xe81dc30f6a642f75, 0x77327c9137837138
        .quad   0x2d687c684ce3513e, 0x70e677cb628943aa
        .quad   0x677b0f4f7d24188e, 0xfc31b5733114bd14
        .quad   0xfd63cd9b241f2639, 0x90a517f436c52219
        .quad   0x5d2335b2598b9ed5, 0xeaa4d4ffcde59b14
        .quad   0x2253c3e09033be65, 0x82da2942ecb7d636
        .quad   0x1d5f8c8622b5312f, 0x29a4ca3d6c8eb999
        .quad   0x52cf7c530d230a56, 0x0886f8d51f77c1ce
        .quad   0xf29eb2282aedced7, 0xb79540ffe41eca9e
        .quad   0xb8f5622361986316, 0x4f200b6483ec75ad
        .quad   0x68dbb62e5ee3e66f, 0x4508b2dd3f382025
        .quad   0x6fe23b1dc651a6a4, 0x0bbeee64fca28e32
        .quad   0x9282e2f819e19bbf, 0x00a38abdbf06c786
        .quad   0x34d8beb60eb59f3c, 0xdf3704095c571c23
        .quad   0xfe96cffb83a2fc17, 0x39d2f24447c3081d
        .quad   0x29112b56bd6e35d8, 0xb699ee239a4188b7
        .quad   0xe7c46bb59687411e, 0xbb8d4a4c7ea8cd00
        .quad   0xf517a0014029ba9a, 0x3e0aad830319dc18
        .quad   0x744d632d6893a0b9, 0xe4b9b57a9281053f
        .quad   0xc8f8df3414b7d04d, 0x2bee3a97cdf6f3c2
        .quad   0x26cbd73000b7d7d6, 0xa62c183d7bde974e
        .quad   0x773dd28e6209c1de, 0x0fc53b6e073358f1
        .quad   0xe33bb0d565e9c135, 0x91115488e3140182
        .quad   0x74d9877b79f0f889, 0x8e72d262b281ecac
        .quad   0xe19cbb58402d8dc7, 0xff7dac73ff90f0c2
        .quad   0xdecdd9c578ee2818, 0xb0e658b8b3758a64
        .quad   0x5459d9fa7067fdf4, 0x0f7bb3d5fe717a5c
        .quad   0x65b75354dcedd4b8, 0x6118d2071d78679a
        .quad   0x23a89dcf9768a98e, 0xaab4c0617d01f574
        .quad   0xe444d927696b1144, 0x54b6c7b6cff41844
        .quad   0x98c5a849385b0a2c, 0x66ff179d2cf2a136
        .quad   0x59a8af419bb08e8a, 0x2400448b73026f53
        .quad   0x1c151c19308733cd, 0x5a850872394a26fa
        .quad   0x809504ff5f6bb877, 0xcd2de1da7892d63a
        .quad   0x1480eef56cf3eada, 0x2306c3f49d433e64
        .quad   0xbf9dad1eccace5d3, 0xed2909f34602af80
        .quad   0xfa13208d6951f1e8, 0xbb9e5acea516e1c1
        .quad   0x5606f8acec86def3, 0x3ed58e7d78dbc97c
        .quad   0x41be14cee7583be4, 0x4533a90c6a711b11
        .quad   0x51248b998b1236b9, 0x8411da34b9ea22c0
        .quad   0x626828f443c3ba52, 0x8ba5c3668525f4ae
        .quad   0x97d55ec27bcb2a5e, 0x012ff49b34d50296
        .quad   0xccc3a6eb15a56414, 0x2154acad63eab009
        .quad   0x4051e54ca9f0c003, 0x459d10c8d79a36bd
        .quad   0xbd16c6d5b3430c0a, 0xa382cba2671dc260
        .quad   0xb6f906ca3c237093, 0x7aa7a4812dc07229
        .quad   0x7d06a6dc3f2bf66a, 0xd63d06dff96fa00c
        .quad   0xd16e894af41b855b, 0x43d129f6b39586d2
        .quad   0x3a57c137237c72b9, 0x645975bb629a764b
        .quad   0x008bca6cd0b5e8e2, 0x2fedf5324dd73ce7
        .quad   0x1723cd252060b2c5, 0xe435583851349a49
        .quad   0xf351437a05b269c7, 0x9971fc4fdced44a1
        .quad   0x923f43a7ac90fa30, 0x3aac9a4d78e1021e
        .quad   0x4d6c44a2c56620e3, 0x77825a461ad7a44e
        .quad   0xe0a32338688940f9, 0x01eb1dfe496b9f4d
        .quad   0x7e1874b61bea7c04, 0xe445191564afab96
        .quad   0xd99c4fd9a636f288, 0xee5b83b100d23a53
        .quad   0x819b9ddbc034afc2, 0x8f732cd7294212d5
        .quad   0xa64d63a601008e0a, 0x42e2f5239da25b14
        .quad   0x662c26f436b88511, 0x6cda91a3181a8096
        .quad   0x1fdf61a62eaf08e3, 0xa64c67220b989141
        .quad   0x51431a18fd0ade80, 0xa5d475d06b7c799c
        .quad   0x7ec8b98b9b876eef, 0x25d02d345c41412f
        .quad   0x1b252f4ca4190230, 0x06e27fc1aab9a0ce
        .quad   0x630a64eb9897dd6f, 0x0bdceb673b36fbda
        .quad   0x734581471d4966cc, 0x06439ffaa3dbb9f1
        .quad   0x388720b5d8fd528b, 0xa43b0c56e30f64b9
        .quad   0x9163a3f219a46d05, 0x546073e9b95ef273
        .quad   0xb1985576578eb91c, 0xde0e0b6bda3e9299
        .quad   0xbfe0ac072230e5df, 0x858e78fbf4221e32
        .quad   0x16b876df35717592, 0xf61efb64508d95dd
        .quad   0xbd8ff7fc9a3e40f9, 0x0487bfb9b401e6ef
        .quad   0x6dc354d92e4c6e22, 0xb4ada6e012767a19
        .quad   0x30349501373e3964, 0x7ea294212685db2a
        .quad   0x1dfd8b685b5b02a6, 0x9301da49b7a2d756
        .quad   0xf525d2accfd15730, 0xdbd1ff4837fcc26f
        .quad   0xba3e69430fa3a256, 0x2c49b45128b65d9b
        .quad   0xadadb2f64dc74a37, 0x18c508c76d7916da
        .quad   0xbb8515756fc3c8fe, 0x4aba65ebb82e8ab1
        .quad   0xe386360a778ebf20, 0x9d2bdd1ff3d1ea00
        .quad   0x400c2c3b78b686fc, 0xee9c401960ffdece
        .quad   0x664fc03d4e84aef5, 0x3f81d0d0576d4ac3
        .quad   0x0b1d5b8dcc0ae315, 0x6dbf42c316c1e47f
        .quad   0x514c1b3195382932, 0x00e35c95bd50a023
        .quad   0x8725837ce8b6d81c, 0xc671de28a74a32e9
        .quad   0x5ae1336418f9b441, 0xa211110859d8d847
        .quad   0xe391ab22b377bfb1, 0xff0a3390f2040078
        .quad   0x12285a273912f791, 0xf2177a21fa335482
        .quad   0xcc57e46a5a0df8c3, 0xefa16bf27ca38b7c
        .quad   0xf44a7c1a37df2d93, 0xd1a8afa4f9d5119c
        .quad   0x308303f1924c3a25, 0x44f789a2fb2ab435
        .quad   0x1717eb7f66247138, 0x616450c8c51f0bf5
        .quad   0x15afd5dc4120abaf, 0x32b053b1573267ed
        .quad   0xf096b7416b7d764e, 0x02ee5680fae526f0
        .quad   0x36a847e4996dca94, 0xe7124fa69190ed3a
        .quad   0x515867da750694b8, 0xed01d9e1e6016199
        .quad   0x51157d5ab2f32268, 0x85f7f597063c1d8b
        .quad   0x08e5d85a010b7ead, 0x8ca6296be7d53470
        .quad   0x0d109542a2944262, 0x7d01951cf73634b9
        .quad   0xa085fb529342457b, 0xa6b37218a2ca7311
        .quad   0x5cced415b395b4d1, 0x622b571ad0c068e1
        .quad   0x29e4bf7a957290d5, 0x9f1a13c83d294b29
        .quad   0x37b5fa681688f41e, 0x75d244666cc22f94
        .quad   0x49895e276b0f927f, 0x588906a5472b949f
        .quad   0xc502ab95d52815bf, 0x4893b90d8963585f
        .quad   0x3176a7f63179e8a7, 0x3936e7131ab22c58
        .quad   0x98a77e42cb744c44, 0x56ea9e7d456ca20f
        .quad   0x8c063ff5cd42eced, 0xcaa5f9783b2efe8b
        .quad   0x9aefa8318acc1373, 0x047900f6488895a6
        .quad   0x5b4a8eb7756703b6, 0x1c1e01f2760d2c05
        .quad   0x672f53c1f02bf400, 0x092f554a27c2c35c
        .quad   0x88d3203ee3f8cf31, 0x4bbe7311a26a5269
        .quad   0x0c879f1d1cd89844, 0x5b6fdcb8a416ead4
        .quad   0xc2bc49289696a904, 0x6352a87aa1e32473
        .quad   0x831a24a421093c95, 0xe390c291b1259b7e
        .quad   0x0b65808bf0075a60, 0x5d55ba7d2d0c21b8
        .quad   0x22b22e7da5bd5452, 0x818dcb156bd63913
        .quad   0xea24d874d7cd51fe, 0xd7fb9c4374699b50
        .quad   0xafdd8e87ad30969b, 0x83c947f57d0fa8cd
        .quad   0x4fd6ac7903b053c1, 0xde92329e527cd893
        .quad   0x0861426ff424bf5e, 0x9896694e336f33dc
        .quad   0x116d68e2d19bd409, 0xf9b80d12823faf2c
        .quad   0xbb1135cad58c225b, 0x233c9bf2a67f94da
        .quad   0xd7ad6ded2c91c72d, 0xfe1d70862f60c7ff
        .quad   0x374337bd29e8b6ae, 0x699b488417f1b669
        .quad   0xc4667916f6b9d4b4, 0x64dfdb3ede4d8cc2
        .quad   0x117b02cff4fb7368, 0x190593e6a4377eb5
        .quad   0xff459f9d9e920fbf, 0xa9649747b8756ebe
        .quad   0x6e915d6a53917691, 0x8596b9bf504f180d
        .quad   0xda2900d8fa57de4d, 0x2d5e0478e85f48bb
        .quad   0x340c064e3ab3e3f6, 0xda036cab212fa55c
        .quad   0x8af017b3443e1eaf, 0x6f3a44cbf96b0da2
        .quad   0x5c5ad116bf59a8fa, 0xa92091330f092a35
        .quad   0x526fa000564d6435, 0xd24bbfe49d4cffc2
        .quad   0x76ed879bb2fa5dd6, 0x2fdfeaf65a44549f
        .quad   0x153988fbc0d8b93f, 0x464b0f3bd10874fc
        .quad   0x793d7bb30c4964e9, 0xf3e26491c5f42f8d
        .quad   0xcf87e18908b1a972, 0x8b1e480313ebbe85
        .quad   0x8fd9088445f18829, 0x1cbaa31292876437
        .quad   0xd6530c1145a3c508, 0xd5deeb9cea397f50
        .quad   0x39d1cbd6c83c1d5d, 0x583831168af9fcfe
        .quad   0x6a92021888b0d0ef, 0x7b4886dc478bd7be
        .quad   0xec46e7dc2ccb48df, 0xe176c9d3976f869c
        .quad   0xf9adb5764fbbb64a, 0xf003c07e0beed0ca
        .quad   0x18342501e643b3d2, 0x74dfbc4a2c7cbbb0
        .quad   0x649ae866a386fa8c, 0xb2fa33b3546e464a
        .quad   0xe59ed215720d1a40, 0x657a438061c1fccf
        .quad   0xe8cbb58af000c6e5, 0x85a9f63ffac44b06
        .quad   0x573c8216fc606f73, 0xbf7afec590ac8e1c
// x planes of table 2
        .quad   0xf83af287fbc5e64f, 0x27bd8322247ffa43
        .quad   0x6be38ef5aa1dc614, 0x5e22c8738f56f903
        .quad   0xc75a6c951cd3522c, 0xa8ced886825809d8
        .quad   0xcb026a0e2da5519b, 0xafe8456b9c24e055
        .quad   0x60499f2b4b083e8c, 0xd0bebc678ed365de
        .quad   0x563db8bf1b3cf344, 0xed6c4d5ee3316c28
        .quad   0x79359d172f7e3389, 0x2ee56ad85a8ef128
        .quad   0xb567e4216e192c81, 0x3918f87ffa9934e7
        .quad   0xd60b6d882ba4313c, 0xac474ce378dc26aa
        .quad   0x7357a7ab6e9ec6f7, 0x3d8aef6bcbbe1c59
        .quad   0xe15b48879a6449e3, 0xbe41788afa5b9cb7
        .quad   0xb6a74228c8ad8e47, 0x7dd1aa085aeaab14
        .quad   0xa336d44f99f20248, 0xb21912d0e1eb55f6
        .quad   0xe8790f1eff4809a4, 0x0c5a88193b89d0ac
        .quad   0xac435f3bb2e018d2, 0xdce227fd776fe299
        .quad   0x963ee48dfacc91a8, 0x01bc141dd52cb675
        .quad   0x59bdf59436e35d1b, 0xdc9dc04d4d60dd2a
        .quad   0xed1f44bd0f2b8f1d, 0xaa3da07a4e8a3fc3
        .quad   0x0648c5104e0363e5, 0xa5337b6ca90d7f4b
        .quad   0xdd3980c9bf040bb6, 0x689bb496c5ab381e
        .quad   0xc9e948f592fe252d, 0xeecbbd941097e559
        .quad   0x326ccd0bbedc3e9d, 0xee99da7e990338f4
        .quad   0xe860618494fcbf99, 0xd52c68d88771a954
        .quad   0x05e980955965669d, 0x90f738c88f1e1b61
        .quad   0xb6dca5c43429d2f5, 0xc2a35f63956db310
        .quad   0x9bccdc6c41551858, 0x01d53098fcecb2b4
        .quad   0x2620975144042926, 0x307f35ff85b21177
        .quad   0x0432abb26d9773e6, 0xd73243b236a09158
        .quad   0x33aa89fe59280d4a, 0x6937537fe51415f6
        .quad   0xf2d8c2dec2d1df9b, 0x250e4265c85ce904
        .quad   0x8bf92964e44bd995, 0xa7be20e29f01a74d
        .quad   0x5b09a7fe7bdeac4d, 0x6aba38271c777761
        .quad   0x0870103c84991b24, 0x48483a6f8984d1e0
        .quad   0x9e9d9942a40872b1, 0x2070ea48e5f526d4
        .quad   0xabf5433a6b67db25, 0x76b07d46cc0f1aef
        .quad   0x677d29a28d8a4b2e, 0xca6999c8776a8184
        .quad   0x5b4c07e4f3dba0f5, 0xd3dd4fcc6a3481f3
        .quad   0x32e03474de0494fc, 0x666efcfd2e2c2926
        .quad   0x5f137e8e2fe08d42, 0xf04ced76413c2821
        .quad   0x9b87710e93984f9e, 0xc7ba5814ee066b5f
        .quad   0xaa1bcb483047e7fe, 0x9edaf4f1f64aee88
        .quad   0xfbb72d0c2f9a4e8c, 0x6f0c5d6008955650
        .quad   0xbe0739decd039e45, 0x536858864cdb13af
        .quad   0x1fc586249225aebc, 0x7883523d7b3ef906
        .quad   0xd77d743f0548a0ef, 0x582e6743118fd7f2
        .quad   0xfe1aebec7468e62c, 0xdf322490c618e185
        .quad   0x2c343dd5436ca587, 0x7d8a217d0f70925e
        .quad   0x42359af033aff739, 0xca165defa7cf6d8e
        .quad   0xe9e805dfaa8edd07, 0xda68aaf21421447d
        .quad   0x49946b45e95634e2, 0x3272c077737d35fa
        .quad   0x07fab47323dd74e2, 0x5e3cd960cb4047f9
        .quad   0xcc94d607b8c909ec, 0x66e33835c1bb64cf
        .quad   0x115ef5779da048fb, 0x5952c4d159325595
        .quad   0x6ba25e3899906d48, 0xc85fe6edde9ede2b
        .quad   0xb0ef0559ad021364, 0x5a18636c23e3e794
        .quad   0x6eeaa1e7031d9924, 0x7634d3dfe1f92f12
        .quad   0xbfa050e5699b6191, 0xdb8c0521ffe4606a
        .quad   0xdfc9434cb0dd3e43, 0x335f5cc8f977ba98
        .quad   0x394c3d2ec7aa4448, 0xf1f3ca19ae5a9a22
        .quad   0xb023ea7e0119954c, 0x49502b7a18a011c9
        .quad   0x120a72cbb4a0580b, 0x40cd51731cf008b5
        .quad   0x36851a57da156d75, 0xb8dcdcca35746df8
        .quad   0x4d37fd6871fa4eb8, 0x512c91e62d35c31c
        .quad   0x60445b855a5e1684, 0xa6ce0f1d0e7430e2
        .quad   0xb076ac1fcb274b7d, 0xc10862a281150bb6
        .quad   0xa75a1e8a25ae8ab6, 0x208971ad60e994ac
        .quad   0x35143572994764d2, 0xfc9be6f60cc0f56d
        .quad   0xece34e6d7427346a, 0xff469f0842eb3675
        .quad   0x9754ac5bb1b688da, 0xd075da464a1d4304
        .quad   0xdfdf00b41e39cefa, 0x007749854a5cb488
        .quad   0x959215b058149e54, 0xf7f688c06da5558f
        .quad   0x316e448b699def40, 0x39d71df2fbd33719
        .quad   0x23d6a5650e8affff, 0xd7c1d1631559d166
        .quad   0x861f8418f3ff7a5b, 0x4af03c63b2aeb3e9
        .quad   0x460948743639d4ea, 0x10ce0bbfab777bbd
        .quad   0x3eb7a05fdbd2e51d, 0x02578f2a13c4c98a
        .quad   0x540fbe8f9826e0f8, 0x7a803457bdeb2956
        .quad   0xda625866b7ab62f9, 0xaa151d6693adb152
        .quad   0x572e2def46d09d72, 0xc6bc3d22805653e6
        .quad   0xa55751446d1bb27b, 0x81fabd40ccfdacb1
        .quad   0x965b5e6a44b27080, 0x0afb80385f5792bd
        .quad   0xcc5580d63e53cec8, 0xa73e7d760ef30cd9
        .quad   0xeaeda19e148bb67c, 0xf64a5b2fb30041c4
        .quad   0xafa902ace20b63d0, 0xa1ad11564eac573f
        .quad   0xd534d9a681d11231, 0x35d5231f15f66b31
        .quad   0x2c1c187a48bf441f, 0x9e6828cec1d4d0b3
        .quad   0x377e2546de71bd0f, 0x6dffa0fb4f839579
        .quad   0x54696db9afb1643a, 0x23ce95e0cef9d95f
        .quad   0x3c7ac2b61b4b9809, 0x7eba352c251c2c08
        .quad   0x247357f3adf0bae3, 0x0d7f513136c0d4b1
        .quad   0x90598102d9920061, 0x546e7a9a352104c4
        .quad   0xccc6b49419badf22, 0x341aa117931e47a8
        .quad   0x80942d8f2e552d9e, 0xae746d87d481e568
        .quad   0xc12789dba973704b, 0x0284f51524657639
        .quad   0x1e3a8401b2b17455, 0xa2fe0608c56bcc0e
        .quad   0xdcdfd1f20d0604e3, 0x45d4141ce5128988
        .quad   0x6f4083d3fd32fd7b, 0x733999d61e2edc88
        .quad   0x742b277a7ed3108f, 0xf0df3c6d0f657e5f
        .quad   0xd5096d7915761690, 0x91f764a6641e8d4e
        .quad   0x1ca649059cc5db00, 0xfcf46f008422111b
        .quad   0xebf33b80de5af0a3, 0xbaceb6e34e8b30f6
        .quad   0xda39f5f734d0febb, 0x6d3978404e2abec3
        .quad   0x113bc68e8cad7137, 0x3dbfe53472723a83
        .quad   0x2b97c142002d791b, 0xf08159666017fd96
        .quad   0x3110d1ad5728f4bd, 0xa52d5c19dac36526
        .quad   0x33fdf1f81fc6b5d6, 0xaaf898e4417b77db
        .quad   0x0203dc2822d46b4c, 0xcc4f49eea679f57c
        .quad   0x061983a189cd79c7, 0x6a156290691d5fe5
        .quad   0x1c1a7c48d0d5aa07, 0xcd53f95a674244b3
        .quad   0xe8e1a9efce137400, 0x6ad1cddeda582c7e
        .quad   0xa0127f1293da6aec, 0x49e4bba9ac12febb
        .quad   0x4fc9e39323cb8dd6, 0x1a784e641b204c12
        .quad   0xca3dbc1c064831a2, 0x07c468688311041b
        .quad   0x68ba453033e4f720, 0x74a21cbb118ffe3a
        .quad   0xb0955f4d3f7adfe5, 0xd2756139d0d8646c
        .quad   0x01034b734707d2ba, 0x946186c7452d3f70
        .quad   0x4d31915dd4bb4a8a, 0x1a666b2e1707f36f
        .quad   0x74e2b062d5288b01, 0x1f363c0872fb631d
        .quad   0xbb89113c4f6a6c93, 0xd473fbb7fe8f1bc4
        .quad   0x9ade5df9e187069b, 0x3acb52c8c75a8aee
        .quad   0x3755ed5ba58b27e2, 0xf9d5d2da01e8ea92
        .quad   0xf98dd480a8809e4a, 0x24ada8c14dc472cd
        .quad   0x9a83943b3b49f9b7, 0xee1fad7c0ff00647
        .quad   0xa0bec8a186f0cbd5, 0x92dd991cab0ea3d5
        .quad   0x3259174664f6cb11, 0x33ba9e263ffc8b70
        .quad   0x39d18c37ac061ddc, 0x65a99b72c40da22f
        .quad   0x8d0a5457961e37ac, 0x497d676802e8acb4
        .quad   0x8a45fb1fc729ca0c, 0x053e2bc75de16838
        .quad   0x9b2ca2bd05772e9a, 0x7080c459f539cd34
        .quad   0xd2f7c7294c9ecf64, 0x00679d5cf6b1c168
        .quad   0x0b87711ae0afc12f, 0x137433cf5eb15d32
        .quad   0xaa48b38de030c6ed, 0x8c4e183e45511b5a
        .quad   0x57d15701612465fa, 0x31f789f1fcb2062c
        .quad   0xc52c6a1ac128c3b3, 0xe462015c34e5efa5
        .quad   0x9ab1ace2f7b034a7, 0x5e952053a71aa6dd
        .quad   0x244f6092863f6401, 0xc1f9d440605d5562
        .quad   0x00a378921120e360, 0x6d3e4b72cc6ba38a
        .quad   0xf1bd0520827193f8, 0xcf2955de4477d1d1
        .quad   0x502b6186900e8912, 0x4443e68618180e55
        .quad   0xd5b143940efb9a8d, 0x9a7d96d32cb56aa3
        .quad   0x7674b4590f806029, 0xb0cacacb26c0f99f
        .quad   0x2b790c10f21a5084, 0x39e30653f057e1b8
        .quad   0xd5c95873006e5877, 0xd6cd1da2d03758bf
        .quad   0xb17e687c1a72a48b, 0x669d756ecf0cf241
        .quad   0xf12e56f9a853cb00, 0x1416aaf4cc10fd81
        .quad   0x9b2452ac22f5ba49, 0x8b4537777aa90bb6
        .quad   0xbef293a0516467a2, 0x259bd9fbf64b0572
        .quad   0x9ddfe832b1c9c537, 0x7fa36d113e0be08e
        .quad   0x9a277b86d2a26569, 0x5a8e5c8ce7390d4a
        .quad   0xbcd0ec5582f2602d, 0x5447723f04200fd8
        .quad   0x9d38867d9dcf7c56, 0xe7d21d675f5d57a6
        .quad   0x454a74c669079467, 0x72bd44386ca0e8fb
        .quad   0x86f661a515aad535, 0x2ac593ae0f4a9b0f
        .quad   0x41c579340c03039b, 0x8efdca51c8507e07
        .quad   0x59f6ed9c1bffcb1a, 0xe1692a2bcfbc7ad7
        .quad   0xd7ecaece73126afb, 0x5acc5cca03702988
        .quad   0x67434b8503ce2251, 0xe6f3b5d10208e1d2
        .quad   0x29a4c5c791814058, 0x131e0c4124f60229
        .quad   0xadaa958e1f0eeb4e, 0x758fec894d14f77c
        .quad   0x224894d0d67380c8, 0x0ffaada7f11fd8c8
        .quad   0x6a4997b5c35738c8, 0x789a1675cb9f2ed6
        .quad   0x6e52bb13c6c4322f, 0x143f2a06777f7675
        .quad   0xc4e05dc7e63c0c07, 0x5f5f9f584cc6cd70
        .quad   0x7c543c9e6ac05549, 0xa1a8515c7bc85d64
        .quad   0xd8642cab22430bfc, 0x9dfd1a40310e2de4
        .quad   0x85f6c29556230405, 0xe313ca560422646c
        .quad   0xf66366567745cd99, 0x89227eb4b03efa88
        .quad   0x63541c7aa519ed19, 0x471259239a5a548c
        .quad   0xde9aa6f2143752b3, 0x2c4ef5460e6e9c43
        .quad   0x92c9d572e99b739e, 0xe53ebf5c3dbc64bc
        .quad   0x4374256ef76f2d4e, 0xb67a433243ed2318
        .quad   0x837ca35037832d6e, 0xfe667fea13377e9d
        .quad   0x2e8c2c83d8bf5844, 0xe0a35164f1797ce9
        .quad   0x1b2e6186bed02361, 0x3a4c3456e1c66097
        .quad   0x71ab426afcd26feb, 0xcd55b76bc97e65e2
        .quad   0x472f3f4773ebc4c6, 0xeb4cbb49aaccdceb
        .quad   0x4bc232ce7a2178a2, 0x085c8eb6987272c9
        .quad   0x336b7713893a6532, 0xee2012ae844f56a0
        .quad   0x1869edc4984f7b0c, 0xeb67519d73ff8743
        .quad   0x82aedf1b69195bbf, 0x9b9661cd4856a1a9
        .quad   0x681516e6b7160207, 0x6ef4ee985ca535c0
        .quad   0x2e7775292323cd7a, 0x3b9af9042dd65320
        .quad   0xd0a180f1ba958f13, 0x5a3fac04da69d93f
        .quad   0x0360d74eeaed798b, 0x9be081bcd9d44fe3
        .quad   0xe2a078a73401f353, 0x9759eec5ac438c05
        .quad   0xe13cfb0dfbb9b3f6, 0x135c491476b7b810
        .quad   0xbe72d7b1f134379d, 0x2e5996fa8092df07
        .quad   0xf31163a84eb5c491, 0x441c3ba098d6b7ac
        .quad   0x74235737809f1c6b, 0x6fd39dc51dd27c49
        .quad   0xf48731237d9cf5ca, 0x805b9aa7db73019e
        .quad   0xaa8328c926f43e04, 0x9f10f3d45f5a3c06
        .quad   0x00295d0346907452, 0x735241a299bb100a
        .quad   0x342f5d2c21bbfd4e, 0x39e848c054d85b17
        .quad   0x226d600f6cebb7eb, 0x41fa180ef9431d0e
        .quad   0x6bb4041601e91c0a, 0x986203f7efa7f3cc
        .quad   0xf032e09c2731a774, 0x1110024f1468cfa3
        .quad   0xc5590c519c32223f, 0x9bc8b5932b7efea5
        .quad   0x3aebb5a98c3a21ce, 0xfab4c613672076eb
        .quad   0xb1acd8e2038a0bed, 0x10295e83186a00fe
        .quad   0x3c970e98b0d03cf7, 0x49d1f88298b479e4
        .quad   0x3677b0867fba7ee6, 0xa66e19f93ae61798
        .quad   0x87dbe9b18cdd31f4, 0x68292c19b4008675
        .quad   0x2583820ff23da221, 0x803f2ba6084ad1ce
        .quad   0xb87c068a0cf3382b, 0xa41a76488b1afeaf
        .quad   0xc30f7781eb3805c6, 0xadf1cba78bb7c5cb
        .quad   0x8e26fb09d8df3c81, 0xcb0b8ecc2156cb51
        .quad   0x4a5407e5885d7201, 0x53a365f5d2b3bf2f
        .quad   0xed7a91b9f86006a4, 0xf32f26c78e99f5fd
        .quad   0x6dc73519331772ff, 0xdfcfe64b952a5da5
        .quad   0xb80510ea136a70f0, 0x005f8c3b82dbb4b8
        .quad   0xac85fd1abb94de97, 0xbc03084577325e7f
        .quad   0xb77c4e0fbb2eeba0, 0x92ab97773902c5ee
        .quad   0xd62331f5596abd3e, 0xdeb4d4fd33e16d45
        .quad   0x8f9d3dea9cf6617e, 0x81d1cae4df2d9055
        .quad   0xe246dbb5fac276ee, 0xdec76fb7bf39d66c
        .quad   0xb2d1c2dda36021df, 0x25dba805abc19e78
        .quad   0x97fd83f9d9305d75, 0x4f08fa13a90ae229
        .quad   0x6503de431201cdf5, 0x0b410fbabfab1a81
        .quad   0x6f47dc93797f7bee, 0x03ff3cb1532733db
        .quad   0x3154ff59ec88ed36, 0xdf714686d92db19f
        .quad   0x033a677b2873798f, 0x10d635ef45b4b69e
        .quad   0xbc9dcd94b384d578, 0x097cbdf94e9c5e3f
        .quad   0x65b08fef562db6dd, 0x05cd01936ec1a2a4
        .quad   0x79952e578e141949, 0x4d7d1206f7e858d4
        .quad   0x2d12e8417776a732, 0xaabc13360659fcc0
        .quad   0xc45360b284d3f0fb, 0x64bf9c46ea06bdd7
        .quad   0xcd5fe1c4a8fb5e14, 0x1522a9e2730eba78
        .quad   0x76e2dd554e85e785, 0xa5e334ae6163f3e1
        .quad   0x014018d102684b44, 0x46d2b373d4333f42
        .quad   0x7ba38a12ceba8e32, 0xc3579c77caa225c5
        .quad   0x984740b327d918b3, 0x32546cf6c5c4d638
        .quad   0x040f6bd55e7b4fc1, 0x1aec2d3214f31ee3
        .quad   0xfe67f98c09f4139f, 0x5638449beeab3612
        .quad   0x57a57303b0759916, 0xe60e94d4fcb252f0
        .quad   0xd537ffe4e238aed7, 0x42b70b49b60bdf09
        .quad   0xb40245f079554308, 0x1b1aa26040a898d5
        .quad   0x1d118e6eb027dd38, 0x4a2c6a695cf6a4ee
        .quad   0x10184495ffef3a77, 0x5f37a8246c39a285
        .quad   0xa5a9510bdb10e9f0, 0xdf677c154d686c52
        .quad   0x4873baa3fe21a13f, 0x8b3199a721063e93
        .quad   0x5531163b888422d9, 0xa6ef2aef085930e8
        .quad   0xbae0f6143f30c7b0, 0x84793b7682a16574
        .quad   0xe5dec60ee60458e7, 0x15cbabf4bbfd96e5
        .quad   0x2c2163350339a344, 0x6b888ab53aa15f2d
        .quad   0xd3bca14cffdc1541, 0xfcb0efcca9f434b8
        .quad   0xf7cb63fc14778ffd, 0x14580742d76abddf
        .quad   0x19d9a68e7fc364f9, 0x449b002f0f10d437
        .quad   0xe51559b5d8d02b1f, 0x5ee18a1cdba89e87
        .quad   0xf8159b4698a024ba, 0x6bca651198ac0ee0
        .quad   0x834ed8a05c293c8d, 0x354b3d6972def2d6
        .quad   0x3762cace3dc76a14, 0x5e9c09184e1ee849
        .quad   0x7196f341edace587, 0x92e18a54f33a18c6
        .quad   0x6884032a1645a00a, 0x9855452444e861da
        .quad   0x150e15ee4c7792f0, 0x1838cda1e94ae41f
        .quad   0x2a601c01d30ef5d3, 0xa2f93233160a202b
        .quad   0x938c6f85c0a63bf0, 0xa7dd38e87b2d688a
        .quad   0x6509fa3e975b5850, 0xe9fac1a07601cec4
        .quad   0xda29015cc1dd3cb3, 0x1015f8aeb368d908
        .quad   0xf1dea14cfc8ada92, 0x86cbf4f6b8cab47d
        .quad   0x1bd4a18464d368cd, 0x144111dae54bfb7e
        .quad   0xfbc32126e0cf19d1, 0xc1457e47478c1f93
        .quad   0x5c0942c6dd21da5b, 0x3ab7408a1fe378ff
        .quad   0x1bebb14b67b72e03, 0xd467717fa6be3b21
        .quad   0x9d8fd7e6e56819de, 0x8e5ea684f145ac8c
        .quad   0xebb568880c321f4f, 0xee597533f9555f41
        .quad   0x77d52fb0a7f99649, 0x1cf082c7ab8b9637
        .quad   0xbaf9990eb5c0afd8, 0xe979456e287c2025
        .quad   0x7e48ae54c6f7a043, 0x3e7ac7b8e3b352a2
        .quad   0x306fe12c0ccf32e3, 0x09c22b99885360b2
        .quad   0x341b06d0e0a6ebac, 0x030a4f2dd6eaaf4b
        .quad   0x85452f0689e214f1, 0x6047019edb739358
        .quad   0x8ae055c45cdf02b7, 0x15a0e6743a0adeab
        .quad   0x7d966fc892020be4, 0x866d356eaafa9508
        .quad   0x13acb8a5d082346c, 0xfd5fc266ec2f4a58
        .quad   0x66b152b51c3d1313, 0x1895407a700c1637
        .quad   0xd172b5c15524cdb7, 0x5d54820c317577af
        .quad   0x8cc9fb329cbfdea2, 0x74274cbb8c4ef05c
        .quad   0x652e572db5600c3c, 0x2a1c41a54f382ac5
        .quad   0xeb1e8272dd412f8d, 0x6752e01c630ffd22
        .quad   0xc6538bc203a555f2, 0x1dae4bfb614041ac
        .quad   0x679ae60d5b67cdfc, 0x2018faa622177a7c
        .quad   0xa5555c648516595a, 0x43dd292dd69540f5
        .quad   0x191d94f5113720f4, 0xca877092b3c9f641
        .quad   0x8cb416e6ef1a4218, 0xcb2f99a212a01d7a
        .quad   0xdd695e01426ce5ae, 0xf42fe517d18971f5
        .quad   0xee1c39858ab7f63e, 0x4d9e82da915813bb
        .quad   0x866819327775eac4, 0x262a9671baefc376
        .quad   0x61e6d39a49b33193, 0xa024db2e9d4382a7
        .quad   0x05f361e2eab5833d, 0xc6b2d98e5c7a189c
        .quad   0x96f986f5cd729701, 0xe14b6262e9dc23d8
        .quad   0xf90869ef37fc4bb3, 0x528f0e996c2d5a9c
        .quad   0x53734384a42f309f, 0xa93ca2b36931dad6
        .quad   0x8c0ac9d8f8b1ade3, 0x25185cb2ed0ff227
        .quad   0xfdcd6ed747dee35a, 0x79ea2d6bcf052c7a
        .quad   0x0ede95439c7df7dc, 0xe9d58322541d0a85
        .quad   0x0253232a4fa56902, 0xc09caa8efa2fcf3f
        .quad   0x3061de3aa9e7a1e3, 0xbf25dd5d3489f8b7
        .quad   0x818d98251ed26844, 0xe8cf1e0f08727f7e
        .quad   0x01c9cec137d38f71, 0xeae1efc35d234128
        .quad   0x06934d9da98b797e, 0x4b89a1d222c233e5
        .quad   0xc548549a0291c780, 0x61e223ef4eb3e9f1
        .quad   0x230d4184fa42484c, 0x2065d8d1e777de67
        .quad   0x5e80640621592aeb, 0xbaaf00e69a99b957
        .quad   0x276c8197013a4658, 0xb3842c1774772d4b
        .quad   0xc29bf89cb09f6329, 0xa977a62d0c4ba13c
        .quad   0xac642b13e670fd63, 0xf7ee26fb1717c242
        .quad   0xb0bccc0d5b422803, 0xbae5f3f83a9a3aa2
        .quad   0x23ae9becc0bd8114, 0xecbdeb7a67334ccd
        .quad   0xe8338fa9996afd2b, 0x391c7408a6226b4f
        .quad   0xd4ce663116eac351, 0x049f790e256359b6
        .quad   0x9dd051983df1b281, 0x7e77a2e696ba8b17
        .quad   0xc268e716e401de9c, 0x85d7282001b27d42
        .quad   0xac560932f9b81a41, 0xf78756197ae68536
        .quad   0xe2c868096ed2fc40, 0x684f3a4400a6b537
        .quad   0x928c84ae69be456a, 0xdc63da2c45e1db6c
        .quad   0x20e028026ebf3f5e, 0x327afa283f5d2c8c
        .quad   0x07bafe09c3e86b49, 0x887576e260ba6739
        .quad   0xa1b9cfd4cc6b5ec5, 0x74a72cafaa9c09ef
        .quad   0xfe9df81f631c0b35, 0xecba2b21afe13e24
        .quad   0xaa724edccdaa39fb, 0x00cc976d6e1c4335
        .quad   0x0e5dd784be65b005, 0x6bda2a8fea853e7f
        .quad   0x9f6e2a7a85974f8f, 0x74618a50ad8783b0
        .quad   0x6973267e631c2330, 0x060747dd06261102
        .quad   0x5aaba63577bcfb4c, 0x4443f7194e31a5ef
        .quad   0xed10d286acbe246e, 0x06d40fa6a36e2073
        .quad   0x9101d103aa14b85f, 0xbddfc80efda6c289
        .quad   0xe9ff0443e8a2155f, 0xf8156c44828bad09
        .quad   0xdd5c8acb57018531, 0x2a62338434cb650c
        .quad   0x1186ecaf3d5dc2b3, 0xe669df17a3a7c577
        .quad   0x45683b098ccb0b23, 0x0926c6feee159019
        .quad   0x9fd96601a3f8212f, 0xecbeffe82d0f60e0
        .quad   0x55269150d355b222, 0x7d73aaf17231c514
        .quad   0x9608e2708dd739f8, 0xfabfdeaaab07c879
        .quad   0xe86662457f140c00, 0x1b2d95cb182d9fbb
        .quad   0xf45ec5550c0df110, 0x6f89bba8858c7c31
        .quad   0xd11b92cb6d746c70, 0x862987a661b76a74
        .quad   0xe434b69525fdceef, 0xe56e3c17c30c31cf
        .quad   0xdcdbf13fbfcac47c, 0x542b429843175cb6
        .quad   0x1cb68d49d7ef4de5, 0x636673985696cb88
        .quad   0xda830b4860a2d694, 0xd9055c0f78cfdd0a
        .quad   0x57cb4e420bf54332, 0x7d21f31a06855b96
        .quad   0xeb87bd005175b9eb, 0xd98f64fa88a961bd
        .quad   0x9710c75944429fac, 0xfea8d1400adf80bb
        .quad   0xc7e974503f177170, 0xe699c6d32b719bde
        .quad   0x263995f5bf99ecb9, 0x5f1446bfc8f5faca
        .quad   0xd579e1f3d1ae90f1, 0xe566b7bb8309c2a0
        .quad   0xf49ba49dfdbee66f, 0x4b74a52478996862
        .quad   0x35cacbca3a3e2a8b, 0x9a07b7f53b5a4381
        .quad   0xdc2ae9f7ede80ed5, 0x2bbd007497e9b75f
        .quad   0xa602d3c942cb7c95, 0x5f03cebc490c8e6e
        .quad   0x2c3441a6cc12c9ac, 0x95b02c9f53a8bd76
        .quad   0x8eaf5548401fcf0d, 0x859cc96e236c05bf
        .quad   0x79bf7f682337c414, 0x9ae1d6db5aa9dfa3
        .quad   0x066659ecdefb46d3, 0x4bd1a8d8108e87e6
        .quad   0x9072a9bb5d56e2ae, 0x6e9f7cedcd2821a1
        .quad   0x3d03aec4f374ef57, 0xbc600c7a688f679e
        .quad   0xfd6a873f8a7ec861, 0xf527332e88ec8863
        .quad   0x8b13abcdba397c6e, 0xcffd4f8c1c489c32
        .quad   0x684166ed77d46132, 0xac29b61b7ee1e542
        .quad   0xecd9de1398785901, 0x8f5ca169045f9a20
        .quad   0x972ecdc09f5c80af, 0x50858f41723ce54e
        .quad   0x73f386f32cf7a642, 0x2bc649dd25d8b6f5
        .quad   0x537b61d2539af1b5, 0xf584ff0b330ec82f
        .quad   0xf63302f261e56c7a, 0x31e0381e5ee45f47
        .quad   0x24e9adf81e6b78dc, 0xd0e8d7834474338a
        .quad   0xb3243fab85af1d39, 0x6da550581b88c202
        .quad   0x9c954b0c8c361225, 0x1f39660f1f3bdc43
        .quad   0x9e4c17776bc7f2da, 0x20f7dfa61b1bd646
        .quad   0x05be72cc7e4e6285, 0xe907cc955ca745d5
        .quad   0xfde5a5e965602786, 0x8ce41d7fb95bc0e3
        .quad   0xdc27195a883cae42, 0xdcd5c308d9fb8f15
        .quad   0xa92dab0ff172b02f, 0xe135369e5a11ef0b
        .quad   0xd14f2713070c89d6, 0x5273797b19f535a0
        .quad   0x31412fbf7e1501f2, 0xde4f084b817bc343
        .quad   0x856a6ba70720a498, 0x214d12e4529e426b
        .quad   0x0550c519847cab57, 0x0a3ddf0d0ace4217
        .quad   0xb860ca258ac3d0f3, 0x2f82d3cf6ecaad09
        .quad   0xc3637e951d477e94, 0x5e387f4a9ef07cf2
        .quad   0x139fa9b9dacddf23, 0x233d5a63284f1b70
        .quad   0xc8b2344932cb5418, 0xd602c6455d98ebf3
        .quad   0x34ccc081dd2c2eb5, 0x9a9694e542d3e278
        .quad   0xe506de023131f134, 0x0b321207e781bcb5
        .quad   0xd0fab00bbae0b802, 0xb191614fa3ef3b1e
        .quad   0x5f9ed28d805d2d5f, 0xb67b9982920292af
// x planes of table 3
        .quad   0xb5c9ea4c9db965a1, 0x49316eb0f45d731d
        .quad   0xe133a8b35176ccca, 0xe2431ee0bcd7cd64
        .quad   0x8525c53da31f5819, 0xc8661e3a1b403709
        .quad   0x3e720fffdf196454, 0x8a10c16ea52fd739
        .quad   0xac6941f641994ef5, 0x793bcdc809575400
        .quad   0x06b357a98716553e, 0x079dafb8fe63c37a
        .quad   0x80102c2e7e140c86, 0x6cd67cb3193ae77e
        .quad   0x4151d01eba5d0452, 0x5dc29908504372ee
        .quad   0x4a27bb74794dd423, 0xa9627da033f0db30
        .quad   0x865833a97b384bc8, 0x697a076753d0cead
        .quad   0x92959a9522a6c8af, 0x3dff10c08cae9771
        .quad   0x344093eab56478cb, 0x22faefc0934f3dcf
        .quad   0x6a5b5cba638a7e5f, 0x9483f2b6c6c63a6a
        .quad   0xa44485efff94cd04, 0xd7474ddf16b92020
        .quad   0x116971cf790c0c1c, 0x7978037c07da8488
        .quad   0xf179cb8f42d3b7c5, 0xe7a67cc5d6177cdf
        .quad   0x5de479a4cdb30e6a, 0xbd2b44943acc9e0c
        .quad   0x3f5f3a86ce152472, 0x8536ee828285fdd4
        .quad   0xa277956d8c55e79f, 0x0bd9f65100393ed5
        .quad   0x0098f9710a2e5102, 0xd80dc0e7caaccfc7
        .quad   0x285c6ad24729925d, 0xb54b0437a709fdd2
        .quad   0x0193bdf6a766adc0, 0x120e01f247e7f02d
        .quad   0xf9f22417117462a7, 0xc1e923b816ed85c2
        .quad   0xd370347c2267c4b6, 0xa1ad7219f51940b7
        .quad   0x3f1b099fa1931979, 0x375908b022fb1157
        .quad   0xd69a0e6a6dddadda, 0x39644c6e1aee64fd
        .quad   0x37e843544139f25d, 0x9056a9b2b8238c69
        .quad   0xd80a3d43556b598d, 0xbd5c70af52698991
        .quad   0x15db147ed02bb32c, 0x0b56d594a484a7ab
        .quad   0x82f2226b45b9a851, 0x5f87041a8e05022a
        .quad   0xd5a3c236fb8b9e72, 0xa3a55f664be6f6de
        .quad   0xaa596043f9fff00d, 0xc2aa9fb6e6f52439
        .quad   0x0beb3a8d7dac5383, 0x646d189ecb4ad0e6
        .quad   0x3029b5edc59e1adf, 0x75b0f55dc9bbdd7f
        .quad   0x2cb5e5ddac16f0d5, 0x2bc7ffb18495f66f
        .quad   0x40436b5175f10f14, 0xb333d84200476117
        .quad   0x8c6251a44a1137c5, 0xee27cc62a7de96bf
        .quad   0x6b2765201e365bea, 0xeaaebfdff7c425e0
        .quad   0x3402ea540fc23159, 0xdf404fd077c92942
        .quad   0x01fc72a19b1fb7ed, 0x363fd2dab1b3ff22
        .quad   0x1791672df5c73526, 0x764333210c70803a
        .quad   0x87caf2e2f5dbd03d, 0x0ec35b34437f6012
        .quad   0xb4620afd10d5beaa, 0x3ac7ec3597aa661e
        .quad   0xa05b5de9468f9311, 0x1da4eddc29de0460
        .quad   0x74cee82d24268748, 0x3e0da9fae932b5e8
        .quad   0x7ef6aba88c53877a, 0x04f4e43a4675517f
        .quad   0x38bb6d44cf79f034, 0x96036e8a90b367ff
        .quad   0xff9ef58def7ead3d, 0x91bcbfaaea1483ce
        .quad   0x35df4f85dff41b25, 0x3eb37110e5b7d9b8
        .quad   0x2524fadc46d4f67e, 0x27761593a59ae48a
        .quad   0xbf07c4613217b9a8, 0xf89cd134e8a2f4ff
        .quad   0x85abbb67fdd0e99b, 0x0d90835b90bc08f6
        .quad   0x1cb6614d59693053, 0x282297a84eca03ef
        .quad   0xd70df25d02883ae6, 0x2e9e537a9b42d924
        .quad   0xe3c4364cd5800dca, 0xc512d342d9588287
        .quad   0x741b9d838db05bd1, 0x1e25a789901ab059
        .quad   0x8ee0d3c604fb546e, 0x933d9866c5e203b7
        .quad   0x9e9a31128e186440, 0xf3fdd9b8a18e2a83
        .quad   0xeb6630a681bd3b7a, 0xa43b66f274132626
        .quad   0x5567d676f2f2fe67, 0x38f17fc1cf10fd5d
        .quad   0x69b4237f43a099a9, 0x2436d4a57112d45b
        .quad   0xcb6ef9321830f15e, 0xb6f53e0a6b1ff378
        .quad   0xdd22c613e4830d4c, 0xcab37b7bcbea48f7
        .quad   0xa91197d381a5cd0f, 0x481b93fad4fd85ef
        .quad   0x539c90160689062e, 0x28d04e8e4ba86963
        .quad   0x489e5ae19ae00a8f, 0x5e9d570f975742c5
        .quad   0x79b491ec48f19f48, 0xfb45996fb588c6a6
        .quad   0xff73b6043abdeecd, 0xcf377e180bd5e2bb
        .quad   0xc6cebf7019fba510, 0x8125d1ea03a3e85c
        .quad   0x6659d542b918ad00, 0x651eb88165866b84
        .quad   0xd13dafad43a15dc2, 0x4e794f5fe2ca846d
        .quad   0x4920c26029765b7d, 0xd33ed8610d9282f1
        .quad   0x829596390dade9d5, 0x47f840b9a5d38030
        .quad   0x42311db3fef4ce7d, 0xa6fae522da23e935
        .quad   0xea10f1f52ea1c4ee, 0xa2391e3241e35837
        .quad   0xf632f742ad0ed66c, 0xe8cb090684be8618
        .quad   0xf4a94b16722ddf1f, 0x6d84b051dad35aa2
        .quad   0xa1d766662c309a57, 0x2cbfd32adf867d60
        .quad   0xcdca058cbce225a9, 0x61d4a2e4de7a6032
        .quad   0xff7608079c3ed484, 0xfe17ac27d814d751
        .quad   0xb21d96dc3003b4fb, 0x44b1a0762a8819c3
        .quad   0x067d6c68ae72c3e2, 0x7dab771c0225b6e2
        .quad   0xbb34a5543fca21ec, 0xe820fca6be6e0a3d
        .quad   0x33c8d934ac1013b0, 0xbcb4d1ed62a29474
        .quad   0xf131406dc3840025, 0x43193e5ea346d1eb
        .quad   0x763b545977ce6a5d, 0x43e5e057e5e10cc8
        .quad   0xac87fc612d3156f7, 0x659f39dc901aa4bd
        .quad   0x0a0c30ba9e2bde28, 0xdef64e0f95c83dee
        .quad   0xc69c262ab151bcc5, 0xfc1dbe89e62d720d
        .quad   0xac74ceafb8902dcd, 0x1b12175f80e114cd
        .quad   0xe7dca6f9e0bfacad, 0x5cd3efdbc0cd0de2
        .quad   0x07f47d29f4b49abf, 0xee9ac49cfbf275e0
        .quad   0x676e5b3930193a9b, 0xe16d4d3fdbf720a1
        .quad   0x2c197a0759d2d49b, 0x91c344cf54c625f5
        .quad   0x0c978152c882bbb8, 0x0e30b1d24fb559bb
        .quad   0xd7e13964eccbc26b, 0x7ef6127f97f1fb4f
        .quad   0xcee539ba69c9316d, 0x8a506535f48712c4
        .quad   0x458a48aeabd5299f, 0x6593de4179b9c3aa
        .quad   0x70d19c247508e632, 0xfbeadf853363548c
        .quad   0x29d6604e9fe51265, 0xc4cb02e305c440cb
        .quad   0xd23e20229f6ef8b9, 0x0baed456fd4a5af1
        .quad   0x88e147b7b555b07d, 0x685f5f9c5e968314
        .quad   0x738398ce16d19ce4, 0xaea1d55e1ac690de
        .quad   0xb2460dbcc2c7eff6, 0x6a6d113d6cb185cc
        .quad   0x41e2b1c73b2b6a0a, 0x7a959ca42c9a4d8c
        .quad   0x37070164eef8d5ad, 0x5f3e2b228139e521
        .quad   0x8458d465728919ab, 0x0374d138cec28df0
        .quad   0x39944821e10b842c, 0xfe90b7ad5ae7a5b7
        .quad   0x1959c73c3e6be982, 0xa1c31aafdcaff678
        .quad   0x68627b72510a4cac, 0xb54772cf0383e54c
        .quad   0xed117fedf170d5fb, 0x3ad5e62cef777c04
        .quad   0xd460f22472dab701, 0xcafce75cd4afbbe4
        .quad   0x0c54a547fbf247e4, 0x08351b22865ce8a8
        .quad   0x13c5fd96f843150f, 0x4709d6005e254bf7
        .quad   0xdc44f8dbc96cdc49, 0x4f2260f5f4e6a5dc
        .quad   0xc807f238a84a7ad0, 0x8b4ec15b3452631c
        .quad   0xa564d1bb55db4f36, 0xa68dd152fbcde4ab
        .quad   0x6e9dab9cd03af2c9, 0xf9b0609f1134127d
        .quad   0xb1124a0c1c1faf0a, 0x7945a69246ee4bde
        .quad   0xc71b498e9dce3051, 0x9030af5f71314ba2
        .quad   0xc3fdc7f64cbf8e44, 0x8f5b70e9901b4a58
        .quad   0x44f40ac4012a5deb, 0xfdc3002d6da52571
        .quad   0x701571c9f16e19f7, 0xd8730610d608a042
        .quad   0x3eaa9a2c427f3611, 0x61bae056bf1161e9
        .quad   0x89594fc37885f5d8, 0x2cc2cf51d351e719
        .quad   0x0941225c35a49965, 0x2cbe35069150dfda
        .quad   0xb3c974ab9ef7f7cf, 0x24176bd51b76551b
        .quad   0x3bb2bc863892add0, 0x12af2373447300a0
        .quad   0xdab0c7d8ec1d7635, 0x32152db4ee653417
        .quad   0xda0237f2452f81d6, 0x7c46750a019f9368
        .quad   0x129d5b39c95fe7a7, 0x3b096ac3473d0eec
        .quad   0xbcd86093d8d72e0f, 0xb3201bf08867fd1d
        .quad   0xfeb908d8274dfe1a, 0xdaf90164314a0089
        .quad   0x79a036f7f505e329, 0xb3c223b0bb280d8f
        .quad   0x474db0c244677cd5, 0x80ee54894388c6a7
        .quad   0xbc6982c430ea24de, 0xd923c52fc23bf77c
        .quad   0x21230da65b71ef94, 0x2455f86b3257ce99
        .quad   0xce6c48846dc6d428, 0x4ee668527c3ac672
        .quad   0x3f16989ef8e76a60, 0xdab9cbb8215d2ebe
        .quad   0x7e2e52a39b671673, 0x3ef48b5788b2c8ec
        .quad   0x1874516b419cfa31, 0x94093cfd6e39a75a
        .quad   0xd96d5cbf05232d69, 0x0500b592a6422635
        .quad   0xe60d9aa2e5850401, 0xa62f7c4340bfd944
        .quad   0x56074fadd20ae403, 0xca1b99dfa3fcb1e6
        .quad   0x9172f709f7fa92a6, 0xd3a6555c85405c72
        .quad   0x5784ed1ea0417796, 0xfdd86182ac7f43ea
        .quad   0xeea5761bd7869ab9, 0xa934bbd9e95b0ef6
        .quad   0x921acc0b594e4843, 0x124081effaaad9d3
        .quad   0x5431965f5d9d0fde, 0x4d870689dfc29b5e
        .quad   0x7757735aca8ca04b, 0x41b5c43a42dc2867
        .quad   0xe8f0dce7f0efff28, 0xad51556e58877c9a
        .quad   0xee39dfda66e92f16, 0x175494cd744c5cec
        .quad   0x52a0890019252a16, 0x1c3d08aeadf13180
        .quad   0x8e5e2648d3401975, 0xc466a01d9dafda57
        .quad   0xa7ce48be7a1f453c, 0x1ec9090897829c0e
        .quad   0x2d217a712ba5c3ab, 0x8e7be9a44ed64b68
        .quad   0x063fbca3168f01f6, 0x4d563ca20ad71e0a
        .quad   0xbbdb7b281fd826cb, 0xc3eed2134f9e96be
        .quad   0xb033a3ef72718aec, 0x2e260b573689abdf
        .quad   0x7679a20ceeaea579, 0x535424583cd4b0ba
        .quad   0xa10312a0ead53276, 0x520347ac59c8ec11
        .quad   0x8e8ae5f785669d2b, 0xe9d0443b01bda554
        .quad   0xd95782a1b66b2ed2, 0x5571baaa5849dbd1
        .quad   0xc7bbd85aebd3aa7d, 0x36985c26a8f2356d
        .quad   0x0b9d3c2761bf62ef, 0xc416570ced204ba2
        .quad   0xe6c81e908c858ca2, 0xc359c9d7e004c927
        .quad   0x4417d6fe628213d3, 0xc2e0345484febe20
        .quad   0xab90c664039c4980, 0x4f7f705b2f7a31f1
        .quad   0xee1474120d018364, 0xf5d2bb9a6610332b
        .quad   0xf6e361064e896d73, 0x2e5a1bab36178dcd
        .quad   0x9c7889323827e135, 0x0ac8450a51eaac2f
        .quad   0x84bdd4114b769e4b, 0xbb575e3ccf61bee0
        .quad   0xd501fa7b999c56a2, 0xd6b4c2928b5dde82
        .quad   0xef629b387e8a8dbc, 0xa3ed7fe9b954b701
        .quad   0xd90945dde14871a4, 0x4926e381b4e522d3
        .quad   0x21d0842a3e96b1ad, 0x99514c183f353c09
        .quad   0x718534fa630398ee, 0x700daed509898fba
        .quad   0xaa47d9f4b7fe34de, 0x763bbf867163b915
        .quad   0xd1da023edddfacdf, 0x96521766ed7dd60b
        .quad   0x545c543645075ee7, 0xc1e7da70a26259c2
        .quad   0x14d0c13230abf62b, 0xf5c9a13b895983bb
        .quad   0x7862161f96e2b33d, 0x107c2d7e486313a4
        .quad   0xca6e2e39a0dda137, 0x07d038aa317459ca
        .quad   0x1e2d8415b061d7bb, 0x9d1bf5a6c124d140
        .quad   0xfe267c6c047944f9, 0xe3e37df6926d9ec9
        .quad   0xd4c01e2e547cfdb6, 0x469f6ab1d8529c1d
        .quad   0x6e813c7dd5ccafb4, 0xa4f51394afbe8e69
        .quad   0x07ca5c3732a3d16c, 0x30773d11ea7f7a2e
        .quad   0x47010837f0ba0940, 0x512928d35605154c
        .quad   0xf5b7f8f9bdc125ab, 0x55c88fd84355c0d8
        .quad   0xd317a4f5ff66af0f, 0x2eb8e43c48f0275c
        .quad   0x925c12ece9b65da3, 0xcedb0443ec2811ae
        .quad   0xd7db794406769749, 0x1e42ceeef4a4bfdf
        .quad   0x39a4b2e2f98b5f4c, 0x71a130804afb3dbf
        .quad   0xd2cd5374953f9e24, 0x3a30b0c92b1e8ca0
        .quad   0x1b4e772b1e773368, 0x7b522896100eac3b
        .quad   0xc1c109b065941ab2, 0x14ac770713c3d2ec
        .quad   0xfd959511cc90e45d, 0xdfff2d466b4145e6
        .quad   0xf57b9e674403a523, 0xb78a412d847e44b7
        .quad   0x6de0cb95e9f6449c, 0x331afa1563fa0830
        .quad   0x865d8ec794176455, 0xcf83790ff4da0869
        .quad   0x3a3005088f314749, 0xf25ea71d2bf0d7e5
        .quad   0x4bad6b58535db236, 0x43b5c08accd41b7e
        .quad   0x6d920957d6150493, 0x000dac84a9ebfbd1
        .quad   0xbb5b4b0d569b82b0, 0xe4412ac49c3b422c
        .quad   0x194e2e43cf32f141, 0x9c39e72ac18cfcfb
        .quad   0x3305bbc79dde840e, 0x37888a47e86e9ab7
        .quad   0xdcd360a0ef9e98bd, 0x79fcc730c6ea79ab
        .quad   0x3b0aa49f941fb74c, 0x52d56b1ba67fb94f
        .quad   0xc4aa62239cd7fe8c, 0xc39f5cf6a80ebc0a
        .quad   0x695201f63c89977d, 0xce2f293e3ac7fa8e
        .quad   0x6978086cc5763fb7, 0x45d15e50564dc85d
        .quad   0xe4331e1654c2f1bc, 0x85af4760c7d64311
        .quad   0x914c3aa72252749a, 0xdabc3e230fb7db54
        .quad   0xf7b7267fb4c489f5, 0xfe627a43cadfbfa3
        .quad   0xded6acb6b09bd0fa, 0x24cad633eadf0034
        .quad   0xa4be25493d5e4df5, 0xfb19bd079a850df3
        .quad   0x86891b324b954488, 0x61595c1eb5a48696
        .quad   0x49dbea638bcdfe4b, 0xffc9c34e57b81c88
        .quad   0xa335effb425792d7, 0x4df83b1d78566464
        .quad   0x5385ede1a832d134, 0x86f6c690961e7950
        .quad   0x5c8268bbb4c2e5bb, 0x14c3b6528ef777e9
        .quad   0xa7e7d15a869d5eda, 0x63459df79551429d
        .quad   0xb2ce56d8a8ec020e, 0x0ee08e4b3d5162cc
        .quad   0xab5201d0de204456, 0xd61416ddad8c657e
        .quad   0xa88a2512bfb8a54b, 0xaaabb1ad36f87666
        .quad   0x5ddd3587c8044b17, 0x23770632de24b0fc
        .quad   0x9ae3c97bb57d20e1, 0x01dde2049b2714da
        .quad   0xaea06f92a1ddd34d, 0x05d8dec831300b2f
        .quad   0xa710669119fd67be, 0x8bc246e2ef4ac8f2
        .quad   0xb3b5cb06dcb39703, 0x80882abaae6d71c1
        .quad   0xa189dc284686b0c3, 0xcb2506b3a0277c7d
        .quad   0x2cf907ba3eac6acf, 0x84a55f75f4b07dfc
        .quad   0x0b68a6444c93d131, 0x72540d16409a5bda
        .quad   0x90fe4e135da9bd96, 0x2d21b88c7ceee630
        .quad   0xdc6670ebb790c738, 0x88c4a8ff865c8c1f
        .quad   0xbd725358f7746d4c, 0x85d62f34d488d9ea
        .quad   0x091bf2a9d376f8ca, 0x04c403d87db0ac54
        .quad   0x818ccad620db8bdf, 0xc2e3d4736e066ab7
        .quad   0x9b75784da987719b, 0xd6496b17a5dd8a5e
        .quad   0xf1a30aeed8197756, 0x000283431791fd3c
        .quad   0x09612bd30c0c2f35, 0x21fcc27d64ae9c7d
        .quad   0xaaac84eaaebd5c29, 0xdeed3a1e7c1254e8
        .quad   0x92d244b87e898ae2, 0x9ac5afa3d26dc733
        .quad   0x39dd6408e5cc1614, 0x6445a5c7cfd104c9
        .quad   0x3434b4e1535bb02b, 0xd8fdba5611680bcf
        .quad   0xc71467ac87018ca6, 0x22a07ffd2ccff433
        .quad   0x5433dac366c503be, 0x7eb99c723bf2475f
        .quad   0x40357330c606ea18, 0x27fc76adde33f9ec
        .quad   0x70cd8b77ecdc9047, 0x9576e5c3a8e7a3c9
        .quad   0x0f58082a9609e551, 0xd961cc1d5464bf4a
        .quad   0x06d556118abc0a4c, 0x9580a6d1130696d7
        .quad   0x38e952c670e43ccf, 0x7818fe9f0f97aa24
        .quad   0x2da2742ace1fce5a, 0x1324e12f099edcc4
        .quad   0xd2a770bf00758f0c, 0xb90f76c95aeb99cc
        .quad   0xc399b49c9b95ff50, 0x08b349eead9517af
        .quad   0x104135b4cc015bcb, 0x1c03930412e97bd1
        .quad   0x5dcd0eed4e397391, 0x02f944154623b806
        .quad   0xd0f171d6dcbcd869, 0x9bec35970b607b9e
        .quad   0x052a2d7d41638b50, 0xff9668053c691644
        .quad   0xa5f2f08c25857be5, 0x51f86ca3cfc3eaa8
        .quad   0x1192a03e8350c964, 0x83746836420a7d71
        .quad   0x0b597238ed70bc17, 0x6cc9da91b50d4cfc
        .quad   0xace928d22fb61123, 0x8526e69596fe97b7
        .quad   0x4ca0f02319685a0c, 0x5d69e44963134e9e
        .quad   0x1ac9b4505269bf47, 0x6ac9dd268e30139e
        .quad   0x95ef3e6314972dd7, 0x03041084201da19c
        .quad   0xdfa260147f2ab95b, 0x2fc00fe99ed7c964
        .quad   0x4aea6b5dd885be29, 0xa93cda0b2830a64d
        .quad   0xa087765464f477df, 0x79aedd16a55f979a
        .quad   0x7d2a92f404d65947, 0x2252d7d6bde4094c
        .quad   0x657e7973bee60736, 0x76e14f63ed8f5311
        .quad   0x2174480f4a602c96, 0xb86e2d7f73c77c18
        .quad   0x2fbc3bdae3ef7a9d, 0x8e781d35a672aab0
        .quad   0x6b4c412f027f8343, 0x99ef2910cb8dbfc5
        .quad   0xc52d4ceca56d160b, 0xc8f7aba5f43357a5
        .quad   0x33279413236141b3, 0x078038904e86aa42
        .quad   0xe80903ef5ece0dc6, 0x36d99e507f7e697c
        .quad   0xedd8fea6b171e20f, 0x7461cd995900e5eb
        .quad   0x49c7f5d96df5d2d0, 0x1ac6f582a330bff3
        .quad   0x0acad070e8e6e135, 0xb063231e89178169
        .quad   0xcfd481bc75123e48, 0x56496c7d68e97994
        .quad   0xe753da08e36072cd, 0xa2dfb0f84baee2df
        .quad   0xf10cfca6c80b572e, 0x03508cbc925e9758
        .quad   0x27e1d62754e619a3, 0x678851840e1b55af
        .quad   0x95dd305eb7f3c123, 0x467b5450b68309cf
        .quad   0x1c050c99329be615, 0xd9d3318233a7c910
        .quad   0xb45d31626a983b17, 0x94807a6a4759f53f
        .quad   0xb0a46e57a36de22d, 0xe996e3244add8d8b
        .quad   0x235fcfb0f5389ff0, 0x464c198886aac164
        .quad   0xefc713835b620653, 0xb00b96649d66bb37
        .quad   0xb38b05993c4733d2, 0x6ce0391a4e8e7b97
        .quad   0x0eadf567515dd624, 0x0a5b96941e5bda66
        .quad   0x7c7983287d198723, 0xa977f1a7e75df596
        .quad   0x117cf944adbef422, 0x2c1f8f25d94cfec3
        .quad   0xd81caae916881b75, 0x715d974a5687ef49
        .quad   0x80ab0167d585d0d1, 0x82d8b211517cf175
        .quad   0x247b0fce4a985397, 0xace442f5e36aed12
        .quad   0x82b0302ebbe4881d, 0x9b90f3797835b32d
        .quad   0x5cbb948141645558, 0x298ade25adf959ad
        .quad   0xd0644462550e1d45, 0x911d177372407971
        .quad   0xa47a2e43edc214c1, 0x1fa573ad1bf838b8
        .quad   0xb46d90120f5a4545, 0x1244ac02572e7476
        .quad   0x80a6398b031785ac, 0xcd8b1c0c756712b3
        .quad   0x29306d7f6438f340, 0xd780c374eb8868e1
        .quad   0x667efc96df840c50, 0x328b237b029d8efd
        .quad   0x4690bb0259525ac2, 0x512c1ba47cf7cf49
        .quad   0xc180796bb21c9635, 0x5eb8e8dbf781133e
        .quad   0x19f374710f38f787, 0xf62e423deda7865f
        .quad   0x94f5c3be6db62279, 0x4d947ca6f00df5c2
        .quad   0x7e5d05b089496cc0, 0xa7733f108de6ace6
        .quad   0x1f89a0c93d423f20, 0xe74b971f3dd47180
        .quad   0x97e8a1424b6d65c7, 0xf8d12f23f5660e7c
        .quad   0xac30f2fe51372bed, 0x82e8a25029137948
        .quad   0x1425426098a2412c, 0xeb2ec480aade8846
        .quad   0x221d596390914a23, 0x97eaf2f411725484
        .quad   0xecdeb5ee02ab582d, 0xa8c4288c7f0112ba
        .quad   0xd063e565d8154a28, 0x9c74013dcd939c41
        .quad   0xabd5ab4d66061a75, 0x0e93049eb053043a
        .quad   0xb3eaebbe556a66e4, 0xd2fbe0e3729faee3
        .quad   0x9eb4281cb71bcd0c, 0xa79fffed1022379f
        .quad   0xc063aaa25243df5b, 0xefd9c72739481924
        .quad   0xbc59d4a5528b4e72, 0x226ad55744cfee6d
        .quad   0x125935321623a105, 0xf3fc0a8cc3487611
        .quad   0x011395dbe1936122, 0x981c671059234052
        .quad   0x5c3261127d5f7a00, 0xa94dac760e981906
        .quad   0x6b7d0cfba7770766, 0x5e16a62af8a1df8f
        .quad   0x0cf7fa67427682eb, 0xda9ed1172b4e4f77
        .quad   0x757ad42ce16bb4f8, 0x64de04b9b2026fbd
        .quad   0xe0ce291cc7aa56f4, 0x273ffe33ad22a0a9
        .quad   0x19257e9842720297, 0x91cb86a39c0956e8
        .quad   0xd86fe7b35bbc0e08, 0x9bc87b34558ad975
        .quad   0x05126bb1721bddab, 0xcde065bb765d6e07
        .quad   0x2bda6600f2c2d497, 0x4ee60cb8e22dbcac
        .quad   0xb462988903246b84, 0xcdb57618d77ceb21
        .quad   0xbef1edf9c26f2a69, 0xc75f3a130bc0b947
        .quad   0x8e52dd26e7203e70, 0x04977dfdf7c05d34
        .quad   0x1c01ab335a151ca4, 0x5d9d00a8049601dd
        .quad   0xf401c1939d75dc02, 0x7acd2ae4401a9212
        .quad   0xa725d34c490d5e5f, 0xd5363078a017f30d
        .quad   0x6754b85cb6b48edf, 0x844724f5b778e841
        .quad   0x50ca4f48ede9ea3f, 0x0a5e812dbedb4e90
        .quad   0x19858ada70fa1cc8, 0x34071f7e8884d9a4
        .quad   0xa97e4bd401c5d197, 0x75f10b9da41e7e98
        .quad   0x26965efef9e7bf12, 0x9a3f7d1355180419
        .quad   0xae6a6b0dedebd6c4, 0xfc2bf6bc9d96472a
        .quad   0x17de2134e29d46b7, 0x7cb49d9826d89622
        .quad   0x07e3071155453b89, 0x0df39722a441aff7
        .quad   0x2dc799de1df2127a, 0x94d86a32532da210
        .quad   0xefd1bfa54a2dbc95, 0xabb0e63c358dfa1a
        .quad   0x1f3326125342044e, 0xd7f0697a4419a626
        .quad   0x1752c8e1df8a49fa, 0xb77285e77ab3de37
        .quad   0x3ae18a0b7ed5bddf, 0xaaa093c7a35e2999
        .quad   0x8de51d62540f2187, 0xc7f848f0be24eac6
        .quad   0x8267ab149dd24a3e, 0x7a4c131d25fdd0cf
        .quad   0x5a8d74d3a17f7e2d, 0x0f3ceba8b12aaaef
        .quad   0x26daaa2b6949d88d, 0x472e88c0352d5759
        .quad   0xaeacf92d5a2a2431, 0xc2cab0ca4b7ccb5f
        .quad   0x1a4fc24be8efb8b5, 0x386e3cdf95211f7e
        .quad   0xf64ae748bf2afbf6, 0xe56f4da31cf65fe7
        .quad   0xbfd84c836cd7e8bb, 0x61b60b8893bf5437
        .quad   0x6ee1a698650a1c46, 0x93d4b53216c1c0b3
        .quad   0xb4dd2ef0e31b9755, 0xdf52d9643910929a
        .quad   0x5f977707675fa264, 0xf492acc6a087c52f
        .quad   0x23522dea42ff47ec, 0x885dce9833588a66
        .quad   0x232d4508aed70e48, 0xf779387f01f37e6f
        .quad   0x6f97f5e064ae0a5e, 0xf7f35181cb0f8832
        .quad   0xaf4e113506c92f01, 0x811114abd63d07c8
        .quad   0xd7ce26b9f29a04da, 0xe5b666fb8316bcf2
        .quad   0x0ab29802170e2e23, 0xa4972bfe046fee6a
        .quad   0xf4bb0e85133bd8d6, 0x725ee71b60238d41
        .quad   0xc052c59173e8ae1e, 0x795d596354e50fc1
        .quad   0x6a620da844eb5263, 0xfeaf1bcf484ac5de
        .quad   0x7a9626b7c348dbae, 0x9b3780332465f552
        .quad   0x1dba211141494c19, 0xf6f850f884af9edb
        .quad   0x324ee6052732bd7c, 0x320fd41f31daefa7
        .quad   0x0b99d9976e2aa269, 0x6f6d8b01dbaf800b
        .quad   0xa3ed52f8fb69bfe4, 0x7ca2a5376b3ceeea
        .quad   0xde6e4a5348c6f451, 0x6e86ad0795090863
        .quad   0x4e6b710dcaded629, 0xd3625b0c41b5223b
        .quad   0x8c8c40a4bef13652, 0xac96ede3f3cedfd5
        .quad   0xfd9722e8067303cd, 0xd71a63b641f217aa
        .quad   0x7e13a4ef57043fd3, 0xed791c9138215116
        .quad   0x86f7e647b25a2ba4, 0x7b22119ce9f7c2c0
// y planes of table 0
        .quad   0xbe7d75845dc328d5, 0xe34b5ff642c1725e
        .quad   0xe22be15194b81c12, 0x3c02bd9d43584e38
        .quad   0xab38f065fcb8ad52, 0xbb54e6cf834abc0e
        .quad   0x44b4664d8652d8e2, 0x08f868c053794058
        .quad   0xd9a3c02cd5f51f0f, 0x38f4248a9b769bc9
        .quad   0x369e30d2fe1a943f, 0x21513fc09016576c
        .quad   0x2631940b7d32202b, 0x3e077cda30e392cc
        .quad   0x7bc34e711a76ff5b, 0xacff50ec56e47248
        .quad   0xd66453112eda138a, 0xa874a0d90a071b40
        .quad   0x090f2605cc45b1ff, 0x9a8c2dc522d2af63
        .quad   0xbefca86fc5b78708, 0x6b2b22d2169e94b1
        .quad   0x476b43821e310d9e, 0xb292ae8a5be56cc4
        .quad   0x788ba55071d2cb46, 0x3746f5595cdb449b
        .quad   0xe6e91edfba004ae7, 0x96628f586b7c6657
        .quad   0xeee668fa4da9ad5c, 0xd1d8a0458c95668d
        .quad   0x6b56f79102769c06, 0x3cb96c9533ef6b00
        .quad   0x1f4432e72076286e, 0x276ca47b3871c364
        .quad   0x4fe820498ce2a802, 0xef4e1b0b69125495
        .quad   0x2dff09e71404c6bf, 0xb64a3fe41d169473
        .quad   0x1b5067be948d7e54, 0xdc88934dc5c67e06
        .quad   0x4697a7943b0179a3, 0x35fbaaad7616f72d
        .quad   0xa8a4601d83c38dd1, 0xc699b46359ed3355
        .quad   0x1db4d661cb6c2776, 0xcb4d84ad2af73e97
        .quad   0xc5359eacf31dce98, 0x1d84cb6fa674097c
        .quad   0x7d000f28aefc165d, 0x2f7198ee30ab6063
        .quad   0x53e2482842d00f16, 0x0c77f726629ae4e4
        .quad   0x9e24acaea728b38c, 0xbbf088f3537022ad
        .quad   0xde64263075812a47, 0x0f5e2ea57a679f9b
        .quad   0xdd1f1303305d98f3, 0x9f2fae3ab63e8c97
        .quad   0xfca14d482cb4eb81, 0xfa8e30fa644959c1
        .quad   0x631ccb74a50e9570, 0x7d110da7d5c5d9bc
        .quad   0x34a9446254a431df, 0x3067c8295071f430
        .quad   0x4c57f9189732f5fd, 0x57d59a4ccfa6db7e
        .quad   0x647da1ea183bfd66, 0x6ebdfb6f7dbec21f
        .quad   0xff15ec51ed5eb0e1, 0x57ce90de6a403e8f
        .quad   0x29c959d35d9fd117, 0xa415ede0b0cdbd20
        .quad   0x658839e85bc99346, 0xaff8347e5772dccc
        .quad   0x995e263e889ea4fb, 0xd1e329412001a889
        .quad   0xc988e132f1bcebb8, 0xbfb5a230f322fa44
        .quad   0x98c0b47a447ba982, 0xcb8e34ec60a501f9
        .quad   0x0905e5c1fd01a3c9, 0x64caee1ce864cb83
        .quad   0xf54c3a6ab2b160c1, 0xdf96a7ea2738be05
        .quad   0xc065258a04f85aef, 0xc557c950edf33a30
        .quad   0xd9f76b0d8f810b06, 0xc20b3dacaed93e2f
        .quad   0x1b9505f011d779b1, 0xba493fc58f7713b9
        .quad   0x42bbe4c3a3f4f46d, 0xda1e06af41ff1a49
        .quad   0x0a9137f3782f1010, 0x264d7ba0e3ed49df
        .quad   0xad16640b0ef00aec, 0xc550c05ba6c23b49
        .quad   0x14c6a90d569c0b3f, 0xa8010cd61e349300
        .quad   0x62dc2df14942c6d0, 0x3be0545b7479a2a0
        .quad   0xc67cdcb1efc02ca2, 0x92aec0c50e35b781
        .quad   0x36b7e3211d935051, 0xc22a4acad9b3510d
        .quad   0x0cf1f76342f10ddd, 0x684e155d986d6b93
        .quad   0xfb17cddb698f7dde, 0x6f52a9a64e6e1253
        .quad   0x77d1ad7fd48b214b, 0x12eee6a469f2b3f9
        .quad   0xf1577e4e210e3914, 0xb4bbd18e33c8ddd7
        .quad   0x522eea735b7815d3, 0xec28b4725c5becef
        .quad   0x2cfb1c5fc6d75485, 0xba5b0858d8c77765
        .quad   0x70e8805ca996f58d, 0xbc19199a97c7f64e
        .quad   0x5fefeabe6881e817, 0xfc0062774fb86aa0
        .quad   0x0a89054164737329, 0xad18373a748ee2bc
        .quad   0x19c3519ff3a8d1b6, 0xc0bbac9e0ead9773
        .quad   0xda068178c9a2cbdb, 0xda621899715b823e
        .quad   0x243369bf80618258, 0xc9050bb020e68bb3
        .quad   0x75a9c2f9b952e53a, 0xbff801ea6f4054ef
        .quad   0xd64e87f9fef72eae, 0x024ef65c355a6e04
        .quad   0x05979d0bb911cb3d, 0x17fb4b2cc4c17e0f
        .quad   0xa1847b0e65b18e15, 0x58c77c1226a44110
        .quad   0xab102fbb06581d9c, 0x2983c62b2008834f
        .quad   0x2d6f3e2f44480cd5, 0x6062f792db725bdd
        .quad   0x5dbfc32885f05bae, 0x121fbe91e9fac793
        .quad   0x4a7a0ba505e9f0e2, 0x69669e3dcad28172
        .quad   0x74958270acd2b04b, 0xffd4aa255fc21db7
        .quad   0xaaafec24d1fb056c, 0xbee6b73bf756fdf5
        .quad   0x035f23b169bc46ef, 0x9572a94b64f3f45e
        .quad   0x5e69326bdc22ced4, 0xbd26858319c8bf59
        .quad   0x87b43f53a8bc3d12, 0xa3a47c03120126f0
        .quad   0x5da216c35cb8d3ab, 0xd3d43f2504b00027
        .quad   0x5a327d499bcff5fe, 0xe995b14d40ab50c0
        .quad   0xd6fbb13397c6a199, 0xbc77180478fa084b
        .quad   0x36ba41b5c51f6626, 0x6a76deb1c9146b37
        .quad   0xe05e712630cd34cd, 0x7a8dea6b3e32752c
        .quad   0x0112b605f5cc6e24, 0x7ef10da6e91cc12d
        .quad   0xcafd8f82c6dd5006, 0x1307a6ef3f878b7e
        .quad   0x619a4ff920249d83, 0x8a00db148fd385c2
        .quad   0x8be210379cec4edd, 0x693be87833903e46
        .quad   0x8359064884115c99, 0xdb7ef82f2cd42ed7
        .quad   0x880a349e8f42ae0f, 0x220f786f724d8690
        .quad   0x0d51b434529b73ba, 0x7dfb0dfb56d78f7f
        .quad   0x639d4aa81a02cff4, 0xa093311eeb5c837b
        .quad   0xc800a5bfc80e41f1, 0x41040cf106668369
        .quad   0xa49f682d573a3b8b, 0x4893d4cf8b90e67c
        .quad   0x1fad17ff523e270c, 0x1e6babc6a33b40e9
        .quad   0x917803f4cb1f9e6c, 0x6d29a2d75933f7dc
        .quad   0xd5997ac5110d1d87, 0x8c807268ddb91499
        .quad   0x909996c41fe85c6d, 0xd5cd7ff8f45cd8eb
        .quad   0x42440fa53ccb3b48, 0x56654bb75aeac10b
        .quad   0x14317a494d15a10e, 0x8d44b7c602fe7be6
        .quad   0x1fc753a4d03edef1, 0xc8afe8a38342d7eb
        .quad   0xebcffda30918b7fc, 0xd854c832618d3234
        .quad   0x46471419b1d99f9e, 0x40e8d0a05ccc23a8
        .quad   0xb2066189aeaf81ac, 0xe9c6231e5799cfbc
        .quad   0x8734b1e1297405c6, 0x9dc34778eb3f337b
        .quad   0x02a67eac49cba4d6, 0xc61053c3a11eecc8
        .quad   0x97f992cca183d35f, 0x249d53436b2e1757
        .quad   0x7d0c8053855ee57a, 0x77bf35343f1b7b68
        .quad   0xf27c022abd04b0d4, 0xff5cdac59e8f676c
        .quad   0x46c9e9ae875dc46d, 0xccb7ba0edbf9135b
        .quad   0x325a9275c58f3d48, 0x6d8257285686550e
        .quad   0x4c69e3918950f3d0, 0xd96052cad42d3c8a
        .quad   0x65578e41fa064e20, 0x552e9f85ccb8952b
        .quad   0x04e4a810eb8a4bb4, 0x1ca65535d0303e1f
        .quad   0xdde7c6f037bf778a, 0xdb977b77b0d4d91c
        .quad   0x584b54c07cd5d466, 0x8f30544bd833ea13
        .quad   0x531dc16ea382b7f9, 0xf1dfbf973d524ccf
        .quad   0xfd1a0a9c3921f92b, 0x77cd6246d844c960
        .quad   0xb2f75131966872e0, 0x19c8e388065fdd00
        .quad   0x5b9ee05c083b0b06, 0x7cdbe9da4987e62d
        .quad   0xf766cdb5183a6865, 0x4bfd8531d9794b36
        .quad   0x0d8246e892e66fd1, 0xab6fa4802990aaeb
        .quad   0xbfd2da4d2146e521, 0x422bff668a857b73
        .quad   0x06c9ce6f8515b838, 0x8b01f104892adb9d
        .quad   0xc7728b33a4c7b5b7, 0xa6c1f472e66631e3
        .quad   0x8b4110d8985eb61f, 0x77aeb4d3e8b9001f
        .quad   0xfebde15069675e34, 0x289ee1ad851ba509
        .quad   0x3215eed2faba2a95, 0xd37fb069fd75f89f
        .quad   0xf2e2a4958b5e7cab, 0x7936db047e95aab2
        .quad   0xb7314aa11167494b, 0xb1d9449081f2e476
        .quad   0x49af58c4fce36060, 0xc4626377b14128cb
        .quad   0x643341453fbf5990, 0xc8e4895f3c5051bb
        .quad   0x7464b22be28d21cc, 0x2823627790e2cb18
        .quad   0x25fe92ee5e912697, 0xb6372994782913e2
        .quad   0x3d9194c9cd0819d5, 0x16ebfdc0ecdbbcd5
        .quad   0x8f5b000869551bef, 0xcb550bf7837e2ed6
        .quad   0x24a4c7c2825719a8, 0xcbc8c74d42dc3e4e
        .quad   0xee6acbddf2da032a, 0x8c96f0a6d6b6637f
        .quad   0x141db93cfd0a979f, 0xb4da2fac66e0e38e
        .quad   0x7cf2c17d39ba82fc, 0xb2d38bdf9e10ea08
        .quad   0xa8fef73136499355, 0xdee7cb8b2c943d35
        .quad   0x05d291bedd6fb56f, 0x3bb300b24ad30286
        .quad   0x6ebe2753f40b1f05, 0x3670332ea50c6753
        .quad   0xd7a6a9fceeea1c71, 0x51ff167896c34255
        .quad   0x0a3e0f34aca6a0a9, 0x8e0e68c8de85e7f1
        .quad   0xa436037e7965894e, 0xfa58ded9480061d9
        .quad   0x823f5bbf8973bb6d, 0x85ec28b1629f57db
        .quad   0x8fa46e71fe671e03, 0x2fb069ca669b2c07
        .quad   0xa2e7fc74ce5ebc53, 0xd500cba40137fc5e
        .quad   0x4361509c74908c20, 0x92c7f7938b6e85ff
        .quad   0x5ad3dda8ab91c12b, 0x94822224b402a1a1
        .quad   0x549e94a18f8eda69, 0xb1ad51440bce5cc5
        .quad   0x9b25753365c9495b, 0x174e9603984122cf
        .quad   0x348984be04cd825e, 0x8cfc5765855b5085
        .quad   0xd9189bca8833724d, 0x9713daa8cc0c91d9
        .quad   0x593df4e889c9fd40, 0xcf9b2a1e62960329
        .quad   0x3995b833275fb6b0, 0x7035395876d74839
        .quad   0x435d0c32fd4cfcc7, 0xc2912ce3b201e3ea
        .quad   0x81adc0a1f2741e27, 0xb0d740fa399b9609
        .quad   0x0fbf884c203dd420, 0xe95875498c84f15e
        .quad   0x31fd791ad52b33e6, 0x43f8e6884d1fb75b
        .quad   0xb83938c2230fc169, 0xf1a5e844ce50e4b7
        .quad   0xd1b0f92714294131, 0x335334c29d5816dd
        .quad   0x689fe1ca60b24206, 0x13763d26e6986f2b
        .quad   0x9087a8024ea20ceb, 0xd227d2e6f04e1603
        .quad   0x43378a8656da3e98, 0xb422d64f8983474c
        .quad   0xdba30924f94063fb, 0xc85522492de9d61d
        .quad   0xcb1c486e133b7335, 0xac4ab6ab40194700
        .quad   0x08029d11d99d2d57, 0xb364a2ba6fb3a2a9
        .quad   0x7399e13e7d478357, 0xaf7974c3b9e5858f
        .quad   0xb00ce6858bbcf019, 0x594f30fb9f11e650
        .quad   0x26409ce5fdcfbdb7, 0xa7e892a4a3b04a6b
        .quad   0xba7e4cde99563d5b, 0x524e2760896dfbe0
        .quad   0xacdf97bf514dc54e, 0x9fb249ec7f12262f
        .quad   0xc4097caf6b328daf, 0xb437a54aa99f4e0a
        .quad   0x4fe20c40050011e4, 0xa1cc1926ad9f8519
        .quad   0x9906fbb632a7bd3f, 0xc2a7dde8b679aaef
        .quad   0xab01fd85b1112179, 0x800feee134d1ead6
        .quad   0x264ebe85929ed876, 0x50bfa343afc0043e
        .quad   0x40b26d9c209e49f0, 0x07566ec61d45eede
        .quad   0xdbca585130244482, 0x68197310a4568910
        .quad   0xa31f5f3570de604c, 0x44acfe5f179e92ab
        .quad   0x03f3fe8bb63ed9e7, 0x7f20903fb9a61b93
        .quad   0x904f80dd4b8e2e0e, 0x3e4e9deead26f947
        .quad   0xdc1653345091158e, 0x9ffc48dba54c881f
        .quad   0xe95afa4d2c8f91bd, 0xdbeb7d606269ec38
        .quad   0xb9f291e46c681642, 0x52b06f670f82df4d
        .quad   0x78011b216f1501d4, 0xa4e2cb35df147da1
        .quad   0x6e790054eec4779b, 0x1a955caa55e2a939
        .quad   0xc5bd27c9887a5221, 0x28fa34e42a12e5fe
        .quad   0xab7c38db94f93ef8, 0xa71ebfc217cd048a
        .quad   0x928aff92424204f1, 0x138e47ba5d5976c1
        .quad   0x0581f8bcef98a9da, 0x03b6362c25fc6334
        .quad   0x83941716b767dd1b, 0xf95790ddabf67e6c
        .quad   0x591ed6c8662e4274, 0x1d1bb680e9dc10f3
        .quad   0xd388b449950fda4e, 0x9744df2006944036
        .quad   0x20203ec89071a9c3, 0xf8a5661cd6bcb147
        .quad   0xe7a0bbdf0dd5e68a, 0xe42fda6612639625
        .quad   0xa387241c22e0cc41, 0x3c1aa5d54310c33a
        .quad   0x9a0cc36e00693861, 0x0a069b3deebf6064
        .quad   0x726d9e73f1a7bf66, 0x0c1489d6ddd6f90a
        .quad   0x486268c77676b1f5, 0x2b14bb1cb0f49d70
        .quad   0x0f40f53dd35ddc87, 0xf7a331aa96e5a6df
        .quad   0xf4bd529e733d40a7, 0x6c2e8888be5c9c0c
        .quad   0x86c9b5a7eea154ad, 0xa315e44a92f85ec4
        .quad   0x15bb2664ba794cbc, 0x5ad28d8e5312f00e
        .quad   0x16b9a2f7d7eda6e6, 0xe5d3f7ad50248cd0
        .quad   0xad35c96d6d1ae8de, 0xeefd580f6892a60f
        .quad   0x2b75dc8ccce97d0d, 0x60070acb9e7ff158
        .quad   0xd63f18b4d3d13cd2, 0x6cd729ff262262dd
        .quad   0xd8315bcd8981cd46, 0x6206b3ccb0d91060
        .quad   0x2d6c193a84986950, 0xc883b60f91385956
        .quad   0xa740aca399957496, 0x75ee9f45f7e27e1f
        .quad   0x603a1502169b2a0d, 0xe337e3ca6e9c2a23
        .quad   0xa74808e44200dd2a, 0xe20dcffb39dc4b13
        .quad   0x4672f93379349f8f, 0x72caa9b3af53641f
        .quad   0x13e16eb133a549bf, 0xc61fbeab13b19c72
        .quad   0xb83851cbe019f1e8, 0x386a6debf8bd683e
        .quad   0xefe6477e1f2e0736, 0x39fc23c4832027b7
        .quad   0x52431a8b6cdad049, 0x035d11488d105a78
        .quad   0x4fd8ccf2312a4d9e, 0x2f133f0e7f2e9999
        .quad   0x339af75c683637da, 0xb215b4d521587304
        .quad   0xec1124f492d67e4d, 0x426f3532ee943ca3
        .quad   0xfb6dc1b450657601, 0x151232391d2c79f7
        .quad   0xf427a34fada9b915, 0xfb7eb28d24d09ce5
        .quad   0x4f1b70727ad9ac53, 0x51a4b0ff568da3a7
        .quad   0x03773fad8cec1194, 0x9d7ef09b3c2cb32d
        .quad   0xaf57f08f797dfe9d, 0x3e4e86629290e28f
        .quad   0xa02de314e4ed5fb5, 0xe3da5bcb7fdf40a6
        .quad   0x73b416e99d966fc0, 0xff5e0dda250e9fa9
        .quad   0x6bcf355891eb4bee, 0xece2cc8f75652a72
        .quad   0x887af678c7319ada, 0xa90dd089fb56fc60
        .quad   0x94b50960fe7717c3, 0xdbf276821e5dccd6
        .quad   0x8861deff9606261b, 0x6aab82d18a868188
        .quad   0x6e7420effb846968, 0x889ffa6e91d517a1
        .quad   0xf63e683ef1d3a6e8, 0x7cf81c5450567abe
        .quad   0xe2c08461a0cd51c8, 0xefdb6dcff00542a2
        .quad   0xa44d6cf94d507cef, 0x313064544805c2ae
        .quad   0x2c224080e2cf232d, 0xea72287284262055
        .quad   0x6ba41a2aada89b29, 0x2c7dd47529ac8797
        .quad   0x3308fc5fb709a3fe, 0x5ef59bdd04ad78fc
        .quad   0xa068fb4e9396e58c, 0xc6f4930954f6b960
        .quad   0x7013a1144e50c5f0, 0xd9e670660d13ad5a
        .quad   0xdaf683a4d01112aa, 0x9e2db804e5564587
        .quad   0xe692668723534019, 0xfef302957c2b97ec
        .quad   0x6ab940f71d3cd537, 0xd015c294dcac4149
        .quad   0x05a1172a78433e4a, 0x8152d096b18e5620
        .quad   0x5e4a85bdfb6d8aab, 0x35be22fb321e86f3
        .quad   0x35f7129713eb5f8b, 0xd3cea2e0200be858
        .quad   0xfb65e727d40f4b8d, 0x98ea898ef39d4ba0
        .quad   0xad8f90cb0c7b1d08, 0x1ab555ab21278356
        .quad   0xfc55d47fc6aa0369, 0xcdd30d317e1307b9
        .quad   0x325b645928f95012, 0x7deee5182e6f7536
        .quad   0x4c5a7f133f39d96c, 0x5aed894c108ba0bb
        .quad   0x8303924762ec8174, 0x17f2bd3a80268934
        .quad   0x97c2601df1963dc7, 0x5cb95923e5a1889c
        .quad   0xd7ced58121f6305c, 0xd016ea39a8663c99
        .quad   0x353eb2ad3f630c1e, 0xd9d0b7455b7b1bf6
        .quad   0x03e3d028e95f72c5, 0x0c37c16a5d53887c
        .quad   0xe158b9cdbddd02b9, 0xe0c34d7507c205db
        .quad   0x76cbbcf3e769ba45, 0xd92b4700540b2b78
        .quad   0xdc90b4858974ae21, 0x4bb7676c99e112ef
        .quad   0x15d94854b7b2473f, 0xfeab0bca6e967a5e
        .quad   0xcaa974e8753aea26, 0xa5c0d13379861133
        .quad   0xa397b42abe24b6fa, 0xc2c468ffe3061975
        .quad   0x95601810d50a69ef, 0xc6f97c26ce41737d
        .quad   0xec45b3d4043e52ce, 0xbcab9db296d027d6
        .quad   0x1f73ae1add45c61f, 0x5cb37ba6beba4e97
        .quad   0x810f4cd96b1d1b5d, 0x7de51e3c04c668d8
        .quad   0x1e939973b6df5a42, 0x2288e2d59db9e860
        .quad   0xf511c19219268575, 0x8bd2aa6b763d37e3
        .quad   0x8ecbd969060a7e25, 0xadaee63ff776dd40
        .quad   0xe1af0111ffeb29ec, 0x0863f674f69ecc49
        .quad   0x7ec0653e8a1bd4ce, 0x4233544500d8d2bd
        .quad   0x669272e71086df62, 0x9b1602b1244d43c1
        .quad   0x4e9086b70a929596, 0x6bc45f646e2e17f9
        .quad   0x9df8caf0bbca2047, 0x57a9cd28d9781bff
        .quad   0x2b60b53f7b2c40f3, 0x81605f086a6ebf9e
        .quad   0x86284430519f8f95, 0xa771e20f4fd1fc34
        .quad   0x12d51ad3207027d1, 0x08d273a76f154636
        .quad   0x9a4bf95b38be0270, 0xbd8cbf98f2876297
        .quad   0xf2535bc08bf20ad4, 0xfef8d269a42fc558
        .quad   0xc6a2e515cbcd7584, 0x125a330957f773b8
        .quad   0xc08cd948d85b9eee, 0x93fdb645f96f1756
        .quad   0xe42c2fefdfc7a2bf, 0xada9b51e88538718
        .quad   0xae88a24f6710d566, 0xc0e3780b37f952c8
        .quad   0x3ef8b1044d6ad388, 0x668b1bf861e5f6aa
        .quad   0xb9c7518d757e70d2, 0x569a40ac5b5a1abd
        .quad   0xbc951d070dc5213e, 0x0dfac597aeb7f758
        .quad   0xedf98738fbb23697, 0x2302e6e2f2fc5e0f
        .quad   0x2b330def53ced351, 0x6a03896734fee422
        .quad   0x911bd2e6b03083b0, 0xd147e7bc56da9979
        .quad   0x7770fbc6e7d4687b, 0x141a69d58c46c793
        .quad   0xda1a873c746e3cbb, 0x5aa5242aa31e146d
        .quad   0x8160aade42d311a9, 0x26994bf93aa21839
        .quad   0x2049fc4b39f48e62, 0x2640a91be8c37a43
        .quad   0x1ae180a4b995d506, 0x8e34f3ac2919b680
        .quad   0xb93eca44fa88112d, 0x1447f6a58d8e7bc3
        .quad   0x2ac0065d47f44cf9, 0x3f9474fdbce6a55b
        .quad   0x2b1d30a01fbb2918, 0x6ac0760fc442dd28
        .quad   0x0e73211d30da0df1, 0x482af20ef9d2bcb1
        .quad   0x785e3d14ea308fa0, 0xdfcf6b43db68f7d5
        .quad   0x64043817150f6245, 0x42b6b76eb62dcf23
        .quad   0x9d71249caa0fc5ca, 0xf42337fd0fe7619a
        .quad   0xcf80e0b110bbcffb, 0x93321efafe4c3811
        .quad   0x025524ac10b82369, 0x480d95b654e66cd7
        .quad   0x47e7188a958f0e5f, 0xc5aaa33a4def74f1
        .quad   0xb2f9f6bcbb9ffb5a, 0xb3c0650af9ff78cf
        .quad   0x0d1ef1a41965fbba, 0x645704ce79547148
        .quad   0x242dca9f5179b6c1, 0x3f5f99f21b109fb9
        .quad   0x06c4ab448b50683a, 0xcf9f2e0c888ba39f
        .quad   0x5390e80300ac8812, 0xf2341e85fe54166b
        .quad   0xab50be6a61f9f95a, 0x0d309083048e40bb
        .quad   0x7d5e3fde9b6a8d6b, 0x07c3862124cc3cb9
        .quad   0x1f74a53256f5e69a, 0xdf8424f3c6e0ff6e
        .quad   0x4bb3eb045fc182ba, 0x48a8878e1d6af6a8
        .quad   0x03700f40037f52a8, 0xd65eaae730e54213
        .quad   0x4dc9dfa49fe31eb4, 0x478da026abe97408
        .quad   0xe6bb4b1a344d40e4, 0xb60714f3e7f77b82
        .quad   0x780f222bf517d3e1, 0xd8e9d814a006d740
        .quad   0xaee5058a9fc0e29a, 0x721624f50305e183
        .quad   0x4a1d750daae2c37d, 0xe9ab71f707bd8ca1
        .quad   0xc32f5669a682f9de, 0x1ff5b6fa308fcafb
        .quad   0x2ec18785e85b8733, 0x46c487eae285ffe0
        .quad   0x77e0e55865b507ce, 0x2b64c6da65b30322
        .quad   0xafe5cac05468b9de, 0xcd7619a7e26b775f
        .quad   0xa934d2e5457769d3, 0xaca2ab2da5463545
        .quad   0x2700bc02c61a92d4, 0x2c4bd813f7cb4328
        .quad   0x91375bb7ae9041fe, 0x4bcc8957c2d7e649
        .quad   0x3a1cf2564294b4fe, 0x5c0e8d6a51fe4e6a
        .quad   0x0d8d7bb16a5ee282, 0xeee4b137ada1519f
        .quad   0xd36559de27d5c9bc, 0x36868b7c6ab9f122
        .quad   0xb1f0e7916228b36f, 0xf55cc5db0592472b
        .quad   0x34d2dc5580961c5d, 0x91d07c0c127ab353
        .quad   0x367b4573f37b2227, 0xeb586113b5d948a1
        .quad   0x63b57d7aeb501a82, 0x6d35a89d77cc6551
        .quad   0xf45b02489a32d2ab, 0xc7fff6b36bbe4444
        .quad   0x281969f4c8e1b370, 0xea7ced6d86c3e512
        .quad   0x458a367b0fd2a1e6, 0xe9da06ba66fe3cf5
        .quad   0x4d0b9c9c1ed1f005, 0x3459b11e24881034
        .quad   0xdbd9858908a94a82, 0xc94022e7cce07e4a
        .quad   0xf71992906ea5afe6, 0x21d52d47f472687c
        .quad   0xfebe6ed51b24e873, 0x357f19c5624b1df3
        .quad   0x6859c4bf15e56f7d, 0x14d5c7c38e6c0684
        .quad   0x76f835d1bb057d16, 0x0801dde7bcf6a892
        .quad   0x62e617e4dfb6d8c9, 0x236f1f89198b3475
        .quad   0x08c7825206c06678, 0x42dabc2802e485c4
        .quad   0x5ced0d4438d374ba, 0xc9345a2653d3d1e9
        .quad   0x01bc66fa4d7b49cc, 0x8df92a3005f44d6f
        .quad   0x1b685425322efa91, 0xcf99e62c2decaec7
        .quad   0x911df144b009cc35, 0x0a4eff63b1e06907
        .quad   0x2ab0e0a972cd9ff1, 0xf25f46e3f64724d2
        .quad   0x0711485af06830dd, 0x9c88ac8a01158bc2
        .quad   0xd1fe15320107e542, 0x3ba0a8e8f8acd179
        .quad   0x31e076f55ca49cef, 0xc20c9647aede706d
        .quad   0xb06ae81bd5a34e77, 0x4b3c40b341bb1ac0
        .quad   0x0e0eeaf3634adeb5, 0x972e626ecc148d4a
        .quad   0xe035f366c7917f58, 0x18248852f1ea6a6e
        .quad   0x2c1d1b69afc332ef, 0xb5d3c3f413fc1be3
        .quad   0x2fb91715268008c8, 0x9178f6bac28d5866
        .quad   0x52ce7bec7cd769a7, 0x49349b4496210e56
        .quad   0x0655bb1ee500d8a1, 0xc918bd36081734c4
        .quad   0x6bb00dbac56881fb, 0xaf8c6f019f2f73ab
        .quad   0x6b5a98f1112df570, 0x2ec68061438fc6f8
        .quad   0xc8fb2be614879fca, 0xc1dbeb70b32bba13
        .quad   0xa45c709d89fdb3de, 0x1b7a22963aa7f384
        .quad   0x27eb80fc6bd5ea54, 0x8d49ba3b7c49773f
        .quad   0x713c0517143acb84, 0xc2acc463f311010c
        .quad   0xb5741f2cbde6e8a5, 0x7fbad0133c833bbd
        .quad   0xbee70cc1ee49f1c6, 0x89bcd42367767dfb
        .quad   0xbf78cebb3ce3ed46, 0xb197a19a2421c679
        .quad   0x298b6638847fc89b, 0x30bf17199646a707
        .quad   0x1350ae30b3960598, 0x142a210b2320d408
        .quad   0xaf2586057fed4b27, 0x99dcbe4674f6babf
        .quad   0x7bb41477bc72ff1f, 0x5a34d96ba0de9fe1
        .quad   0x958d99b544fef00a, 0xf6a28edbdfe13942
        .quad   0xd40d08278940d79c, 0x461675e5ecae5982
        .quad   0x44145a306712a296, 0xa258ae4fa037ab63
        .quad   0x0db1febf6c958acb, 0xe4a225e0ddecba20
        .quad   0xb042429444b2e23d, 0x9db9b6bd57eb9ca9
        .quad   0x959006d756dee5e3, 0x588b846f3ca21c50
        .quad   0x0ccf969d3c458929, 0x248ab8e6618cf71d
        .quad   0x00101a4373aa43b3, 0x7b10757567e5a0a9
        .quad   0x261b0bc1d853ed35, 0xfa1d272ce7e5e883
        .quad   0xc6ebb3d861c49aba, 0x7731d5d8290e593c
        .quad   0x7b6047769665b26a, 0x91cd529f163749a0
// y planes of table 1
        .quad   0x8d45e117062215dd, 0x0b596be37ef5f210
        .quad   0x11c0764b0801f353, 0xed3a800d38069fbd
        .quad   0x8138a574dd58818a, 0x1eba0509185ff638
        .quad   0xe90190d9ff0ef8db, 0xd565d1d9e0cfba41
        .quad   0xc2ce55536c71cbb2, 0x6c122a43cf37153d
        .quad   0xb0d2f83a51e57ecb, 0xba4e60d4d258b5a3
        .quad   0x429bd22c0617fa4e, 0x817729484eab81f5
        .quad   0xbf19d69d62a641b7, 0xd5e0b217038040be
        .quad   0xd020bb524a6f1451, 0xb1b011e8d9b60ecd
        .quad   0x45229953d1b7999c, 0x7a5fc1879901183b
        .quad   0x5a7ef20e2294e6c1, 0xae9862a7d1f2f3f3
        .quad   0x8066135227b54612, 0xec35f1ea62fc13a2
        .quad   0x170f30cc5e8b12d4, 0x8f39ba5f7f9f2028
        .quad   0x7bdc7ec4710f5ebc, 0xd8fda71ac6068eca
        .quad   0x0c827dc969ca0664, 0xdaf92cc8553068b9
        .quad   0xd5d8549460accb86, 0x9a4078c67ec28019
        .quad   0x9fc4b3a726ec79ac, 0x60f262f6ca2d573c
        .quad   0xe075a3f2dcd4166c, 0x4b98f75d20f3519e
        .quad   0xf6693c1b5b028f90, 0x6ac9510f84c8a01b
        .quad   0xe82feeea64637ecb, 0x455567009a340025
        .quad   0xe52b9be1953d10c5, 0x3c47c8a0e8da0c6b
        .quad   0x1fbaeda1d83db0db, 0xd5959c6138e1f606
        .quad   0x76a17c3e9a9dd8b3, 0x748f549c014fd5f9
        .quad   0x5e622919a48b7635, 0xf59b7b5ce29d805a
        .quad   0xb636437482ed093c, 0x0d4bed72395710ca
        .quad   0x801175332c88f633, 0x3d3b46d8fdb28152
        .quad   0x8a44961ceff06735, 0x651aa8ee302e1009
        .quad   0xedd8f89a86c9ed82, 0x6d21b8afbcef56de
        .quad   0x3ae99109cf9ef6c2, 0x7eec5610f21476be
        .quad   0x0729748b9778d663, 0x1da04f7bd26875fa
        .quad   0xd9fd8474d98bec38, 0x73d9a8235ed91a63
        .quad   0x3535ae74580ff9be, 0xe9ca5cd28e21123c
        .quad   0x5c23fb32db032722, 0xda8128b6509eabc3
        .quad   0x0c5fffc573d2e05f, 0x6ad68fb88d3a63e2
        .quad   0x98a650746683dac4, 0xf28c9d049364cf77
        .quad   0x85b94fb963cf1d77, 0x5417611f70fa8a03
        .quad   0xb83f569f96e59d4c, 0x4e81883b511f01b9
        .quad   0xf9e4e42261859fc4, 0xd822d00243c343f8
        .quad   0x923dcc466a9b32ef, 0x19b3456642a1b17d
        .quad   0x6dcd844a71213e4c, 0xdee4b02c1029d870
        .quad   0xb4e6d07fa074f6b1, 0xe7931694cf9e1737
        .quad   0xea449e5e4fea2b43, 0xe79e5308a7839fe5
        .quad   0x0fa5221b6bacacd1, 0xf855a98591f66fc8
        .quad   0x013832f3d8d76ce0, 0xa5617e2f84d74d0c
        .quad   0x8068790c0f61eb30, 0x5a438bb23055302e
        .quad   0x7aafebee00654efd, 0x8e9488638e1c5704
        .quad   0x4cfc676be69bc4e8, 0x9b53025e596e2e38
        .quad   0x8e6d02b4ea279080, 0x8535f39aec7ead34
        .quad   0x651b105f70e91a3d, 0x9d7d2128aa7067ec
        .quad   0x4b8b050183ec02b0, 0xf4cac61cfa0ba77b
        .quad   0xeafeb440a21477ac, 0x517dc000b30274b9
        .quad   0xd68864853087dd46, 0xd48bc16151ed467e
        .quad   0xfbc41e83b19ef6f2, 0xc56442a179fcfe25
        .quad   0x3d51765a4ae42b22, 0xdcc788ea0fe48dbc
        .quad   0x0b6e10010917b077, 0xd8b4192dd96285c3
        .quad   0x463468e95a6dc340, 0x39ac651ed403040d
        .quad   0x86c7a06ced8c1edb, 0x76e2ff48f6109bdf
        .quad   0x34ee2dd577256d81, 0xea23ab49af1c0518
        .quad   0x783de9500234911a, 0xd7e561f225bd70e2
        .quad   0xb43cbed4af757406, 0xca0bf91343f52697
        .quad   0x620a2b7a1527128f, 0x3dc7aead3a86a7a1
        .quad   0xc1098785d65abbe4, 0x2f74d8b93a542848
        .quad   0x25e5561d7015b523, 0x87cda9be3fb2159d
        .quad   0xdd3123036c7316c2, 0x2f34dde4cd513a1f
        .quad   0xc63836d0baf013dd, 0xf302c20dd73c20b2
        .quad   0xbbb708d8ebcdd348, 0xbb1e9dc40fa20392
        .quad   0xf33bc481ff13b17f, 0x94f6c7075075beea
        .quad   0xf75910167c073aba, 0xd71f7bad2a6b729c
        .quad   0x3d6f61bf33a89d8c, 0xaf3f6f43732f6b70
        .quad   0x9497ae4e6c0f32ff, 0x6f76ae1c00306c26
        .quad   0xe67aa8ea164f63cf, 0x74f7a4be08c01769
        .quad   0x65e5c887775d09f8, 0xcd3b89ea2657446e
        .quad   0xc3b4d9b2b3b83d5b, 0x4fe42c61e21b7c6f
        .quad   0xc7b5b4a40b1bc229, 0x98c6380c2d969463
        .quad   0xdfdd7d1881a27085, 0x977289a26c7ac4fd
        .quad   0x862db84e2206a1f1, 0x44f5f31960722248
        .quad   0x0aea41665814d063, 0xbcd2b7aed5be5321
        .quad   0x374219a16a1feed0, 0x37182608d391cece
        .quad   0x040fe0ceecefa3e5, 0x9ddc32ad4b3beb9d
        .quad   0xdf796d38466b45ec, 0xccb8d1a2462a5216
        .quad   0xd2d418f887f12f61, 0x8f86d132fbf8e06c
        .quad   0x91787e2c84396fc8, 0xbf80ad12e5dbfa67
        .quad   0x298cb443de2910ef, 0x00a1805f2fabf007
        .quad   0xb939dd9f2efaa1c1, 0xeea85f4a6cd69e98
        .quad   0xa5229f4ccabf1544, 0x41ea1453fe9fe4fd
        .quad   0x9889cb07fc98a095, 0x4e38c0160b911a34
        .quad   0x8026a6e9fa94a639, 0x37127d31951b4c06
        .quad   0x4f0fe30eb74d906f, 0x0523ba6387bb6060
        .quad   0x0b5e2a0427fbbc6e, 0xb64634d7de8f2cef
        .quad   0x8146674d419f3018, 0xad28975b5ad45c26
        .quad   0xe549fc28dde4ad6a, 0xd623c736a1c5b86c
        .quad   0x729afa93d3ff4f14, 0x20967e0288cd3c4a
        .quad   0xbf765f33601876af, 0x44f0d4d7a3dd62e7
        .quad   0xfde692a112a1f3c1, 0x276ddbd6c17bcc6f
        .quad   0x9a7dd38bc17deb0c, 0xf2adf0593e1a8df5
        .quad   0x3642a0bf41e92e5c, 0x196835c7cec6bd1d
        .quad   0xe56973870ad69c3f, 0x6aa5db5c5d8b0020
        .quad   0xfbfa13fd75c41bbc, 0xc5bd55de2f40247f
        .quad   0xb5fc8962086f4f10, 0x667b8d3c05bdd69d
        .quad   0xc2dcdfe1b3258dea, 0x556b6afdec380ae0
        .quad   0x1b04459041555bb7, 0x90e3b9a131406c65
        .quad   0x5390780d2ed0896a, 0x71f204c7a9b5246a
        .quad   0x89b05a7f5c524c9c, 0x7aca3520be07365a
        .quad   0xb840528d282228ee, 0x18e762639331dd0a
        .quad   0xd812cb06864d37a0, 0x7df82bf529790691
        .quad   0x5ef79d03596fbb44, 0x979ad8725643fc66
        .quad   0xfc430961d7877858, 0x456f702afa002f7d
        .quad   0x5d7801e76bea5dfc, 0xad95f351ccb3b295
        .quad   0xa3023955182c726f, 0x232e7e59f2aaef2c
        .quad   0xf364835b6f046456, 0x9832756b12bd57a3
        .quad   0x30634319bfbc2f2f, 0xa49336ceeefed89c
        .quad   0x599c62b257a73604, 0xf91adf4e824126b4
        .quad   0x56694a3a97d50355, 0x65f16f3e455a2a03
        .quad   0x40ea8ef6da156f91, 0xd1291269dac9ef5f
        .quad   0xf4d47119b1cb150f, 0x9e11508fbf1ac24a
        .quad   0x755621a363000a4f, 0x1b9a542cd6f72ec6
        .quad   0xc76bbde5dd626f82, 0x2e7dc39cf1dc4f00
        .quad   0x7d690dce98230533, 0xe6fc8db204ca2f4a
        .quad   0xf67ef88e725bf43e, 0x39daeb40b26d4236
        .quad   0x3ddf73941d6cf80e, 0xff84bf4fd315e8de
        .quad   0x2be3c70c94d2e10d, 0x4e362b13ceae88ab
        .quad   0x360476dc11abac77, 0x12bc48a60987a89b
        .quad   0xef7b73de721a348a, 0xf95b83cf546fb637
        .quad   0xd93b06c7233dc894, 0x1a7a2f6ab2602a5b
        .quad   0x6726cd005bbddb13, 0xa28cde840b378a33
        .quad   0xdb90c04d7b273659, 0x339d4e53da1b9c02
        .quad   0x88bd3d1ffefe3236, 0xfd8718eb7f938c7c
        .quad   0x1a8363dc6a9575e9, 0x8eecf6b60266086c
        .quad   0xfd82288138ab04ae, 0x494ca85f12c3f501
        .quad   0xbb2ecc4508c2e6a0, 0x15aae2045d1d9b3e
        .quad   0xcc28b7bf9ba1c90a, 0xe026e1547d644089
        .quad   0x334b3aa9c9077c86, 0xb06536f6e50ba7df
        .quad   0x699da714bde3d79b, 0x7add56f6c8141770
        .quad   0x7a27f29185269ff5, 0x5b1ea249c5530d10
        .quad   0x72bf9e69330ff070, 0x9b692801a9a85a78
        .quad   0xb722db6540111b49, 0xa0a06fbb8009ae9d
        .quad   0x0787fc88529adcb9, 0x5bc2cb86733cfd69
        .quad   0xd33395cc350985dc, 0x63a56487725b974a
        .quad   0xe82882ef13489d93, 0x1eab7837d634a6a1
        .quad   0xd7125c93ff510857, 0x4c1acee2ed687203
        .quad   0x0be1ed175d184633, 0x8c3191b73a4766b7
        .quad   0x9c87c0aaa4fa0ab0, 0x983c1a702623da6b
        .quad   0x0b7f56107a6f0c19, 0x91056c9fd1c0c515
        .quad   0xed744b32d9ba9ba1, 0x2a34b87317a918ff
        .quad   0x99289f1bf8ec8eac, 0xa9a2c4631227bae5
        .quad   0x77f5d7b25223df77, 0xe6faa3ee93fe4cc7
        .quad   0x6ffa70c71bfea93a, 0xe4a26e6dac55ff14
        .quad   0x95dcbdcd18c6070d, 0xdebe09a6092291bd
        .quad   0x6477b5e045f26ce3, 0x0a0d3eb0e08f39a4
        .quad   0x028ee6f14e32e9c8, 0x14b6a5028a6dca2e
        .quad   0x671835164aeed9ab, 0xf73532441b10a8d7
        .quad   0xeed42608fb69727d, 0xddf21d797f7ab749
        .quad   0x3de95a2fe44b4a08, 0x7d87f990b7fbf142
        .quad   0x827544252605c85e, 0xebbb429e52325c85
        .quad   0x8e8ab6f9b26de3c1, 0x084ecc200af726ea
        .quad   0x63d1e44618d55e90, 0x73b6c75f0cb6d6cc
        .quad   0xa51cc3a49f1d0008, 0x210a753beed30b4e
        .quad   0x4a6290cf3556d86d, 0x8792dac66facb072
        .quad   0xa2b013f85bf44d7f, 0x5cdd3ea1bb1afaeb
        .quad   0x028543288672f13a, 0x434391b85376c5fc
        .quad   0x92819fafafe1eb9a, 0x767bd786a0e2a471
        .quad   0xcf0dae01361a5d7e, 0xc8eb1e51d2c22d78
        .quad   0xa5dc379015dba05a, 0x7b88836e14a8aaa2
        .quad   0x9a5abc7c0f4caf8e, 0xc0095a2fd721039b
        .quad   0x542e4e5da7b28654, 0x780daa5544035e4f
        .quad   0xe7e01ec0ab89562e, 0xc533e23f3817acba
        .quad   0x763b807f017ec1fe, 0x88d10df270218cde
        .quad   0x168689a838602669, 0x23b2df89fbe20ef6
        .quad   0x02c3e30b5fc15553, 0x2b7f962dbe3b6477
        .quad   0x9d7203b94715af33, 0x7dfe52ff1a4f0904
        .quad   0x715a9ca100158011, 0x1d720d47a62e04c0
        .quad   0x8686e7da2615c7f2, 0xaba072cf19b239b0
        .quad   0x2b12067793e62f22, 0xf79ebbca3278ee5a
        .quad   0x318c01125cb4db99, 0xbf23347e72355c1b
        .quad   0x48da6b7999f7bcb1, 0xb786ae89f43f41e1
        .quad   0xcdbb89053129ef89, 0x9c4114777ad1f89d
        .quad   0x98eba59c0ee98460, 0xc787c84327711add
        .quad   0x88709ddc5a9f9975, 0x6629df460372b675
        .quad   0xe6a3efbce2fedc43, 0x334cd73bc972887a
        .quad   0x7c67a474c84fc14a, 0x8501d5c7456a17c7
        .quad   0x89b07f61c130bdab, 0x1561fda72eef61f7
        .quad   0x0d5c1a9aafb9b1c4, 0xa989f69120ed1dd6
        .quad   0xd1bfc71013a3fba5, 0x510927b3f2d57821
        .quad   0x5cf909b5942680a4, 0xf0ae87bf3fae61f7
        .quad   0x7187f8b44d7e50c0, 0x192cfd6df65ae9b4
        .quad   0x21638f0df8086581, 0x7d2942237883df82
        .quad   0x1af5bcfed6c03cbf, 0x613ec3c68e9b046c
        .quad   0xf633a2cb749a20d1, 0x3c739ffabff54e97
        .quad   0x9c01fb185f9c473d, 0x8d25d63cc8440b8a
        .quad   0xd8ff816998538f46, 0x53760b1603dbe775
        .quad   0x196d3f58bce4af5e, 0x5c988e4c114eb8ee
        .quad   0x011fb1e94b0b877d, 0x1d681e235bf93f93
        .quad   0x4496993282fb993a, 0x38609afeaa477475
        .quad   0xd9bfd9cbc9de0a98, 0x67aae233cf60f73b
        .quad   0xc92c06b69d87605d, 0x8731edfbbbafa695
        .quad   0x9a009753fe8ed133, 0x0720aca43f99944c
        .quad   0x9bb9a38011aad609, 0x3a010c4f5c698d81
        .quad   0x4a6df454e7313600, 0xdf297680673b723c
        .quad   0xdcd683d2ba23be2e, 0x722647219ac6d365
        .quad   0x500624f95005001e, 0xc237233f6128c351
        .quad   0xdef5bf58d35e9c63, 0x946a079259466c8b
        .quad   0xeab1fe945c15b31e, 0xcb42043814222a94
        .quad   0x8f04a681789bd3b7, 0x894dd894497a6859
        .quad   0x662f88aa3190cfee, 0xf3443625a56a073b
        .quad   0x23eec0d4aa20259f, 0xc7e63770b02d399e
        .quad   0x42763514c6d72006, 0x59d696617b5915a8
        .quad   0xda7fd75c897d452e, 0x21c75f59485c0e1e
        .quad   0x0dde5040e6c14793, 0x58b2fcde43a65456
        .quad   0x2c57b8f608943486, 0xdf6cc867c0fb0d27
        .quad   0x7296ec90932bc2ab, 0x9b11f283eba4ce9b
        .quad   0x647532109f3c1912, 0xbd05af9379602fe1
        .quad   0xf11a644666b442c3, 0xb250f4803db4438b
        .quad   0x4d9d1fc8db35592b, 0x46e6618ca0d13408
        .quad   0xe80565ffc27bf48d, 0x7c60f269dee409d7
        .quad   0x605737391d84df7d, 0xce1f9fbec8f1153a
        .quad   0xf6957298b61390f8, 0xe2aa8d34df1c9891
        .quad   0xb1508485220c047d, 0x09abca8721a78758
        .quad   0xc9d065a73e4cd510, 0x1e9252651431124d
        .quad   0xb64a2874ea667f1f, 0x944401577269cb2c
        .quad   0x1a379f1a46b43ecb, 0x6a58ee5e92181897
        .quad   0x99cd7eb6c8d244aa, 0xca96782e97cfa3c3
        .quad   0xade4f94742c63b01, 0xa257479ccbf7d021
        .quad   0x043f8299d26895a9, 0x87cc1e91dfd1a34a
        .quad   0x401b9e4a914e7799, 0xad9ffc67108d5d99
        .quad   0xc27ba487bafb13e5, 0x85a60dc38c4461f8
        .quad   0xe8c67ecec91caa2a, 0x86a097cc88614490
        .quad   0x1bc71917cd8746b7, 0xaf23a80c0fd6aa32
        .quad   0xccf6793cc6b97b04, 0x757a1a165d1b0f95
        .quad   0x3ddff4b4a10c7ecb, 0x5887ad98425890f4
        .quad   0x21645b89845197df, 0xd3734e9ced9f8f1b
        .quad   0xe918fdbde358e22b, 0x3983e590e3444db8
        .quad   0x45befb6e20f2cf6a, 0xc1fe5f8080fe3a14
        .quad   0x990bb31ec99ac9a4, 0x288cce4bf79e13ba
        .quad   0x3a192c270ac095b8, 0xfa963b4c183b4412
        .quad   0x1d09fd4ba5a030c9, 0xb8cfc8d1aad2af65
        .quad   0x56c75341ed209873, 0x461c86854f912519
        .quad   0x3fc0d3b9f5013d06, 0x1ccdf6c9fcafc898
        .quad   0x1c59e3ebbd708c80, 0xc39d4094ef3152c3
        .quad   0xbfd90ab71f6b405b, 0x1e2c7bfc4c782fad
        .quad   0xf387021efcc34005, 0x6261baecaf2f49d5
        .quad   0x1e7bb03959413430, 0x4d3d4fb274bc6cb6
        .quad   0x413785492dc58646, 0xd759223ea4d51014
        .quad   0x8241ef02843b86a4, 0x81d062ca6c38a941
        .quad   0x14262e6325595a3e, 0x42bae99c6e033812
        .quad   0xf84e209370f95f40, 0xfb78e04177aa3c76
        .quad   0x1ef5fd4d2a9c468b, 0xa16d80ca2a7aabbd
        .quad   0x23b477593dba836e, 0xdc1eac4603ccef42
        .quad   0x041a3c4408e621ab, 0x318015e7c5e91759
        .quad   0xf31d8b4c19eb4222, 0x61aa3154e46e3e17
        .quad   0x08675dadf677a86b, 0x2e02b2048fd103e0
        .quad   0x2335b9db669f1cfc, 0x45882dbd8c1eedf6
        .quad   0x0c62f4b4a9797b4b, 0x47771df2562e44ec
        .quad   0x084aa42c99b322e0, 0xb1dd5b990bb7215e
        .quad   0x9b8cb8d360b82467, 0xa98c62ff8753860b
        .quad   0x44b3628d36fdea12, 0x777a1c86db43cb1e
        .quad   0x702134122456ad36, 0xc8e1a315b1010001
        .quad   0x86890c0c23688f82, 0x6843da5790d7aee4
        .quad   0x0e89a6572aafc98b, 0xeed8e00e7bae2d0a
        .quad   0x8fe34e6545f20a1c, 0xd01e33c6e59b072d
        .quad   0x05938f740364ba1a, 0x3dc4a0ad974740a2
        .quad   0xcaf1ba1b1b9a6b05, 0x5be1f145409bb0c2
        .quad   0xa3a7d5bdb7d66760, 0x589ddf21ee74bfdb
        .quad   0x6274fe7298443c9d, 0xce283263d2d45e3c
        .quad   0x8090ce8f338d4158, 0x36541d4d5d96030c
        .quad   0xb33953817a7db908, 0x4deb1f8711703cf9
        .quad   0x5ceb071e63676898, 0x6a4ad26b571b1ff8
        .quad   0x01df516c7e5e4a85, 0xb045d3bee29b4189
        .quad   0x0bffe7cd2226d03d, 0x5be8ec5e49636ea0
        .quad   0x110e2d58dd958bb9, 0xc5eea5d0bcbd43e2
        .quad   0x72407eed837b799d, 0x88f5fc6b4e4e1a2f
        .quad   0x6857b30f4507de7a, 0x454ac885a712fcaa
        .quad   0xe14e9c4d25de20b2, 0xd4f27f7855393a9c
        .quad   0x251cc0089b5f95e1, 0x7e11332096ead321
        .quad   0x3afd6130f07dceed, 0xc810fccd05cc8cdb
        .quad   0x67e0d75b50f42785, 0x75c6a82ce82206e2
        .quad   0x316bf81d7385e9c8, 0xb6d5665d0da8d69a
        .quad   0xfb39e478c4764e56, 0x1e3156dc83a6f78f
        .quad   0x383a6cd7ecc84033, 0x36c48cc0b38ab2da
        .quad   0x14906b9d02925bc0, 0xe4744705e7a77ddf
        .quad   0x39296946b2017248, 0x96614ad3c428f5e8
        .quad   0x76f05c09f9aac917, 0x0e04adad9ae8c5da
        .quad   0x4e4135343d79c83d, 0x444a48e33ad1033d
        .quad   0x1733bccd5eedf119, 0x617810fe0a7ba7b6
        .quad   0x755e887f7a688278, 0x91f439ddcce71eb6
        .quad   0xa2a6353d43f269bc, 0x33b17a1ff86f2ed2
        .quad   0x2a498e3205b8179a, 0x3afc21f7627417fe
        .quad   0xc010003db19b3382, 0xc7c96b39c34fba72
        .quad   0x33a43aa5098860c8, 0xe2e4dd40a82d1a48
        .quad   0xf34d8f1742bc0871, 0x288dc163eeaf6bf7
        .quad   0x82e582ab7b95f30c, 0xfba96497af75409e
        .quad   0x4961f5777d595487, 0x379bf21d26afbe31
        .quad   0x2c9404bcbcffa527, 0x03e11f3dc057dbd7
        .quad   0xcf27bf06f6d1be1f, 0x5d41cbc3c06eff51
        .quad   0x136a30a5425b87cc, 0xb7b58b96e99f7648
        .quad   0x52b7c783b077b2c3, 0x30dbadb56c8d93e2
        .quad   0xbfc81e3eeb6443fe, 0xf78a73855913bf94
        .quad   0x683732a9c621d079, 0xf3ab3783203e7e4d
        .quad   0xffed8e3050ff3dff, 0x95ae81ad9a0ae725
        .quad   0x3e52dc4309929ec9, 0xa3da8d2c6d0579ab
        .quad   0xfff74832ff15ddb9, 0x44cf55296f6f384d
        .quad   0x20710af8d48ffc88, 0x516f095b8e7f52e0
        .quad   0x0fba16b94037880c, 0xba6e28d246410411
        .quad   0x096b65f6ff257360, 0x02cb36bead637f34
        .quad   0xf4f739dc789cbb30, 0x670e01741acb051a
        .quad   0x94adb52d16d71b2a, 0xb3e8e7abeea5b763
        .quad   0xac7f273b48909f3c, 0xb5271916b925ef62
        .quad   0x69d580c4226eb783, 0xf8d945aa9a4e6289
        .quad   0xefad2600eed0c912, 0x837e2d87ad0977b7
        .quad   0xb998284147048809, 0x1633ed2b9175ea88
        .quad   0x02957a70643f2271, 0x12ab275972c28b83
        .quad   0xc151f7992557e470, 0x861e2b7c663b2d3f
        .quad   0x5c324424526a8429, 0xc8d9d072957191fe
        .quad   0x0872549e1b013b2d, 0x04c6c08f922df0b9
        .quad   0xbce4720f2ad57df6, 0xb462e3dd749ab24b
        .quad   0xd2171599d509c7db, 0x304e302f41b6ba41
        .quad   0xc40adda12303bdab, 0x622a6337b60a4734
        .quad   0x61dde995d0d4186e, 0x000d065714341fd4
        .quad   0xf1a926154945acb8, 0x6da7f34bb215d385
        .quad   0x899142a4326783e0, 0x9a7f9e6189adec5b
        .quad   0xd1ea778cdc3570d2, 0xcd817105ca22013f
        .quad   0x02f5b49cc6dec295, 0x3594384fc3e67255
        .quad   0x9dc4e330991b0fa8, 0x22c7d0784cceabbd
        .quad   0x4a1cedcd1aeb5afc, 0xad146378f98974f2
        .quad   0xf6cb092f09f0233f, 0x3f9c0d953cbe1909
        .quad   0xc50952d2b370a6d8, 0xc8dd65f6b6a179b3
        .quad   0x8c9d3f4caf5b6012, 0xf864299157856ae3
        .quad   0xff088373226108ed, 0x54a21fa491bb7437
        .quad   0x11e4a50238b5c330, 0x20aa4ced56da0c8e
        .quad   0xef9e299093094785, 0x35122ea876d58286
        .quad   0x6b61d4ecb30eac31, 0xe4c93a22891ec9c4
        .quad   0x87e1fd2149f412c0, 0x82e349a400cda20a
        .quad   0x30fa380a6ced7630, 0x61eddd696c53e196
        .quad   0x7ba7d8ac8203a092, 0x2f8a9cf7f8281268
        .quad   0xfbc12c60b5381e8c, 0x24cba622b1c98d06
        .quad   0x610b86303dd114da, 0x7770c1240334ba54
        .quad   0xbba4d15be4278589, 0x811e79f914ea5e65
        .quad   0x738b07180ef047c8, 0x39802ea3f4dcdf23
        .quad   0x26b11a06051b998c, 0xac5a168e973da95c
        .quad   0xf179534e2af563db, 0xbf346c932cdd2a4a
        .quad   0x6ff93abb4def76cb, 0x5ffaa2e5c12a27b2
        .quad   0x85c8c21c4b524e56, 0x8e4187f0efb7a93b
        .quad   0x605a10067c5cf052, 0xd108a74a0203d782
        .quad   0x9ff8324e7d5c65f2, 0x9016808011ce36da
        .quad   0xb0a2bc2ce62bf556, 0x60ea0989d2624f5f
        .quad   0xa1022bf2775ff52d, 0xf9b84d887aa54957
        .quad   0x965d8c153657e0e0, 0x0ab1c2fac0b1e6b5
        .quad   0x2fb10a07ec3c2b12, 0x254bd75dd50b59d0
        .quad   0x59e07ba8eb983003, 0xce39396794c00262
        .quad   0xb9b31247c000fcfe, 0x02081e1d38fb29f2
        .quad   0x46e0a82391ae1a48, 0x0ff99472e9c8f52b
        .quad   0xf50673ab49eb1fcc, 0x578da40f1e33080f
        .quad   0xb21989d8cb6f983d, 0x5055e9c93b5f543d
        .quad   0xde994f02bc3b294e, 0x3c3a5e7890943bb8
        .quad   0xdd235f8e21b08de6, 0xd59cad3dc3e3d96a
        .quad   0x59c33742c77c3087, 0xde2929a5a8a634b4
        .quad   0xd1b7b17c193205de, 0x3134444f4d064ea8
        .quad   0x5e5883b0d6bc8bf4, 0xd86e02935f55a9e7
        .quad   0x46e5938a8a2fa85d, 0xa1b946c9860f1e16
        .quad   0x42fd512153c5b77a, 0x86d778f2ffe333d7
        .quad   0x210a0c86c45345ef, 0xab08c2d08faea3de
        .quad   0x4038044be51bde75, 0xa972251cc034ebcf
        .quad   0xb8bf61bca07be8ea, 0xeba76add7b3adcaa
        .quad   0x4bce48c443a51e56, 0x04cd22d6a6f28560
        .quad   0xe64e0761cab08d3f, 0xb5afc52ccc0d73d9
        .quad   0x37907cdcfe922680, 0x267e46d2d4af2fea
        .quad   0x04173ee2a539abd6, 0xa4a59ecc2fc5e3c1
        .quad   0xb8b32210c6be0b72, 0x63741db67bb6f4a5
        .quad   0x72d18e755adfe0f4, 0x7da8acb2e4caf18e
        .quad   0xeddfd581ead416c7, 0xdb1f5336d61a11fd
        .quad   0x7605548b34143b46, 0x0c461656251d10ff
        .quad   0xc43dd1186f910e3b, 0xe0b2bf6b18fb1cd5
        .quad   0xf63f281010d77749, 0x27f932d250351651
        .quad   0x5884563d674c3cb5, 0x50bd3a46d8ec57f9
        .quad   0x39b7677422a6e642, 0xc07b20dc0c0feae3
        .quad   0x37d36133bb269f5f, 0xfd68e518b44fcc9b
        .quad   0x4e4b3923b7977730, 0x53bc65c4fd856049
        .quad   0xc5cdd6b547c77bdc, 0x64ec0eda97d814f0
        .quad   0x4885e7b44e8da432, 0x6c07272cb4bcae77
        .quad   0x35d3bda28fb51033, 0xa6041b82025b1618
        .quad   0xf079f337c0de1121, 0x96b7c89b398b019b
        .quad   0x72eed5ea26fc484d, 0x0628a4bed245c845
        .quad   0x86424029c5a3ac2f, 0x44473381c0f202e4
        .quad   0xa3d25d7d7b693413, 0xe41fcd42bf14e4d9
        .quad   0xfb77e5065081146b, 0xf4cb23f0417f9f60
// y planes of table 2
        .quad   0x56723ceb1d4cf090, 0x5d46d663533549be
        .quad   0x5f4c5a961bfd1d47, 0x43df25bae74928f4
        .quad   0xf44ee186c308a626, 0x20e1a2aa1439df69
        .quad   0x7ccb10866c33c981, 0xffc8f7c036621412
        .quad   0x1884cfae66456e87, 0xebf122d9ce1d4f78
        .quad   0x1390ee0123546376, 0x6e747e4c96670be2
        .quad   0x8e5865039adcc280, 0x0b975db3cfc5bdf0
        .quad   0x81db56e6eff3a0ee, 0xf5d9344212238314
        .quad   0x81a5905b9b5a837e, 0x746d6d0d7ef8fdbd
        .quad   0x60327cd9d7ecf765, 0x75453780ee7bcc8f
        .quad   0xdad4ed6382b23572, 0x6b62658cfef34182
        .quad   0xa5461b5418a91fd6, 0xa1a6bb81f2ef6a88
        .quad   0xe58bd6e349a15acc, 0x65676d3b7d8578da
        .quad   0xae7452f8a2c2cd33, 0xb70c919f9816075d
        .quad   0xc2cfc4424a502fa4, 0xe8ae464ab8fadb29
        .quad   0xb1d87b63f183f20d, 0x4ed53fe64f2a09f3
        .quad   0xea8b686825ed6e70, 0x90f2c8b274caa86f
        .quad   0x81b7d5c0fbef4b9c, 0x44b6abc1556e87d2
        .quad   0x2b09b35bd607c058, 0xb340a31a4797d6a1
        .quad   0xb044cca08326901c, 0x078931d20956a404
        .quad   0x29a0afbec7af5541, 0x1f2ce50d9ae052fe
        .quad   0x12a6bc762aec9608, 0xa6e049cf8de5150c
        .quad   0x2241a86f23d75a36, 0x0be7ffaacb7a7e72
        .quad   0xa2a872d74af4da32, 0xae1c7742ebcbcbcc
        .quad   0x6dff83f7677bd90e, 0x5ce12fdfe3b8606f
        .quad   0x0fd46680667d2aa7, 0xd124de471b9f7e60
        .quad   0x805c09d9dc822e95, 0xab4fd4adf6d5eee9
        .quad   0x1dc188fcd9848073, 0x8397cd79b818ecd0
        .quad   0x84c4fa206620c08e, 0x593cb987ab68ea77
        .quad   0xc06a3a2ab51a2fd3, 0x69f475deedc4511c
        .quad   0xfc87d4c8b2ee56eb, 0xbb630ce0e54f6268
        .quad   0x221d600ccc95028d, 0xc1e2fb17195501e3
        .quad   0x4a7a84e0e54b6b5e, 0x4aa8ce0df01575fc
        .quad   0xa045e78c0f1de509, 0x3be7b3d6a3dee107
        .quad   0x012ac5c4b800c39e, 0xf28042c10b9f6dfe
        .quad   0xd8835c0ea387c64e, 0xbdb055323a8b1e15
        .quad   0x4eb71fa66a0c4059, 0x46cd4118a90ba0aa
        .quad   0x612267a61676b882, 0x293845ba02c79013
        .quad   0x5188e3e845d89d95, 0xac96c5f1f971b65b
        .quad   0x1f8084d99620d4de, 0x569e0feff51aeb3c
        .quad   0x0a39c6d7eba64716, 0xe969ef70fb16b4fd
        .quad   0x7781cd974379b3ca, 0xeb132edccd0a26e0
        .quad   0x2fe84a21e1e34aeb, 0x63930e4dbff9b50f
        .quad   0xbf6c643b9cf6da7a, 0xe5da73b6ba81755e
        .quad   0xa0c66532e0a75710, 0xb728fcebbeaf3421
        .quad   0x318a3a43835d9636, 0x6a21c6683c8cdb5c
        .quad   0xf9c18bee24523633, 0x4d9a14ec5a071996
        .quad   0x7fb261d8e229c16d, 0xeecfdb5093305e6a
        .quad   0x8252e81b9ff1f7df, 0x1a4bdfebaabb4e1e
        .quad   0xb8fc84d04146adce, 0x18d18cba1ce5b0fe
        .quad   0x3d68432905e9ea6e, 0x99464ad66901b672
        .quad   0x317a30090439fe6d, 0xc9848b5bd1a9d29b
        .quad   0x211fa706bc772e7b, 0x336d1ecd7d08c507
        .quad   0xc1e9c1f7fc3d5a8d, 0x0d066ee45449e0f5
        .quad   0xdd9daa2af7e9a0dd, 0xd23c5daa972d67d8
        .quad   0x023f93440fee98bf, 0x9c148b077a9ebcca
        .quad   0xbbe818c1f6a72d76, 0x0f75e97c404373a6
        .quad   0x9de146670bf9c4da, 0x380fefe1bfbb9092
        .quad   0xd53c75eecfb08d1a, 0x2a9aa263fb492d55
        .quad   0x364ccc7307165584, 0xa5ab7fe4179e4557
        .quad   0xea0c002762f1a196, 0xdb4ab9c762e7eed7
        .quad   0x8e2f6940b6c31bbb, 0x9fa4a874829f5028
        .quad   0x90194f8cf6975016, 0xa9c1bdf36e3d0fd0
        .quad   0xc6dad8eb681e6b3a, 0xe85e5d2b8383cc38
        .quad   0xa476f672a386b44d, 0xfa5c2d02f8d73b92
        .quad   0xbfd17c2991029ac5, 0xbbdac9b759375cf6
        .quad   0x0a77045d77ebe256, 0x96eda50d039933ee
        .quad   0xe6c89d710bbc8f28, 0xc10a76982367d995
        .quad   0x8245eee1d1c8ab84, 0x0eadbddc3efa5f11
        .quad   0x07711322ea563c0a, 0x84796cabfc3d68b6
        .quad   0x5b60b1de2454a9f4, 0x179341272e94ff58
        .quad   0x2a579ba4bbe6a29d, 0x2bb172bda64e7bd8
        .quad   0x64ccc7cd9ed05196, 0x3268085be1a55f2c
        .quad   0xe76e5d46b6d06209, 0x02952ba7aebc8090
        .quad   0x512fb6d19d173429, 0xb73336e6ca8fdadf
        .quad   0x742e86f290414bcf, 0xdd1d31aa5e55fe87
        .quad   0x844538f8cdd0a91d, 0xc88ffd6961be8454
        .quad   0x05bd345b8168c221, 0xdd75f53420ff58ef
        .quad   0x1aa8e0b7fef70321, 0xa4eda152d4080768
        .quad   0x0c6552e43d16b9e9, 0xfa41dcaca21d85fb
        .quad   0xac2b2b48a76c3d18, 0xdb64ff89f86da90e
        .quad   0x2226981d6a261500, 0x16ad589ae56c860c
        .quad   0x36f27d00cf78527d, 0x2076f13acd03018f
        .quad   0x94f9d7195441310b, 0x80c0b7323542567a
        .quad   0x8a6d272613f8a0eb, 0x8d2016317d6c2f4a
        .quad   0xdbb2fc7ae832c961, 0x1de987cacb786af4
        .quad   0xa634a580a2743a07, 0x6746369be2ab362f
        .quad   0x8bbaf9aae8a62552, 0x14ba5a0bdf2713c7
        .quad   0xfab0ed8334d64846, 0xe197aec79d6ea1cb
        .quad   0x84ba721be8fd6b2f, 0x4283ecd8f6a8efff
        .quad   0xed62284eb1aa6563, 0x1c9b7a4057fafe27
        .quad   0xbef57e1663d992b5, 0x6b9b976267b02ff2
        .quad   0x656c2985f49f3d7a, 0x95e9a8c9ca4bba6a
        .quad   0x08193e1e510d5360, 0x2f1c8586da85a71e
        .quad   0x436036b65a8c9dcd, 0xdee0e403c4134e6b
        .quad   0x53e1ac87d0dee641, 0xc54373dbb5b1e552
        .quad   0xc7806ae8e1a7aced, 0xf0c1a59ec43e45e5
        .quad   0x5c176c3db1f4c37c, 0xa7c3b684e73fe08f
        .quad   0x7e2ce0781a57a178, 0x3cd721c660ae1311
        .quad   0xebcd4e6fadedae04, 0x56e1d5b198cd12db
        .quad   0x4c56718e9bd2e73f, 0xab989a12ada50399
        .quad   0x146c9bd10eee1930, 0xab676215b4f04f4f
        .quad   0x946398abd60ca1cc, 0xb490e0c823623918
        .quad   0xcfd3f95ed6174330, 0xa155c1c544c33de4
        .quad   0x4f114fd192db2fa7, 0x0b02c08362437102
        .quad   0xd9cb26d6fb477b91, 0xc33141b7860f99fb
        .quad   0xe01bfd36d889f572, 0x287ab8f1e7749d53
        .quad   0xcbfe14edc7314442, 0xf54cd0f02b723ef9
        .quad   0xb6911d3318e97d5a, 0x3cbebee2c5b3a5c3
        .quad   0xe4e891e91ba03155, 0x1faa2b5f4fa9a79c
        .quad   0xd9fd7308bd4d497f, 0x89976ccc4b87d9b3
        .quad   0x7bd83572512bd7c1, 0x59dfa1ad8dfaef63
        .quad   0xa7ec75b72c994bfc, 0x6ba3618797ab0686
        .quad   0xf6f61c2d09f7f06d, 0xd0787661cf4a593e
        .quad   0x4ab1c7813ea19730, 0x108657193979e258
        .quad   0xfd75ea59f650ae06, 0xd4a4dc636fc718b4
        .quad   0x1666e39a8b57eb3d, 0x0a355b0c9b3970ef
        .quad   0x1f2cee21b48b9260, 0x8f46f9dcb5586228
        .quad   0xf867f9ebc1786fb8, 0xc2ac3ae5e2404fc3
        .quad   0x45b996db0d3d92bb, 0xe210d26e38833a53
        .quad   0x879d6a8da6e18253, 0xc588099b6265e6d3
        .quad   0xaa32ec42ca5e3d4d, 0x75aedb301f64a0f7
        .quad   0x9949930bfa2b30f8, 0x9e9a28a738561909
        .quad   0xdd682d8990526ed0, 0x000efc6c0997394a
        .quad   0x85701da83853daa0, 0x2061af8ef5b1fe46
        .quad   0x69e33aaa6793001b, 0xdf80f4bb3930a317
        .quad   0x8300a0209a365d7a, 0xc2939acd05afc166
        .quad   0x526ee1f924348a5e, 0x2a9e6fe38574142e
        .quad   0x9a0a6e6ea503472f, 0xb8b9be2d2ddc8ef8
        .quad   0xfaa66c15d7f02005, 0xa175a7a3a4255ac3
        .quad   0xe84a837ff9555811, 0x64130f5df7f1177b
        .quad   0x6b518d14b146635b, 0x03aa20f5416ca7aa
        .quad   0x1a2701206c3d03fd, 0xb409122c74d830df
        .quad   0x973f22439ee9233d, 0xc4eee468723ac8b4
        .quad   0xafa6dd18a4b498f9, 0x4e0452bfa3e7eb33
        .quad   0xc3385c296dd56eff, 0xc761e33d5be2ae63
        .quad   0x17c90b4df6ff2e16, 0x25e14950af3e0927
        .quad   0x3da9e41471393ce8, 0x317932343102a773
        .quad   0x7d95d2e57145e8dd, 0x86d0ec63d597615b
        .quad   0xf0b6ac05a70b125d, 0x4ffb9ea7dd520cb0
        .quad   0xd7a168041551b8c5, 0x1eb1ea7fc1616a8f
        .quad   0xc61b2b98ede738ee, 0x05e59ba1d5968eb6
        .quad   0x6ef5196069c02012, 0x9a9b7f8a49b493af
        .quad   0xf06b282f1f4d4cc8, 0x1a4d04daf036bf24
        .quad   0x7a74a743e3d37e46, 0xebce6be84898ef02
        .quad   0x49ca4532ad7304c3, 0x2f1b06017685458f
        .quad   0x614bcd82a30fef4b, 0x2f13af644963e1c4
        .quad   0xe38cc5030f3820ab, 0xd620cf325729cff9
        .quad   0x1a55814a55579423, 0xf0bc53ef09aab269
        .quad   0x8ada344625c7c525, 0xf2bf0b44e89b7eab
        .quad   0x41bda039349a714f, 0x942557b64f5fcf5f
        .quad   0x3819513e7c3456f5, 0x085bc47167e11948
        .quad   0x4374358ec8167bcd, 0xc0b4bc6309447678
        .quad   0xb2e5a0612761e025, 0x7dcc9d2f6416ce9a
        .quad   0x203414716dfafe54, 0x9b11009642b0184e
        .quad   0xc269b01ce7c08e3d, 0x8caa3b5267212a6e
        .quad   0xa1d6aee05e49fbe5, 0x0205a556e20f5166
        .quad   0xb6c36ad013f70928, 0x3ee909aac20abbfb
        .quad   0x98f7e419f299dd1f, 0x730b0bcfff7c9627
        .quad   0xc2be4759b300d903, 0x16840c861bbf1e39
        .quad   0x11d1e48046cbef32, 0x72c13d6c50d0fd92
        .quad   0x34421b75d6080a45, 0xa8aac58eba6688e1
        .quad   0x9ffaf3b3c3218880, 0xa1a66a7475bd66f3
        .quad   0x8b7ef02320a4bd5b, 0x448b6196c869bccb
        .quad   0x9fa75f4b238d2666, 0xf985e984d30f0251
        .quad   0xdf57fbcbd86d95ce, 0x7c6c6c4cba548e35
        .quad   0x4dbda1216fa231bb, 0xd455d7f43502f31e
        .quad   0xa7f7b40f1c2f0c3b, 0x2ec8031c2abc1456
        .quad   0x1afe79e40c5f038a, 0xd6cf92f36de4728b
        .quad   0x1982f2082a3b284f, 0xe53b4907297a91ea
        .quad   0x4a276e43d55962f2, 0x00efc7e70e61e969
        .quad   0x5a76e7d9a19325d6, 0x678855bf27bf1c58
        .quad   0x9562015b0b039435, 0x0a462ae88c6da578
        .quad   0x6a7bb7a7b0348477, 0xe10f5491d67d594f
        .quad   0xf23938e160c25f0d, 0xbfc34ae1d2b72026
        .quad   0x2952f76f094d2696, 0x6605000e974f4879
        .quad   0x68ca4352ef4f73e8, 0x9f3a69d10d21d356
        .quad   0x3100e4f2962ffead, 0x02303555757d42c6
        .quad   0x35984501f0c8f62b, 0x533230015c2a4e31
        .quad   0x0a316662281cdaf6, 0xf5119cd679a0f440
        .quad   0x7d64eccc4394feba, 0xc9fa7f9349e07f46
        .quad   0x06357d8124661da3, 0x8f9417bceb7658e5
        .quad   0xe695e87f11a94210, 0x594ddb4e102174cc
        .quad   0x8524bfbef9378243, 0xb09a27e499a418d8
        .quad   0x432565681ca77e26, 0xfc48ae419435bded
        .quad   0x7d8a3618d048c35c, 0x1adb822474d1a292
        .quad   0xeb444a39f7b8b98a, 0x85105e2ed8da4968
        .quad   0xee9393e24cafdf0a, 0x51522fa1e8556580
        .quad   0xc1d83cad4ccfc357, 0x8ee50cd2c564cac6
        .quad   0xead80366f121760a, 0xbdad0783dcdbb0df
        .quad   0x32a3560f16ed35b6, 0xcda5354b88b2a601
        .quad   0x70d10bd58b269b5d, 0x13f9a3485f53b230
        .quad   0x0b5957a191218b86, 0x79e815f812a51f30
        .quad   0x983545e0b58846c3, 0xde353dfcc4bef064
        .quad   0x68efb69fc6c93b04, 0x79c113b1ac6b1b2b
        .quad   0x6802aaa6012aace2, 0xf421222c06cd8596
        .quad   0x374e9d484cf635db, 0x4a082919b714afb5
        .quad   0x946498907b9648c6, 0x97db623131ce2933
        .quad   0x960685e58dda1318, 0x2a9bc4d586827367
        .quad   0xc382d49444459ad9, 0x8c718bc956f73f60
        .quad   0x1f22d9db51a484e7, 0x28ccc555b75a8924
        .quad   0xdaaca6693f1682d5, 0x3f437515d79709c0
        .quad   0xfbd8c6c29ffdfef6, 0x9326423a378191f2
        .quad   0x79d780dce351b61a, 0xaac21d4108ee7c03
        .quad   0x5e1674e53d00bbb0, 0x017bd9b0d8371f27
        .quad   0x92f7955e2207eb20, 0x4880f982b2cc4670
        .quad   0xecdfe1b1736e53fc, 0x364873b73d2a6b97
        .quad   0xe4eba5c24cf9c391, 0x51155e0dc4ae8c0e
        .quad   0x52a94df2636a74b0, 0x2e08d38d0d45033d
        .quad   0x129ba5b89bb1ebb3, 0x54c143bd0994d06a
        .quad   0xea0ed79072d0e1ee, 0xb65b88ea2a4c1ecb
        .quad   0xadf86a829b027b8f, 0x30f9913be98c4f4f
        .quad   0x066fea7716323d0d, 0x07150ab3b3b9a95c
        .quad   0x834336e10ddb07cb, 0x498e2034be077e0b
        .quad   0x701a048ceaf9d8df, 0x5d8f0acb1d25075f
        .quad   0x89dc4e15bbb23d02, 0xa2dc9c13aa274510
        .quad   0x766ed29cb288acf1, 0xf25ec993ab1b61fd
        .quad   0x3f4944130e3862cc, 0xa5af3de6af609f87
        .quad   0x6cceb69adb51dc24, 0xa836e7c397302f8a
        .quad   0xa70ee14426c07011, 0x91f3ee04ac0420d2
        .quad   0xb96b8edb6f46cd86, 0x08a6317e76783801
        .quad   0xb15d383e6d586096, 0xd73c79cdce3ffe91
        .quad   0xd08475e6295b8de7, 0xcee375981aa21293
        .quad   0x101ba9c55fe84d88, 0x02890ffd2914dacb
        .quad   0x398d6c8829538744, 0x8c53d5bae6920cc7
        .quad   0x431f066cba94ecd3, 0x9ffb11b84178248a
        .quad   0x91bc724b325957a2, 0x58632fbc131447d3
        .quad   0x331aa313d13aafb7, 0x8170a0fdf00e537f
        .quad   0x1437555ec8f534cc, 0x76a55c084eed1aff
        .quad   0x24646d1a36ea783a, 0x48cd7d98cc6fa29e
        .quad   0x25d47116878c424d, 0x4c61ca5f57c46c99
        .quad   0x9407ca64c5772b58, 0x45f3e3c653a415f0
        .quad   0xc317c4367c97a4d9, 0x2119669b72ae95ea
        .quad   0xffe69bf1f7a22708, 0x3d65869d4b18447a
        .quad   0x0fa6cba02975ef40, 0x4581477c5ad5ef65
        .quad   0x1a6e043027b540d8, 0x8fa8603e7b1d26c3
        .quad   0x2899a5a4893bcea8, 0x99a1ee7abef49745
        .quad   0x75d6bf240032f765, 0xd255df746bfa4d6e
        .quad   0x12b5175b2adf1777, 0x5d1d8d0390da89e2
        .quad   0xd5c07409db4b34e8, 0x6dd807ee9863e3bd
        .quad   0xcd1c5f4169f152e1, 0x6344a1489047c1a4
        .quad   0xf98eed82bd0fbe79, 0x93b118d98bfa1ef7
        .quad   0x4e42beca999772e8, 0x051bc1a97556fc97
        .quad   0xa0b1157e9943b47e, 0x3a666e342f074970
        .quad   0x7f79689b10926732, 0x297ee8f1c021b7be
        .quad   0x434b81429c2e6ab9, 0x1f8c49dd3d523346
        .quad   0xf6ed4b76994426b4, 0x54f03dadb9b2a6eb
        .quad   0x4b17dcbd95bf30dd, 0xfcaba0ee2fbd45a8
        .quad   0xdec0486614cc8767, 0x9ebc3a2af76bc8bc
        .quad   0xaaa159eb810d9eec, 0xd27f6789e38cd092
        .quad   0x14923bfb83bcb85f, 0x771741ccf1f53a3a
        .quad   0xe89b8c3acf5035da, 0xdb214e867a9951d9
        .quad   0xf8983dc294bf9b90, 0xfb69942871ce6809
        .quad   0x9b67990d9b543f12, 0xce3caf5c12ef852a
        .quad   0x2dd3bb003aa51da2, 0x7bd485ad5c60f581
        .quad   0xccd52ae82e712f7c, 0x54db63ecc7997aa3
        .quad   0x7d4eebabca695444, 0xe6e345c2942ea651
        .quad   0x407693c5dd55a791, 0xc9258c6c55fbe97d
        .quad   0x7245bcae139803a2, 0x7bd960d6661efe34
        .quad   0xa92ab6cf7f6934cb, 0x41e0e4bad5d73cd2
        .quad   0xdaeec68bd63c5245, 0x4a17f0a25e495d33
        .quad   0x92abe52a57195d6c, 0x02fdb7391b76bb17
        .quad   0x2f0f500e0ff6da86, 0x5e67df3d6a882031
        .quad   0xc0fa276d9743bfd0, 0x2ca7f076b2c3f8ae
        .quad   0x6adaa943e5033b86, 0x48abe27024c07452
        .quad   0x8947aa0223596731, 0x84866afeed4dcc9e
        .quad   0x1758707af5f77985, 0x7edb8561d570d27e
        .quad   0xf35e3b2ca11b00ec, 0xb39d8033bf37c2ce
        .quad   0x6174bf031923bbd3, 0xe2dfacf0e943596d
        .quad   0x16b37103a3bde4da, 0xd6e2da4a2e0c2fb9
        .quad   0xb055df50bfdbc125, 0x1ef957fd3f29e902
        .quad   0xcf44ecb40b3d5dea, 0x36b5c5ea19368f42
        .quad   0xcb19552dc0aea488, 0x5789d213f2d0ba51
        .quad   0x74cddf46820ccf55, 0x704a28c812d7956c
        .quad   0x692dce11df954a3f, 0xda941b83f8267647
        .quad   0x35ee89d247a98121, 0xd19e9516e8ffc76f
        .quad   0xccd0573c55d0c28b, 0xa7533c398d4ad184
        .quad   0x950da8ea3347dea5, 0x6e0775611563b6cd
        .quad   0x14b5c39ece31e29d, 0x5cbe3935f0c4c021
        .quad   0x27562820432f56da, 0x23f9781a0b7e59e8
        .quad   0xf96c90d1ca20a820, 0x8546a2c1b8b98a85
        .quad   0x1b2da47de4631359, 0x78c9a5694394a6c8
        .quad   0x7485c31fb8a023b4, 0xe40ec1907ea105d6
        .quad   0xa0c39a446c3691fe, 0xa36ac6d1fb96de97
        .quad   0xfd21f08ece87d018, 0x29dfd641a7ff364e
        .quad   0x62e4b95b51cbf10d, 0x83b278272a08b0e8
        .quad   0x5fb8878d651d607c, 0x0b6ce0d402fbf64e
        .quad   0xa2cfaa2628e93367, 0x7fb07c3d5e8a1f76
        .quad   0x565d9cdee65d7b7b, 0xcedbdb3ed86080c5
        .quad   0x9196220136b35dc1, 0x1e137284624b59f9
        .quad   0x71e187700b9f3b32, 0xfbf2cbe83f2efd0f
        .quad   0xc775d674fadfdc46, 0xc71e1d56934a39a9
        .quad   0x8e03b45470221769, 0x6d603ae7e76ac415
        .quad   0xc9d72f15877bc08c, 0x1719fe8715c07173
        .quad   0xd029543f89c822e0, 0x6e16e9046b018e08
        .quad   0xc3d1022262b8ed89, 0x91025af010bb7ffe
        .quad   0x10e333f5d0a1367d, 0x3b0869c9156bab8c
        .quad   0x6fc6ab030b6dd2d1, 0x0b46dd2e236f8e60
        .quad   0x90a58cda746b00a1, 0xb796bba2909d8a42
        .quad   0x4849c2edacf516ac, 0x6c9f8b9d6cdcd8e3
        .quad   0x9903374f8342d266, 0x376a79c2c0d176bb
        .quad   0x10d2a41be77976cf, 0xa94dec9f0cae5622
        .quad   0xf64694a87b8dff0d, 0x0883dc4f9911bc59
        .quad   0xd2e681565ae01420, 0x919f78774584b2d7
        .quad   0xbe27da6a3d2af7bd, 0xe3e24fcbee76b8dc
        .quad   0xbb9e8ae8a02e7af1, 0xa489847dc38f4e61
        .quad   0x7bf750671aa02978, 0xbdb2ee60b00ccb14
        .quad   0x5283b2062a9796cb, 0x7b712a6e92bc1797
        .quad   0x03ab5653d03f30d9, 0xe7bd66f19119c364
        .quad   0x9237ebb46263e20f, 0x9257c35cdf3e79bf
        .quad   0x74e31aab681275e3, 0xa6e677589f148741
        .quad   0x5e2336bed3f9b18b, 0xc6c93e3baa16730d
        .quad   0xaae0f6bee151a9e7, 0x79dc598d7e10e061
        .quad   0xc0d2e26d990bdecd, 0xaf26f6e00c4f688b
        .quad   0xa8639ba6522e5326, 0x4dcea27cc95e5dbc
        .quad   0xa428eec6054f7e80, 0x548a79bd617009b3
        .quad   0xc4ef3396d42dcc52, 0x25d335b3427c3641
        .quad   0x54d8557f6d567ea1, 0xa22ee803dfcbbecc
        .quad   0xf804d9a344628ae7, 0x6c292e719c05c101
        .quad   0xbd0ea75287ddf8d0, 0xf3ee2e17bc3713ff
        .quad   0x51b221fe948053fc, 0xdf17dce2f1223b2a
        .quad   0x05123db1051336be, 0x618c3c8bb60efe69
        .quad   0xea489bbee7555a92, 0x0c9bc4471b3c1cc8
        .quad   0x92d839ee08201f25, 0xfd879136a8fb144b
        .quad   0x4b8adc5a2e4fcea5, 0x427275c644608c00
        .quad   0x94ecc99bacfa3fdb, 0x2435f1e86ad9add2
        .quad   0x51d116763ff641cf, 0xa1e5a2c820022269
        .quad   0xa7796103d70848c3, 0x32c3afcb70d7ef29
        .quad   0xdddc268dc07bd911, 0x3115356ada7e0bac
        .quad   0x37a1eb24126f818b, 0xfe693090080da352
        .quad   0x125327119cbff80e, 0xd85c75e8926145d9
        .quad   0xc78687a74fd385f1, 0x8f992d696e6ca588
        .quad   0xc0094a8b0d24b528, 0xfdeb29beb9f71584
        .quad   0x732f62b8d3ccfaa1, 0x45c5bb2d2a6352a8
        .quad   0xbc32b73bd7149990, 0x7a49a8bb364d1bc3
        .quad   0x95fece840abad908, 0xa10fb544d6c47318
        .quad   0xa94ad6f843183255, 0x1c1ed8bc45599a62
        .quad   0xe806bdb1684709b3, 0x88e1d54224a20aa2
        .quad   0xc6d76f1580d51604, 0x5cbc54b395b3280c
        .quad   0x53cb48b4cd7d7276, 0xb6d03318d06e2b6d
        .quad   0xa0b6a0695b9607e5, 0xbec3f3b793b84040
        .quad   0x480fc428a8ba6a83, 0x6b55d5ad03092ecb
        .quad   0x2fd412f2de80e0ed, 0xaf3ede90d9d8dc39
        .quad   0x94ddabffe283a725, 0x000f37a4af6a3ab8
        .quad   0xd745cd208f428a16, 0x2c843c2d7a9b2eab
        .quad   0x3abd4d777ad7c998, 0x2b76c1813ababa47
        .quad   0xf802514df0d83219, 0xb585d0ce9f634541
        .quad   0x65c93a88ee8121a1, 0x13ded7c4014ba41f
        .quad   0xe28f3b00f0a6e906, 0xf2c8f2dd07f15879
        .quad   0x97e3194bede5af04, 0x947734c207de47b2
        .quad   0x51197b44b59c7f5e, 0xc2ec82fc51256b68
        .quad   0xb6e29902abd0e043, 0xb5611ba1d4a29166
        .quad   0x82547284ed09d034, 0xaca0ef6744a4528d
        .quad   0x327c1fb1ccc42e71, 0x529a9077f86dbc22
        .quad   0xa7269ec3cb43ffe4, 0xaa5bb0f0139afdbc
        .quad   0x641ebc4ca7e959d6, 0x6ca5a638f9a3c95b
        .quad   0x0114f56efcb675b8, 0x1f9c1e8b0417c9fe
        .quad   0xb0ec0999574b4723, 0xe808297c282d43d3
        .quad   0xafbfd2cb277e2461, 0x071fe32e6bf4fbf4
        .quad   0x2cce8e927b137a07, 0x0747c09487bb4610
        .quad   0xe6df98f41f500df9, 0x98682d9909281904
        .quad   0xbc32e36ad427ed4a, 0x62c5b15a705f3423
        .quad   0x127c10eb14513bcd, 0x480d4812ef6e4263
        .quad   0xbae101baf9d82645, 0x30d6bd1d20380cb2
        .quad   0x8382c16776dfe832, 0xe5bb1f5e2cd719ed
        .quad   0xebc5fd3904e8f1e0, 0x626735d710d28d16
        .quad   0x11faf98de2731b35, 0xbd67fafc7514781a
        .quad   0xdfd050a8ba9b9794, 0x328f98424a134c4d
        .quad   0x411e8dbaa14ac7da, 0x66beb5ace542c4f6
        .quad   0xd82d75354dc19009, 0x706b1ce43fea5d05
        .quad   0x3b829e416baba6ca, 0x956a2d5fb9c45767
        .quad   0x272649025a2d7b0e, 0x42de7f811cb7f37c
        .quad   0xe465b10366680dfa, 0xd1013208ef20783d
        .quad   0x665d96e7248450c1, 0xe009edf1452507d1
        .quad   0x977e5fbeccf8dc23, 0xb028e22f507a6c8f
        .quad   0xef439c43933eed63, 0xb50d774eacbae665
        .quad   0x4402e9c2c1fecda6, 0xb9b9ddaa54f31422
        .quad   0x615d6e53ec2ca97c, 0x1455b31e2c80c7f1
        .quad   0x3ff611fde88700f2, 0x1cd94cacdd865749
        .quad   0x59c1805811c0e81d, 0x08ae5dba40095f0c
        .quad   0x04b12c1ce34ee940, 0x247962b0ab45cdb7
        .quad   0x84d53750ecdba91e, 0x02f3cfea58d8c7d5
        .quad   0xf1ecbcd479c7dfa3, 0xb56185824b3702ad
        .quad   0x117461b81215fefd, 0xb9d874ae0d32f2d4
// y planes of table 3
        .quad   0xb88cc897b7ac32a5, 0x8d73b63ee225c180
        .quad   0xb93ff8a7037b36b1, 0x7b07dfdb3ca32d2b
        .quad   0x2c5d93e11f1dc327, 0x32425dc95bd519c4
        .quad   0x02d2e07ba80380c1, 0xb607395e39f21814
        .quad   0x141c72ddbbcec46f, 0xd469606bfb2cad36
        .quad   0x8e50bf82f29533ea, 0x2f37cbf5e3cd5908
        .quad   0xc2e6eca4dd780ef1, 0x0784505c563a7ab8
        .quad   0x93d0c1303f4ebc12, 0x5cd52ded67dbbce7
        .quad   0xfb54fd1eb2d0a2f2, 0xd4592c005012784e
        .quad   0x41061d1a65d0c1d9, 0x7cbd142b426026a5
        .quad   0xbfe46532b4e3b9da, 0x62a2a5110d828f35
        .quad   0xe3f03488ae26acdc, 0x5799d013f7eaf311
        .quad   0x0935aa843f0a15ff, 0x656ecbc44674f6eb
        .quad   0x2d669e8631ed6d5c, 0xb92b06bfc4414f51
        .quad   0x9fea58c4209b8867, 0xf8cc516d0bb4e50f
        .quad   0x793fa18cbeca26cb, 0x2e63f9791915c5aa
        .quad   0xb93063ac7977d37b, 0x4c0b58975cb8fa5d
        .quad   0xd8928ddc70882766, 0xd632777cd9ef13db
        .quad   0x3935dea91accef95, 0xc1b8bfdfc654c367
        .quad   0xc37c46876c026c20, 0xc23c24540c9f08b0
        .quad   0x759518d480fdfc66, 0x0549d62f366c6b58
        .quad   0x4f2a4f519077af94, 0x20352b93129b1909
        .quad   0x3c5d3a567c96a7e1, 0x9846d0a8988e3a88
        .quad   0xa631a80e7a5ef891, 0x71b448e992740244
        .quad   0x7805ebd50f9fde44, 0x213b154d56c7b86b
        .quad   0x408f5d63fa0d5278, 0xbef0dffb93a77aef
        .quad   0x1bdf37d0d31c6fe3, 0xd3ce9b52a648d99e
        .quad   0x92c995d9c273fa37, 0x35884dd5692723ff
        .quad   0xa25c8157acd7bdba, 0xab7021f76078512e
        .quad   0xa671b940794322e7, 0x9a75e5f2503c323b
        .quad   0x86f2a843693a6712, 0xa88808f65761d059
        .quad   0xcad2d7bcb0fbbe6a, 0x322ed7d7cc12e9bc
        .quad   0xae9dba1bf06c8b64, 0x6c4fdac651dce8a1
        .quad   0xbfc339b52ae785a4, 0xcf757f9ae3d21ccd
        .quad   0x64e600104429a11f, 0x1c7aca2ce1c57804
        .quad   0x129726737f400f16, 0x481605fbcad3c087
        .quad   0x2e695bd3bf94e042, 0xccd26fd6f0be330b
        .quad   0x1392f7995eb58d6f, 0x2591bb932541f324
        .quad   0xdb762ddde012b59e, 0x7f4b5031ef46d7c4
        .quad   0xbbe50c133326e7ed, 0x9ec07d12e442cf5a
        .quad   0x0328c5f9fd533304, 0xa0a2559e46fc1261
        .quad   0x40f7d470c8bdecf8, 0x266e6fdff4c86717
        .quad   0x2409f1770e8add21, 0xb506680e37754149
        .quad   0x19b53edf9da15743, 0x78f16d83d1a312a2
        .quad   0x760f00aed7fcf2b4, 0xdf722a473c0d3c43
        .quad   0x7c212f792c3a41f5, 0x3c8a986250bdae9e
        .quad   0x7e4a0bc420941ec4, 0x40b6cf891b8fc134
        .quad   0xff628ae51e123792, 0x83776954292b9d20
        .quad   0x60310b9e47e1a211, 0xaf184193e6deb533
        .quad   0xfc22d1d050a866b8, 0x30c5228bfc7c35be
        .quad   0x82ed2a8f512f367d, 0xc4f802667e2f59d5
        .quad   0x3f625d2628e01216, 0xfb0b822a73a6c8c1
        .quad   0x0babd15418780167, 0xc70ee9c8b6bc4a5d
        .quad   0xa852d642fb1bc811, 0x0e2ca32706cb3d4c
        .quad   0x1cca62f50d64171e, 0x106fbea773f491fa
        .quad   0x82a16ce98b470116, 0x74ff346d47f3b157
        .quad   0x1f02e170a301da9e, 0x8dfac701d630b4a7
        .quad   0xeab7ea0b03ccd485, 0xed4046b57d0b1eee
        .quad   0x9009e6ee4630eb5b, 0x33ff3000959dccef
        .quad   0xa0b2cceaf45f9ca3, 0x04ca90f13864eadd
        .quad   0x08abeff41c5cabf0, 0x2e0d8e22d57a7c31
        .quad   0x6b252066c449dab6, 0xb0af7ee58d59d6f6
        .quad   0xe875dc1d68825284, 0x942737e9d6b4f932
        .quad   0xc9379c07b82f8f1c, 0xd3517db2f6f13276
        .quad   0x81e81fd5f3b51850, 0x3b0966fb919c5a6b
        .quad   0x7784916cc1b2b133, 0xbb5a31844b810414
        .quad   0x117dea430639972d, 0xe0501928bb8a525f
        .quad   0xac3755ac760aed08, 0xf798ef75c745e519
        .quad   0x0dd5f0bfc081dabf, 0x02ef95cf9aed852f
        .quad   0xaf84904489cdf830, 0x8a23855391c7a0e6
        .quad   0x1950838956e33619, 0x6f556b74bbe52d33
        .quad   0xff221afc788216c8, 0x0dc1008430fe4e91
        .quad   0x555a57fffa462fe1, 0x55d1c83662d8694b
        .quad   0x9da79b2e94454961, 0x17d5dfb9a618836b
        .quad   0x7be77b9266676fe9, 0x5de668751f9aabe6
        .quad   0xb712e5232cbe0fd3, 0xb604686e0295f249
        .quad   0x505d953846e23d13, 0xc23db9642af7b00d
        .quad   0x0db22cc266d2033b, 0x5d39ebe0916a8217
        .quad   0xcc7e0e9da8893922, 0x740382729a391fa0
        .quad   0xa29b17f4acc2bfd1, 0x8af5fade5ad454bb
        .quad   0x5987095ea110e7e8, 0x89defb6a65c93dea
        .quad   0x1eba520b24e48210, 0x1e7c4aa09fe7e924
        .quad   0xbd43746508808d4b, 0x51914a5b5847a71f
        .quad   0x0bab3a7c601940a9, 0x180368a903496b74
        .quad   0x544fc794b8f34cab, 0x3de06d53278b51d8
        .quad   0xa9bfdec8d3b80b9b, 0x38e8eab5d35bd748
        .quad   0xff317e93e7692a36, 0xf209dcc47c671590
        .quad   0x529a0a168ee52d68, 0xee84ec7b13ebcf81
        .quad   0x5f34994fc00c5e84, 0xbc22f0c4a074bd72
        .quad   0x75cd0a3fa6752a97, 0x98dffe8d5952d262
        .quad   0x10a14953cd3203d1, 0x84f3e399c458fa8f
        .quad   0x071abe24d0c95866, 0x3f892d55f8f31c4a
        .quad   0x4d72a67ea44d40bf, 0x89bd94e062b333c4
        .quad   0xb70d05bf9d510145, 0xfba1c758f3232f23
        .quad   0xcbe63655ccab1db5, 0x10aac5c837e99b8f
        .quad   0xcef58fd7535830f6, 0x4110a59671ecb91c
        .quad   0xf6bd4306264ac5d0, 0x0297c16cf5f43e0a
        .quad   0x558538e42ccd30b6, 0xed3bf9c60b9e5520
        .quad   0x8184a90c137b051b, 0x2939d4db99b1c440
        .quad   0x2b5d4d59c837cbf6, 0x05c78a6cbd700d27
        .quad   0x7af101e2d07cc8a6, 0xfdb6348309884a82
        .quad   0x8a8af5ad91f345ec, 0xae7a5b6f0c63d712
        .quad   0x74b97e4adfc6ccde, 0x02c188eaf742e31b
        .quad   0xeb5e243554ad9cf2, 0x29d2921b1e5ad64b
        .quad   0x08f34098a3052500, 0xbd1b20c0ba819a20
        .quad   0xb7a2c2012ad983a1, 0xb2e3594af2da08f5
        .quad   0x8237f389345905cd, 0x2bda630af10c3086
        .quad   0xd34f611037a7b88d, 0x1817ddb0621c7634
        .quad   0x56a3248de486b910, 0xc7f111fc50dae43e
        .quad   0x7072ffbec4d2edcf, 0x9f103d2abd1008f8
        .quad   0xef49afe424477eba, 0xd50f851bc28b30ec
        .quad   0xae556164f6dd10e1, 0xe973d5d703500b60
        .quad   0x8d591dd00114263b, 0x6cc74753b73f0179
        .quad   0x035ebc65a1dfdf00, 0x54308efd4fef8674
        .quad   0xd625f00c864c4d1a, 0xbcb59f2556a57373
        .quad   0x2241af51fb64035c, 0xa60165ea10127c3e
        .quad   0x6f5cd5e43947894d, 0xd49d3c81844e9308
        .quad   0x8ed793cca4e29dd0, 0x10a243e7c28f6e04
        .quad   0xafa1e9c56a3bcaeb, 0x7ba2d19d700cbabe
        .quad   0x08e4681313b52984, 0x8b1834440b6c1e1d
        .quad   0xfb49678a8f5824fc, 0xfc32e9b592fe2739
        .quad   0xff73b49615107f29, 0xb2903893300bdf75
        .quad   0x6dc428c06fe337f8, 0x6d4d79100e3f5988
        .quad   0xd9d3660d6f8a27ec, 0xffc25bd320ba2b41
        .quad   0x7d19ff95a1a86f6d, 0x2fe06cfd959bea59
        .quad   0x03ddce92ff2853c0, 0x718ca1c943243a43
        .quad   0x2f35f1c04941b415, 0x742fc16cb2c0b99d
        .quad   0x1a8de4fe91de3e04, 0xfe1a6e5b2b2f6298
        .quad   0xae0d9c741c570bf4, 0x90bc247acdca88c0
        .quad   0x11ac2fa7e3ae660b, 0x9f97388a53e18426
        .quad   0xde7a42ca36d00d5e, 0x95574562afef2001
        .quad   0x5d3d97d20a1c0d4f, 0xd989f903fba688b2
        .quad   0x2f164bddefcfdc33, 0x327676d737e4b314
        .quad   0x22cbf51827efafbd, 0x9171aede9afcbfbb
        .quad   0x128f6d8cb5c06396, 0xc421c06b789d8774
        .quad   0x0da1d835a4a867f3, 0x71cab764f2446032
        .quad   0x866506aefa047fdc, 0xa243e967738a19f9
        .quad   0x438e13d706721bbf, 0x2ad5cefc8eb19cf9
        .quad   0x5b41dcdc212d7497, 0xa0c75f52e519b518
        .quad   0x3f6b4970169d5134, 0x36f6c293c20663df
        .quad   0x55d94c17a1e13f6a, 0x2600e0949ce64b4f
        .quad   0xb0cca878e25f436b, 0x4a73d04a708d8aa9
        .quad   0xff1fe1d984438e96, 0x806c82b38433dbca
        .quad   0x4bbfa7a2a41a366e, 0xe5e931f413e3dd9d
        .quad   0x2024ee8a0467dd4d, 0xca7ebbd78337fb52
        .quad   0xee3e90b83e82f6b7, 0x798663898b073e2c
        .quad   0xff63dc2eb568a977, 0x5c5084b17e66ce00
        .quad   0xbc89aba35467e508, 0xcddecfe44bffccd5
        .quad   0xbbe97a6c65cf8816, 0xe37a38557d9750a1
        .quad   0xec7d07f16339bf13, 0x9d35fdf0d38aa436
        .quad   0x7291c083e319020a, 0xf7b1a134784f33e7
        .quad   0x2bf90bd05ef4abe2, 0x76f82d17ef98334b
        .quad   0x0900932c513da10d, 0xbd03ac6e793f0fa3
        .quad   0xf1262fc9faa24f78, 0x90e392d4a403c80a
        .quad   0x7e58d59a62ef281b, 0xd2733499ceef2d5f
        .quad   0x55e78a672dda9366, 0xd797963b6d1a5d2d
        .quad   0x64b334151b163e6a, 0x142697f32758eab7
        .quad   0xc116f7f334b764d1, 0x572c3cdd55d8f5bb
        .quad   0x9c0b9bcc18d4cef3, 0x82db4503b6f43947
        .quad   0x3f4d545449bfa75c, 0xf546bf4c5a74f96d
        .quad   0xc7ffeed5ad6c50d8, 0x89ecbfc912015513
        .quad   0xcb533d89f244200f, 0x6c6cc711ad1aba0e
        .quad   0x0fa8cd72e77d8764, 0x57adf18afad7025d
        .quad   0x6303fff0e51918d5, 0x33d8b1d556fe5d50
        .quad   0xc4e5a3cf6a066417, 0x4c70b44980c6a683
        .quad   0xf2f7e93e238de95a, 0x1a599f4c7d54630d
        .quad   0x9cbd9a048ae0d190, 0xdedaaa0c74cd4e7c
        .quad   0x3a54ef30778e14a2, 0xc650f04a6a492f71
        .quad   0x8bdd46533d7e662f, 0xd5d61fb98750a22e
        .quad   0xc4b3e188f330c8ea, 0x043b2967c130c928
        .quad   0xfc4b16bc0d6c6392, 0x6d147fb62a62c90e
        .quad   0x5f9d7c3a4715edfa, 0xa472b173eae5e8dc
        .quad   0xc40a07cf6f412396, 0x9fb92a2a117d6c1c
        .quad   0xb96f9e53d44ea2bf, 0x035e2f04f5cb25e7
        .quad   0x58910f8e76a87be0, 0x990bd599e234d97b
        .quad   0xb8d0b6a7367464a9, 0x6f8a6afd4cf0b225
        .quad   0x1d032b6f98b4a6c1, 0x303968689f219c15
        .quad   0xc5c035631d34f693, 0x3ba92e7e7b4f9140
        .quad   0x2b901e74aa65ea21, 0x53b29824b319be53
        .quad   0x202906d3230f8fb2, 0xd8b4a49b4d447855
        .quad   0x62d3516ed524e1ef, 0xbefda13328baccf1
        .quad   0x9f9319d2baf7a7ac, 0xdfd2de3be135d22e
        .quad   0x23a00e631cbfa55f, 0x506788225806fd11
        .quad   0x2b08fcd9c7a887b6, 0x1e1689a875828a62
        .quad   0x541fe16a8d06cd53, 0x62ccceb5fa1d0672
        .quad   0xbb63df505a35c5ac, 0x5aa7ec2b615c49d8
        .quad   0x9bfcc89da1ed5688, 0x03509d7709158beb
        .quad   0x48acf1f83e1cf016, 0x52d65b72273d243e
        .quad   0xf4d9aedeffaa3c2b, 0x15ec35f4e2b63605
        .quad   0x0758adcbc94b6539, 0x504e3283c015c1f8
        .quad   0x02354d487f58c678, 0x686877be81eb8d7d
        .quad   0xa36e347cb57391db, 0x1c309cc98b6d3b4e
        .quad   0xd3310acfe8284f2c, 0xf655850f1a0512ae
        .quad   0x8fe83d797f9dada2, 0x16895cb55568ac0c
        .quad   0x21d4de210aef4523, 0x4e233d8c254783f4
        .quad   0x6d36b1a650b46b1a, 0xcc2e4936eff9f1e0
        .quad   0x0a4ce7ac136f67c9, 0x25188e0595a3dee4
        .quad   0xfcd87562db191c86, 0x7d1f87a20a895657
        .quad   0x8b356dc83fab104f, 0x0f9c139f6035041e
        .quad   0x94b548dad98564f1, 0x54090f1b4878c7eb
        .quad   0x27967d4da7b8f16d, 0x361f24fa84b67629
        .quad   0xbba5c4976f95a47f, 0xfe7c086a4554ffba
        .quad   0x36e5b1c84404545d, 0x66cc896380f0cd3b
        .quad   0x08847288ad420beb, 0x7269ea8069439000
        .quad   0xc5c4efa189dbd545, 0xce2c70847a5216bb
        .quad   0x11d0366bf4713470, 0xabb906e57e341b48
        .quad   0xc0258f74e96ea6dd, 0x8628a04e6ab69ca7
        .quad   0x2d2c05c07fff6302, 0x26817fe903c00004
        .quad   0x23d7ca964113466d, 0xde60ca336ae05fe1
        .quad   0x98bcbb7314b537a2, 0x283fc3520831ef10
        .quad   0xb542adc491c27354, 0x071b5a7f28e7e2a5
        .quad   0x6de61dc31757597d, 0xb3e101de27a6f8c2
        .quad   0xf2990bc552523a3a, 0x35172c746640677e
        .quad   0xfe4b63b19160face, 0xe38984bf61640bdd
        .quad   0x2bc4b1c5a2000453, 0x3dac42d3de6ca6cc
        .quad   0x94d66dd6b6b7bf86, 0x715750e03883a88c
        .quad   0x45d4447b8023ef36, 0x2fa10d998be3ad80
        .quad   0x3830a1f96a5df863, 0x1433fcafc788129c
        .quad   0xfe0abae541ab508f, 0x0ad175b1b804bff5
        .quad   0x78f8b12ee2433d6f, 0x2e23f6f981067c3c
        .quad   0x19295ae2af56cc0b, 0x409e16960e225059
        .quad   0xd81b848823739145, 0x4de7b42474247de4
        .quad   0x7f20f0958926207f, 0xf0d3fe03d4df8ebd
        .quad   0x17e3ff3789c15001, 0x0a9e83d5d002de9b
        .quad   0x3ef3ee20b4e71e6a, 0x7f9d4b80843a2a49
        .quad   0xfea2cd39923fc70c, 0x6ec3bfdda1a4a59b
        .quad   0xc54f640c93820954, 0x3da85941ce40ed7d
        .quad   0xa8540beda3b295ef, 0xf42925d83e9e3986
        .quad   0x3e0f81191b5eb30e, 0xc1f307d6f618ef77
        .quad   0x66ed548971343b62, 0x4ee7c7478fc60546
        .quad   0xc91ee46dc6f2207a, 0x5c4d39752613ac7d
        .quad   0x5d4d5b9198387895, 0x095a595b3abc67d2
        .quad   0x3f879a9a38d5aa3b, 0xc3d81c874ae42892
        .quad   0x7bc695789b6c1299, 0xf6f1a2107205c2b9
        .quad   0x6251770b013b6138, 0x5064d5338eb83fda
        .quad   0x9b10486fdf64687b, 0x1d7f612b1470e4bc
        .quad   0x79ff8708765ec0a3, 0xecbe34ced7444f2c
        .quad   0x99ffeb403db64429, 0x8e58621fa1bcf274
        .quad   0x72512db38afbd940, 0x401fa7bf5c62b94c
        .quad   0x0f13774156dbfd57, 0xc74acc34ced92444
        .quad   0xc2ed9231563c78c5, 0x68f24e46cc839437
        .quad   0xdcd3664d77ad215c, 0x5bc0a52ebe3120dc
        .quad   0x8ba9ba74e87b7181, 0x90067c6fdc7f23b7
        .quad   0xf9cd51af7c5eccdc, 0x10798fa5c9b95aae
        .quad   0x07bc37d7c8686229, 0x4f6af303136e97d1
        .quad   0x8072a988869120aa, 0xe77b1daaa0688d7a
        .quad   0xd0d6334357173fab, 0x6a30511a06eea67b
        .quad   0xe9870026f05fefe5, 0x4cef8ee8e69e23b7
        .quad   0x571dce9311ef5774, 0x8e8b8a061ac5b618
        .quad   0xf1212821d772fd5d, 0xc814f0508259a43e
        .quad   0x44c2eea4c19c6aa8, 0x5d9c811a9cc62f73
        .quad   0xdb40b6bc45191967, 0x0ff42a14b8e9323d
        .quad   0x4f3a90c0cd89bb13, 0x79a65fb1761f1a88
        .quad   0x5b8df759d22e1e60, 0x160ca4925c51a688
        .quad   0x486bb4eff240420c, 0xe6c4fd6517870155
        .quad   0x773310158ebec1bf, 0xda0af6b16dbd5565
        .quad   0x14e0d781afe5eaea, 0x67e9a1233b48ec12
        .quad   0x800a4a00b0c0dd89, 0xdf84c070b91de420
        .quad   0x920c9814a53b9f42, 0xbe2dd011d7036431
        .quad   0xf7acd18247858136, 0x10c7d7e008e18811
        .quad   0x431dda9c24d015e5, 0xdb4b13cbca290602
        .quad   0xcf99189d376169c0, 0x37db67d3dfb03e9a
        .quad   0xb573e26a6f4eb788, 0xdb6fa8703c76c83d
        .quad   0x7086d5074db19868, 0xf4213bd241c385f8
        .quad   0x09c19bde9f5333eb, 0xdcde8f814fbceb58
        .quad   0x5b0959c24e4d5a88, 0xd7550c50040ff2d5
        .quad   0x3943c03aa30070bd, 0x62bc8106052b6ef1
        .quad   0xd90a07a3a2402c89, 0x03a6c479342467f3
        .quad   0x639d3a0e65ca3dff, 0xf304d124a741418c
        .quad   0xd567899bc89065e8, 0x9105d319abbc9b78
        .quad   0x6219bd5cc44b2424, 0xe906fddfd95185cf
        .quad   0xcc254689f98c4c48, 0xd4313b13f64ac023
        .quad   0x713e7cdbe458dbca, 0x9d4382d5b12c7109
        .quad   0x299f0302c07c6928, 0xb5833cad524d88f2
        .quad   0xf17f85b1bfbc9ced, 0x74cb70a0b7313fd0
        .quad   0x655d445e68b58058, 0x29cf3a44fae11ee5
        .quad   0xb01e252e03f258c2, 0xda3fc6113c1d2b8d
        .quad   0xab9262642b4fcd50, 0x7be8847a8989eb98
        .quad   0xffca42046a2d9b29, 0x9590a33d4e5429e7
        .quad   0x53189c891c7edfc2, 0x0bfa40eb56017040
        .quad   0xdb165068102bf7d3, 0xe8630a35cbf96582
        .quad   0x23b2daad420593df, 0x3c3104d966c7b668
        .quad   0x5afc5d8c95efc7f9, 0x89302d61d1a0ccd0
        .quad   0xac0aaa2832eb3b86, 0xb9ba56d38efb1496
        .quad   0x258275066d967a55, 0x1a0fd11f820684df
        .quad   0x12dcd2e3fc73b7ab, 0xcd98e7d1bff1aa44
        .quad   0x9018a2fcffb4f17b, 0x32cb0069763e0858
        .quad   0x3456b947dc5dc89f, 0xf6e490ce906554bf
        .quad   0xa17befc18b5ff114, 0x7c99f6ac27dcb1b7
        .quad   0xf53a20f39717fe7f, 0x75c973ec5e04f107
        .quad   0x045313773755795b, 0x981cf6adcb977fef
        .quad   0xa301122f519d8721, 0x376226a790abf9ef
        .quad   0x0bdd2120e5def6cd, 0xacac4db88ef23774
        .quad   0x7d47dde626bf12e3, 0xc6e1b82d17037911
        .quad   0x4b3f0ed7992988e8, 0xb30ac27a193605dd
        .quad   0xb2238e0a5a30053c, 0xc034fcd27460cbaa
        .quad   0xb5edd1f3003aba56, 0xf463725ec0f1ad07
        .quad   0xb0f6cdba9a1e9b3b, 0x7f15892b200aab87
        .quad   0x181c4b3f938216eb, 0xa0dc1b9a3b52eb5d
        .quad   0x01dcf070ebf61e6c, 0x3e82568f85e53ce3
        .quad   0x1217df56ea5977e7, 0x4b6e8a2dfdc9811c
        .quad   0x224f8e49931e2c6a, 0x4e111bf31f4df1eb
        .quad   0x4dbb649f891da353, 0x94589e96a0ede706
        .quad   0x0a9e5dc7f294fa95, 0xa91285759a02ad0e
        .quad   0x197c806b4a2fdb4d, 0xdcb1a986e5755c0c
        .quad   0x9461beeddd194f92, 0x04fb4b95600f1756
        .quad   0x9f14505eb0f59ae0, 0xd184d985818b9c06
        .quad   0xe250126df2683f51, 0x6493bdd86aeac785
        .quad   0x1930ed9754459992, 0x28afa3753b9b0c1a
        .quad   0x9c03f8cdb98d77af, 0xfc57031c2ce73955
        .quad   0xb7c38d9c16017191, 0x35d3e108a11f244c
        .quad   0x0c85c809411d6c35, 0x9c2eb3bd2d4d3e46
        .quad   0x9554a95416c2e365, 0x2f300821c958cf4f
        .quad   0x5b953d6f6d9bcb7e, 0x4b5ba0ed7d079061
        .quad   0xecaf51c8b2fe43f9, 0x33f90a30fc4baa2b
        .quad   0x125c4848b126e17d, 0x479609615eb65627
        .quad   0xe14678aeac336efe, 0x67a51b9b0d3591f8
        .quad   0x2cd40e18273d76ed, 0x81ffec7e52518c1d
        .quad   0xa0974dfcaaa31b8c, 0x78ad6d63670743fd
        .quad   0x4a201df520b1cdc0, 0xa0a945f41043ef68
        .quad   0x0f038a37d0e8c092, 0xa68e0dd1edfe756f
        .quad   0x088394e54c503768, 0xaa047ed895b40c8b
        .quad   0xa18e1fd408e13679, 0xb6d6eaebeda2122f
        .quad   0xff4da14cafed006e, 0x39621e6508928eb1
        .quad   0x204ac1daf6db7673, 0x06c788027ed72878
        .quad   0xc0ece6ffc97a3dea, 0x28d624c7f0e5c8ae
        .quad   0x740dddad15b222a9, 0x6df734a438ec6a08
        .quad   0xbfd97e8a1c571043, 0x8fda3d15bfefc166
        .quad   0xe6fbe65a5e88ca8b, 0x1647bdb4753e1505
        .quad   0x63624a8eef9cef4d, 0x6024572aee4ec032
        .quad   0xbdcabcd1b2a7f1ad, 0x4df3db4014f26124
        .quad   0xfbbb959f2c52ab31, 0x3cd052a935e80aae
        .quad   0xb54b05df8c1f914c, 0xa513cbdb2138abd6
        .quad   0x5a2014635107aa8b, 0xbf62a8ec74c9cd98
        .quad   0x7622a235b6fe440c, 0xa6277fd1a34beaab
        .quad   0x419e55dadc1e2711, 0xf2a6279107ba98d5
        .quad   0x0a60f8a42627d89d, 0xc13c373411a5a61f
        .quad   0x61bb966a9fc96d3d, 0xfda0244eb733b200
        .quad   0x03b97d050c898f89, 0xbfe786621ac8882a
        .quad   0xf66c051a78a029f2, 0x1106ff5fa13d08d9
        .quad   0x8a7dc710cd516cb1, 0xd38135e9f49511c2
        .quad   0xf6aac3bbd7bbcc28, 0xa1eabcb00a180f5d
        .quad   0x6e04202ae2d77db3, 0xf9a2829eeae5e67c
        .quad   0xe0001666e12f98a7, 0xac6135a087f1de70
        .quad   0x3091743f5485dd89, 0x8007d340fd5de701
        .quad   0x564296ffe1426a5c, 0xf6249b6fb4c1c42e
        .quad   0xcda8e35af8fa6f68, 0x54e19b4640b2dd09
        .quad   0xf8c8c4de15ab097d, 0xd96e2da0665e4594
        .quad   0xfcf8c2d1489dd0fd, 0x4a5aae140d9f1153
        .quad   0x9f4406629937fa66, 0xfe3b175bff3fa817
        .quad   0x5a0ce366327b209e, 0x2b864371ca2582ff
        .quad   0xb70666a1ed528497, 0x705d6c17deaa4cd3
        .quad   0x320a25abea28974e, 0x180cd7ac4923966b
        .quad   0x72e92d263b9c0df4, 0x1f2c480f438e77b7
        .quad   0x058165f0c4d70e94, 0x510c0ba2ab288bd4
        .quad   0x1dc0c1f5450261d5, 0x10d2217d2d3da1f4
        .quad   0x1b4e721d23ffed74, 0xe0049ca53a2b0b2f
        .quad   0x1698ad42ef4c914c, 0x5c5ec1f13f41f861
        .quad   0x02e57cc99bc6dd61, 0x1b289cb471823aae
        .quad   0xa4d114dc25f9be99, 0x510c92b8085a575b
        .quad   0xdd5829cca0558418, 0xfcef4842f653738c
        .quad   0x72d75bd3c5cd343a, 0xaacef7b0482a527e
        .quad   0x0fad14d93adbbb95, 0x9fa50dd67717d126
        .quad   0x425c03413c8474a2, 0xa090523693e26cee
        .quad   0x7ee18f8199d722ec, 0x8a9d96799f7201f8
        .quad   0x86ae516c2b3a079c, 0x6ba6fba3d9f2b2a1
        .quad   0x35c6337c086878b4, 0xbcfe51d77f2eb5cf
        .quad   0x4a5d616b660737fd, 0x90b8f7a876eea0f7
        .quad   0x2f7b7e43e1d2edad, 0x9138f71fcdb7e973
        .quad   0xae5feba5d909e464, 0x0560ead514d2d82f
        .quad   0x2c1eb5737eddef4a, 0x37f6cdba9df74803
        .quad   0x340699141e60064c, 0xfe816f2389106702
        .quad   0x21437965f7403052, 0x8c2094ab7c6e4200
        .quad   0xcfdd76bab6bfce3d, 0xc6df13dea109899b
        .quad   0x87d9f57a4546af1f, 0xe1e64008ea2ad96f
        .quad   0xb3f3ad9ccc527ecb, 0x82a0c332afb89bc1
        .quad   0x399bee7da21e53ee, 0x2a38460e34634a94
        .quad   0xe96ad725bd5ad46d, 0xf1a2cc51a6a149ff
        .quad   0xd0adbf93a315ef24, 0x71a38a204657184d
        .quad   0x245fc029f63e427d, 0xed35375836dbe48f
        .quad   0xc6d7b3faa0bf8c76, 0x31b599fe646a1a87
        .quad   0xfca0a6eb33611f3f, 0x5b2f1c8944ba1978
        .quad   0x85e5b90f28bb7497, 0x32a1762fac98a9db
        .quad   0xcad3c3df113b43d2, 0x45fb1f81c47e2dbd
// constants
        .quad   0x0000000000000000, 0x0000000000000000
        .quad   0x1010101010101010, 0x1010101010101010
        .quad   0x2020202020202020, 0x2020202020202020
        .quad   0x3030303030303030, 0x3030303030303030
        .quad   0x4040404040404040, 0x4040404040404040
        .quad   0x5050505050505050, 0x5050505050505050
        .quad   0x6060606060606060, 0x6060606060606060
        .quad   0x7070707070707070, 0x7070707070707070
        .quad   0x7070707070707070, 0x7070707070707070
        .quad   0x7070707070707070, 0x7070707070707070
        .quad   0x0d0905010c080400, 0x0f0b07030e0a0602
        .quad   0x0d0905010c080400, 0x0f0b07030e0a0602
        .quad   0xffffffff00000000, 0x00000000ffffffff
        .quad   0x0000000000000001, 0x0000000000000000
        .quad   0x0000000000000000, 0x0000000000000000
