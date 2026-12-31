// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Montgomery-Jacobian form scalar multiplication for the SM2 generator
// Input scalar[4]; output res[12]
//
// extern void sm2_montjscalarmulbase
//   (uint64_t res[static 12],const uint64_t scalar[static 4]);
//
// Given a scalar n, returns a representation of n * G where G is the
// standard generator of the GM/T 0003-2012 curve SM2. The output is in
// Jacobian form with its coordinates in the Montgomery domain: if priming
// indicates Montgomery form, i.e. x' = (2^256 * x) mod p_sm2, the triple
// (x',y',z') represents the affine point (x/z^2,y/z^3) when z' is nonzero
// or the point at infinity (group identity) if z' = 0. If the result is
// the point at infinity (the scalar is a multiple of n_sm2) then the
// output has z coordinate zero. Any 256-bit scalar can be used.
//
// The method is a signed comb with four tables and eight columns, with
// all 32 table lookups done at once by byte-plane selections:
//
//  - The scalar is reduced to k = n mod n_sm2 (one conditional
//    subtraction). If k is even it is replaced by K = n_sm2 - k and the
//    result is negated at the end, else K = k, so K is odd and
//    1 <= K <= n_sm2.
//
//  - With B = (K - 1) / 2 + 2^255, K = sum_i (2 * B_i - 1) * 2^i over the
//    256 bits B_i (i = 0..255), a representation with all digits +1 or -1.
//    Bit i = 64 * s + 8 * u + j is tooth u (0..7) of column j (0..7) in
//    table s (0..3).
//
//  - Column j contributes 2^j * (T_0 + T_1 + T_2 + T_3) * G where, with
//    b_u the tooth bits, T_s = sum_u (2 * b_u - 1) * 2^(64*s+8*u).
//    Flipping all the bits negates T_s, so table s holds only the 128
//    points with b_7 = 1: entry e (bits e_0..e_6) of table s is the point
//    (2^(64*s+56) + sum_{u<7} (2 * e_u - 1) * 2^(64*s+8*u)) * G.
//    Each entry is stored as the Montgomery forms of x/2 and y/2, the
//    latter plus H (a raw residue) where 2 * H = 2^256 - 1 mod p_sm2, so
//    that the negated point is the bitwise complement of the y part.
//
//  - The columns are accumulated by Horner's rule from the top: with A_j
//    and B_j the sums of the points looked up for column j in tables 0
//    and 1 and in tables 2 and 3, R_8 = 0 and R_j = 2 * R_(j+1) + A_j +
//    B_j, so that R_0 = K * G. The state after column j is the pair
//    U_j = R_(j+1) + A_j, V_j = R_(j+1) + B_j, and column j - 1 computes
//    U_j + V_j = R_j and adds A_(j-1) and B_(j-1) to it. All five
//    additions of a column share one denominator, and the state is two
//    points over the common Jacobian z coordinate W. In fact the state
//    holds -U_j and -V_j: column 7 negates its sums, the lower 7 columns
//    are looked up negated, and the final addition computes
//    -((-U_0) + (-V_0)) = R_0.
//
// No addition before the last is exceptional: the multipliers of G being
// added are signed-digit numbers in disjoint 8-bit blocks with odd lowest
// digits, so they are nonzero and distinct, and too small to be congruent
// mod n_sm2. The final addition gives the point at infinity exactly when
// K = n_sm2, i.e. n is a multiple of n_sm2, and then z = 0.
//
// The column computations are those of the ARM p384_jscalarmulbase_alt
// (the same sequences of field operations, which are generic field
// programs, here on p_sm2 in the Montgomery domain, in an order scheduled
// for x86). Every field operation is a call of a local routine: copies of
// bignum_montmul_sm2, bignum_montsqr_sm2, bignum_add_sm2,
// bignum_sub_sm2 and bignum_half_sm2, and a negated addition without
// the final reduction; a dot product a * b + c * d is two
// multiplications (or squarings) and an addition. The 32 lookups are
// done first:
// the table is stored as byte planes (byte b of the 128 entries of a table
// in 128 consecutive bytes), so one AVX2 pass of shuffles (vpshufb) over a
// table selects, for each of the 32 byte positions, the bytes of the 8
// entries needed from it, and a byte transposition gives the entries. All
// table lookups read the whole table, and the code has no data-dependent
// branches or memory addresses.
//
// This version uses the BMI2 and ADX instruction set extensions (MULX,
// ADCX and ADOX), like bignum_montmul_sm2, and AVX2 for the table lookups.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar
// Microsoft x64 ABI:   RCX = res, RDX = scalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(sm2_montjscalarmulbase)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(sm2_montjscalarmulbase)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(sm2_montjscalarmulbase)
        .text
        .balign 64

// The stack frame of the main code: the result pointer, the flip mask, the
// recoded scalar B, the indices and negation masks of the lookups (16 bytes
// per table, byte j for column j), the state (xU, yU, xV, yV, W) and the 32
// looked-up entries, entry (j,s) of column j and table s at BUF + 512 * s
// + 64 * j (x, then y at +32). The offsets are written as numerals since the
// AWS-LC FIPS delocator rejects nested expressions.
#define RES 0
#define FLIPM 8
#define BW 16
#define CTL 64
#define NEGM 128
#define STATE 192
#define BUF 352

#define NSPACE 2408

// Offsets of the constants that follow the 32768 table bytes in the
// read-only object sm2_montjscalarmulbase_table

#define KOFF 32768
#define C70OFF 32896
#define SHUFOFF 32928
#define H2OFF 32960

S2N_BN_SYMBOL(sm2_montjscalarmulbase):
        CFI_START
        _CET_ENDBR

// The Windows version literally calls the standard ABI version, saving the
// callee-saved registers %xmm6-xmm15 (the lookups use %ymm0-ymm15). This
// simplifies the proofs since subroutine offsets are fixed.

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
        CFI_CALL(Lsm2_montjscalarmulbase_standard)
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

S2N_BN_SIZE_DIRECTIVE(sm2_montjscalarmulbase)

// The standard ABI code starts at 4 mod 64, as without this entry, so
// that the code below is the same (and equally aligned) in both cases.

        .balign 64, 0x90
        .skip   4, 0x90

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmulbase_standard)
Lsm2_montjscalarmulbase_standard:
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

// Load the scalar and reduce it mod n_sm2 by one conditional subtraction
// (any 256-bit number is below 2 * n_sm2): k = n - n_sm2 unless that
// borrows

        movq    0(%rsi), %r8
        movq    8(%rsi), %r9
        movq    16(%rsi), %r10
        movq    24(%rsi), %r11
        movq    %r8, %rbx
        movq    %r9, %rcx
        movq    %r10, %rdx
        movq    %r11, %rbp
        movq    $0x53bbf40939d54123, %rax
        subq    %rax, %rbx
        movq    $0x7203df6b21c6052b, %rax
        sbbq    %rax, %rcx
        sbbq    $-1, %rdx
        movq    $0xfffffffeffffffff, %rax
        sbbq    %rax, %rbp
        cmovncq %rbx, %r8
        cmovncq %rcx, %r9
        cmovncq %rdx, %r10
        cmovncq %rbp, %r11

// If k is even, replace it by K = n_sm2 - k (flip = 1), else K = k; the
// mask -flip is saved for the final negation

        movq    $0x53bbf40939d54123, %rbx
        subq    %r8, %rbx
        movq    $0x7203df6b21c6052b, %rcx
        sbbq    %r9, %rcx
        movq    $-1, %rdx
        sbbq    %r10, %rdx
        movq    $0xfffffffeffffffff, %rbp
        sbbq    %r11, %rbp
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

// B = K DIV 2 + 2^255

        shrdq   $1, %r9, %r8
        shrdq   $1, %r10, %r9
        shrdq   $1, %r11, %r10
        shrq    $1, %r11
        bts     $63, %r11
        movq    %r8, 16(%rsp)
        movq    %r9, 24(%rsp)
        movq    %r10, 32(%rsp)
        movq    %r11, 40(%rsp)

// The indices and negation masks of the 32 lookups

        leaq    CTL(%rsp), %rdi
        leaq    BW(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmulbase_digits)

// The 32 lookups, 8 from each table

        leaq    S2N_BN_SYMBOL(sm2_montjscalarmulbase_table)(%rip), %r15
        leaq    352(%rsp), %rdi
        leaq    0(%r15), %rsi
        leaq    64(%rsp), %rdx
        leaq    128(%rsp), %rcx
        leaq    KOFF(%r15), %r8
        CFI_CALL(Lsm2_montjscalarmulbase_lookup)
        leaq    864(%rsp), %rdi
        leaq    4096(%r15), %rsi
        leaq    80(%rsp), %rdx
        leaq    144(%rsp), %rcx
        leaq    KOFF(%r15), %r8
        CFI_CALL(Lsm2_montjscalarmulbase_lookup)
        leaq    1376(%rsp), %rdi
        leaq    8192(%r15), %rsi
        leaq    96(%rsp), %rdx
        leaq    160(%rsp), %rcx
        leaq    KOFF(%r15), %r8
        CFI_CALL(Lsm2_montjscalarmulbase_lookup)
        leaq    1888(%rsp), %rdi
        leaq    12288(%r15), %rsi
        leaq    112(%rsp), %rdx
        leaq    176(%rsp), %rcx
        leaq    KOFF(%r15), %r8
        CFI_CALL(Lsm2_montjscalarmulbase_lookup)

// Column 7, then columns 6, 5, ..., 0

        leaq    STATE(%rsp), %rdi
        leaq    800(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_begin)
        leaq    STATE(%rsp), %rdi
        leaq    736(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_column)
        leaq    STATE(%rsp), %rdi
        leaq    672(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_column)
        leaq    STATE(%rsp), %rdi
        leaq    608(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_column)
        leaq    STATE(%rsp), %rdi
        leaq    544(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_column)
        leaq    STATE(%rsp), %rdi
        leaq    480(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_column)
        leaq    STATE(%rsp), %rdi
        leaq    416(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_column)
        leaq    STATE(%rsp), %rdi
        leaq    352(%rsp), %rsi
        leaq    H2OFF(%r15), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_column)

// The final addition, written to the output

        movq    RES(%rsp), %rdi
        leaq    STATE(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmulbase_last)

// Negate y (p_sm2 - y) if flip = 1 and y is nonzero

        movq    RES(%rsp), %rdi
        movq    32(%rdi), %rax
        movq    40(%rdi), %rcx
        movq    48(%rdi), %rdx
        movq    56(%rdi), %r8
        movq    %rax, %r11
        orq     %rcx, %r11
        orq     %rdx, %r11
        orq     %r8, %r11
        negq    %r11
        sbbq    %r11, %r11
        andq    FLIPM(%rsp), %r11
        movq    $-1, %rbx
        movq    $0xffffffff00000000, %rbp
        movq    $-1, %r12
        movq    $0xfffffffeffffffff, %r13
        subq    %rax, %rbx
        sbbq    %rcx, %rbp
        sbbq    %rdx, %r12
        sbbq    %r8, %r13
        testq   %r11, %r11
        cmovnzq %rbx, %rax
        cmovnzq %rbp, %rcx
        cmovnzq %r12, %rdx
        cmovnzq %r13, %r8
        movq    %rax, 32(%rdi)
        movq    %rcx, 40(%rdi)
        movq    %rdx, 48(%rdi)
        movq    %r8, 56(%rdi)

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
S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmulbase_standard)
#else
S2N_BN_SIZE_DIRECTIVE(sm2_montjscalarmulbase)
#endif

// ****************************************************************************
// Local routine: the indices and negation masks of the 32 lookups.
// Arguments: %rdi = output (16 bytes per table s at %rdi + 16 * s, byte j
// the entry index for column j; the masks at %rdi + 64 + 16 * s, 0xff to
// negate), %rsi = B (4 words). The tooth bits of column j in table s are
// bits 64 * s + 8 * u + j of B (u = 0..7); with w the 8 tooth bits and
// t = bit 7 of w the index is w AND 127 if t = 1 else 127 - (w AND 127),
// and the entry is negated iff t = 1 for j < 7 and iff t = 0 for j = 7.
// The loop over j shifts B right by one bit per column, so the tooth bits
// are always tested at bits 64 * s + 8 * u. The 8 vectors are kept in
// %xmm0-xmm7: each step shifts a vector right by one byte and puts the new
// byte at the top; after 8 steps a shift by 8 more bytes puts the byte of
// column j at byte j (bytes 8..15 zero).
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmulbase_digits)

Lsm2_montjscalarmulbase_digits:
        CFI_START
        movq    0(%rsi), %r8
        movq    8(%rsi), %r9
        movq    16(%rsi), %r10
        movq    24(%rsi), %r11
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
Lsm2_montjscalarmulbase_digits_loop:
        xorl    %ecx, %ecx
        btq     $56, %r8
        adcl    %ecx, %ecx
        btq     $48, %r8
        adcl    %ecx, %ecx
        btq     $40, %r8
        adcl    %ecx, %ecx
        btq     $32, %r8
        adcl    %ecx, %ecx
        btq     $24, %r8
        adcl    %ecx, %ecx
        btq     $16, %r8
        adcl    %ecx, %ecx
        btq     $8, %r8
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
        btq     $56, %r9
        adcl    %ecx, %ecx
        btq     $48, %r9
        adcl    %ecx, %ecx
        btq     $40, %r9
        adcl    %ecx, %ecx
        btq     $32, %r9
        adcl    %ecx, %ecx
        btq     $24, %r9
        adcl    %ecx, %ecx
        btq     $16, %r9
        adcl    %ecx, %ecx
        btq     $8, %r9
        adcl    %ecx, %ecx
        btq     $0, %r9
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
        btq     $56, %r10
        adcl    %ecx, %ecx
        btq     $48, %r10
        adcl    %ecx, %ecx
        btq     $40, %r10
        adcl    %ecx, %ecx
        btq     $32, %r10
        adcl    %ecx, %ecx
        btq     $24, %r10
        adcl    %ecx, %ecx
        btq     $16, %r10
        adcl    %ecx, %ecx
        btq     $8, %r10
        adcl    %ecx, %ecx
        btq     $0, %r10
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
        btq     $56, %r11
        adcl    %ecx, %ecx
        btq     $48, %r11
        adcl    %ecx, %ecx
        btq     $40, %r11
        adcl    %ecx, %ecx
        btq     $32, %r11
        adcl    %ecx, %ecx
        btq     $24, %r11
        adcl    %ecx, %ecx
        btq     $16, %r11
        adcl    %ecx, %ecx
        btq     $8, %r11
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
        shrq    $1, %r11
        addq    $1, %rsi
        cmpq    $8, %rsi
        jne     Lsm2_montjscalarmulbase_digits_loop
        movq    $0xff00000000000000, %rax
        vpinsrq $0, %rax, %xmm9, %xmm8
        vpsrldq $8, %xmm0, %xmm0
        vmovdqu %xmm0, 0(%rdi)
        vpsrldq $8, %xmm1, %xmm1
        vmovdqu %xmm1, 16(%rdi)
        vpsrldq $8, %xmm2, %xmm2
        vmovdqu %xmm2, 32(%rdi)
        vpsrldq $8, %xmm3, %xmm3
        vmovdqu %xmm3, 48(%rdi)
        vpsrldq $8, %xmm4, %xmm4
        vpxor   %xmm8, %xmm4, %xmm4
        vmovdqu %xmm4, 64(%rdi)
        vpsrldq $8, %xmm5, %xmm5
        vpxor   %xmm8, %xmm5, %xmm5
        vmovdqu %xmm5, 80(%rdi)
        vpsrldq $8, %xmm6, %xmm6
        vpxor   %xmm8, %xmm6, %xmm6
        vmovdqu %xmm6, 96(%rdi)
        vpsrldq $8, %xmm7, %xmm7
        vpxor   %xmm8, %xmm7, %xmm7
        vmovdqu %xmm7, 112(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmulbase_digits)

// ****************************************************************************
// Local routine: the 8 lookups of one table. Arguments: %rdi = output
// (entry j at %rdi + 64 * j, x then y at + 32), %rsi = the x byte planes
// of the table (plane b, byte b of the 128 entries, at %rsi + 128 * b,
// b = 0..31; the y planes follow at + 16384), %rdx = the 16 index bytes,
// %rcx = the 16 negation mask bytes, %r8 = the constants KOFF.. of the
// table object. One pass over the 64 planes selects, in each of the 16
// byte lanes, the byte of the entry of that lane's index: the plane is
// taken as 8 groups of 16 bytes, vpshufb with the control (idx XOR 16 g)
// + 0x70 picks byte idx - 16 g of group g if idx lies in it and gives 0
// otherwise, and the 8 results are combined by XOR. The y bytes are
// complemented under the mask. The selected bytes (32 per plane, x and
// y) are stored in a frame of 32 rows, and transposed in 2 blocks of 16
// planes by the local routine transpose (only lanes 0..7 are used).
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmulbase_lookup)

Lsm2_montjscalarmulbase_lookup:
        CFI_START
        CFI_DEC_RSP(1032)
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
        movl    $32, %ecx
Lsm2_montjscalarmulbase_lookup_loop:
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
        vmovdqu 16384(%rsi), %ymm2
        vpshufb %ymm8, %ymm2, %ymm2
        vmovdqu 16416(%rsi), %ymm4
        vpshufb %ymm9, %ymm4, %ymm4
        vpxor   %ymm4, %ymm2, %ymm2
        vmovdqu 16448(%rsi), %ymm4
        vpshufb %ymm10, %ymm4, %ymm4
        vpxor   %ymm4, %ymm2, %ymm2
        vmovdqu 16480(%rsi), %ymm4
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
        jnz     Lsm2_montjscalarmulbase_lookup_loop
        leaq    160(%r8), %rdx
        leaq    0(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmulbase_transpose)
        addq    $16, %rdi
        leaq    512(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmulbase_transpose)
        vzeroupper
        CFI_INC_RSP(1032)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmulbase_lookup)

// ****************************************************************************
// Local routine: byte transposition of 16 rows of 32 bytes. Arguments:
// %rsi = the rows (row r at %rsi + 32 * r), %rdi = the output, %rdx = the
// byte shuffle SHUF3. For w = 0..7 the 16 bytes w of the low halves of
// rows 0..15 are stored at %rdi + 64 * w and those of the high halves at
// %rdi + 64 * w + 32. In each half: 4 x 4 dword transposes of each group
// of four rows, a fixed byte shuffle within each dword quadruple, and
// 4 x 4 dword transposes again. Only the vector registers %ymm0-ymm5 and
// %ymm15 are modified (and the frame).
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmulbase_transpose)

Lsm2_montjscalarmulbase_transpose:
        CFI_START
        CFI_DEC_RSP(264)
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
        vmovdqu %ymm0, 64(%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 96(%rsp)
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
        vmovdqu %ymm0, 128(%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 160(%rsp)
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
        vmovdqu %ymm0, 192(%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 224(%rsp)
        vmovdqu 0(%rsp), %ymm0
        vmovdqu 64(%rsp), %ymm1
        vmovdqu 128(%rsp), %ymm2
        vmovdqu 192(%rsp), %ymm3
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
        vextracti128 $1, %ymm0, 32(%rdi)
        vmovdqu %xmm1, 64(%rdi)
        vextracti128 $1, %ymm1, 96(%rdi)
        vmovdqu %xmm2, 128(%rdi)
        vextracti128 $1, %ymm2, 160(%rdi)
        vmovdqu %xmm3, 192(%rdi)
        vextracti128 $1, %ymm3, 224(%rdi)
        vmovdqu 32(%rsp), %ymm0
        vmovdqu 96(%rsp), %ymm1
        vmovdqu 160(%rsp), %ymm2
        vmovdqu 224(%rsp), %ymm3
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
        vextracti128 $1, %ymm0, 288(%rdi)
        vmovdqu %xmm1, 320(%rdi)
        vextracti128 $1, %ymm1, 352(%rdi)
        vmovdqu %xmm2, 384(%rdi)
        vextracti128 $1, %ymm2, 416(%rdi)
        vmovdqu %xmm3, 448(%rdi)
        vextracti128 $1, %ymm3, 480(%rdi)
        CFI_INC_RSP(264)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmulbase_transpose)

// ****************************************************************************
// Local routine: column 7 (ARM's p384_comb_begin0 and p384_comb_begin1,
// as generic field programs). Arguments: %rdi = the state (xU, yU, xV,
// yV, W, 32 bytes each), %rsi = the four entries of column 7 (x_s at
// %rsi + 512 * s, y_s at + 32), %rdx = h2 = (2^256 - 1) MOD p.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmulbase_begin)

Lsm2_montjscalarmulbase_begin:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_DEC_RSP(384)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
// lB = sub x1 x0
        leaq    0(%rsp), %rdi
        leaq    512(%rbp), %rsi
        leaq    0(%rbp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// LA = sub x3 x2
        leaq    32(%rsp), %rdi
        leaq    1536(%rbp), %rsi
        leaq    1024(%rbp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// X01_ = add x0 x1
        leaq    64(%rsp), %rdi
        leaq    0(%rbp), %rsi
        leaq    512(%rbp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
// X23_ = add x2 x3
        leaq    96(%rsp), %rdi
        leaq    1024(%rbp), %rsi
        leaq    1536(%rbp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
// dd6 = sub v1 v0
        leaq    128(%rsp), %rdi
        leaq    544(%rbp), %rsi
        leaq    32(%rbp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// W = mul LA dd0
        leaq    128(%rbx), %rdi
        leaq    32(%rsp), %rsi
        leaq    0(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// mA = mul LA dd6
        leaq    160(%rsp), %rdi
        leaq    32(%rsp), %rsi
        leaq    128(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// W2_ = mul W dd1
        leaq    32(%rsp), %rdi
        leaq    128(%rbx), %rsi
        leaq    128(%rbx), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// mA2 = mul mA dd7
        leaq    128(%rsp), %rdi
        leaq    160(%rsp), %rsi
        leaq    160(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// W3_ = mul W dd2
        leaq    192(%rsp), %rdi
        leaq    128(%rbx), %rsi
        leaq    32(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// tA = mul X01_ dd3
        leaq    224(%rsp), %rdi
        leaq    64(%rsp), %rsi
        leaq    32(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// tB = mul X23_ dd4
        leaq    64(%rsp), %rdi
        leaq    96(%rsp), %rsi
        leaq    32(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// eB = sub v3 v2
        leaq    32(%rsp), %rdi
        leaq    1568(%rbp), %rsi
        leaq    1056(%rbp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// sA0 = add v0 v1
        leaq    96(%rsp), %rdi
        leaq    32(%rbp), %rsi
        leaq    544(%rbp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
// sB0 = add v2 v3
        leaq    256(%rsp), %rdi
        leaq    1056(%rbp), %rsi
        leaq    1568(%rbp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
// xA0 = sub mA2 tA
        leaq    288(%rsp), %rdi
        leaq    128(%rsp), %rsi
        leaq    224(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// mB = mul lB eB
        leaq    128(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    32(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// xU = sub xA0 tA
        leaq    0(%rbx), %rdi
        leaq    288(%rsp), %rsi
        leaq    224(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// sA = sub sA0 h2
        leaq    0(%rsp), %rdi
        leaq    96(%rsp), %rsi
        movq    %r12, %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// sB = sub sB0 h2
        leaq    32(%rsp), %rdi
        leaq    256(%rsp), %rsi
        movq    %r12, %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// xAt = sub xU tA
        leaq    96(%rsp), %rdi
        leaq    0(%rbx), %rsi
        leaq    224(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// yU = dot sA W3_ mA xAt
        leaq    320(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    192(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
        leaq    352(%rsp), %rdi
        leaq    160(%rsp), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
        leaq    32(%rbx), %rdi
        leaq    320(%rsp), %rsi
        leaq    352(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
// mB2 = sqr mB
        leaq    0(%rsp), %rdi
        leaq    128(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmulbase_sqr)
// xB0 = sub mB2 tB
        leaq    96(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    64(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// xV = sub xB0 tB
        leaq    64(%rbx), %rdi
        leaq    96(%rsp), %rsi
        leaq    64(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// xBt = sub xV tB
        leaq    0(%rsp), %rdi
        leaq    64(%rbx), %rsi
        leaq    64(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// yV = dot sB W3_ mB xBt
        leaq    320(%rsp), %rdi
        leaq    32(%rsp), %rsi
        leaq    192(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
        leaq    352(%rsp), %rdi
        leaq    128(%rsp), %rsi
        leaq    0(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
        leaq    96(%rbx), %rdi
        leaq    320(%rsp), %rsi
        leaq    352(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
        CFI_INC_RSP(384)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmulbase_begin)

// ****************************************************************************
// Local routine: one column (ARM's p384_comb_stage0 and p384_comb_stage1),
// updating the state. Arguments: %rdi = the state (xU, yU, xV, yV, W),
// %rsi = the four entries of the column, %rdx = h2.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmulbase_column)

Lsm2_montjscalarmulbase_column:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_DEC_RSP(576)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
// eA = sub v1 v0
        leaq    0(%rsp), %rdi
        leaq    544(%rbp), %rsi
        leaq    32(%rbp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// eB = sub v3 v2
        leaq    32(%rsp), %rdi
        leaq    1568(%rbp), %rsi
        leaq    1056(%rbp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// sA0 = add v0 v1
        leaq    64(%rsp), %rdi
        leaq    32(%rbp), %rsi
        leaq    544(%rbp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
// sB0 = add v2 v3
        leaq    96(%rsp), %rdi
        leaq    1056(%rbp), %rsi
        leaq    1568(%rbp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
// d0 = sub x1 x0
        leaq    128(%rsp), %rdi
        leaq    512(%rbp), %rsi
        leaq    0(%rbp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// d1 = sub x3 x2
        leaq    160(%rsp), %rdi
        leaq    1536(%rbp), %rsi
        leaq    1024(%rbp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// d = sub xV xU
        leaq    192(%rsp), %rdi
        leaq    64(%rbx), %rsi
        leaq    0(%rbx), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// ee = sub yV yU
        leaq    224(%rsp), %rdi
        leaq    96(%rbx), %rsi
        leaq    32(%rbx), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// sU = add xU xV
        leaq    256(%rsp), %rdi
        leaq    0(%rbx), %rsi
        leaq    64(%rbx), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
// x01 = add x0 x1
        leaq    288(%rsp), %rdi
        leaq    0(%rbp), %rsi
        leaq    512(%rbp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
// x23 = add x2 x3
        leaq    320(%rsp), %rdi
        leaq    1024(%rbp), %rsi
        leaq    1536(%rbp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
// sY = add yU yV
        leaq    352(%rsp), %rdi
        leaq    32(%rbx), %rsi
        leaq    96(%rbx), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
// g = mul d0 d1
        leaq    384(%rsp), %rdi
        leaq    128(%rsp), %rsi
        leaq    160(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// Z = mul W d
        leaq    416(%rsp), %rdi
        leaq    128(%rbx), %rsi
        leaq    192(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// sA = sub sA0 h2
        leaq    448(%rsp), %rdi
        leaq    64(%rsp), %rsi
        movq    %r12, %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// sB = sub sB0 h2
        leaq    64(%rsp), %rdi
        leaq    96(%rsp), %rsi
        movq    %r12, %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// lA = mul d1 Z
        leaq    96(%rsp), %rdi
        leaq    160(%rsp), %rsi
        leaq    416(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// lB = mul d0 Z
        leaq    160(%rsp), %rdi
        leaq    128(%rsp), %rsi
        leaq    416(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// Q = mul d g
        leaq    128(%rsp), %rdi
        leaq    192(%rsp), %rsi
        leaq    384(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// mR = mul ee g
        leaq    192(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    384(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// mA = mul lA eA
        leaq    224(%rsp), %rdi
        leaq    96(%rsp), %rsi
        leaq    0(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// mB = mul lB eB
        leaq    0(%rsp), %rdi
        leaq    160(%rsp), %rsi
        leaq    32(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// W' = mul W Q
        leaq    32(%rsp), %rdi
        leaq    128(%rbx), %rsi
        leaq    128(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// Q2_ = sqr Q
        leaq    96(%rsp), %rdi
        leaq    128(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmulbase_sqr)
// f0 = half Q2_
        leaq    160(%rsp), %rdi
        leaq    96(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmulbase_half)
// W2_ = sqr W'
        leaq    96(%rsp), %rdi
        leaq    32(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmulbase_sqr)
// mA2 = sqr mA
        leaq    384(%rsp), %rdi
        leaq    224(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmulbase_sqr)
// f1 = mul Q f0
        leaq    416(%rsp), %rdi
        leaq    128(%rsp), %rsi
        leaq    160(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// tR1 = mul sU f0
        leaq    128(%rsp), %rdi
        leaq    256(%rsp), %rsi
        leaq    160(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// W3_ = mul W' W2_
        leaq    160(%rsp), %rdi
        leaq    32(%rsp), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// tA = mul x01 W2_
        leaq    256(%rsp), %rdi
        leaq    288(%rsp), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// tB = mul x23 W2_
        leaq    288(%rsp), %rdi
        leaq    320(%rsp), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// xA0 = sub mA2 tA
        leaq    96(%rsp), %rdi
        leaq    384(%rsp), %rsi
        leaq    256(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// xA = sub xA0 tA
        leaq    320(%rsp), %rdi
        leaq    96(%rsp), %rsi
        leaq    256(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// xAt = sub xA tA
        leaq    96(%rsp), %rdi
        leaq    320(%rsp), %rsi
        leaq    256(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// mB2 = sqr mB
        leaq    256(%rsp), %rdi
        leaq    0(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmulbase_sqr)
// yA = dot sA W3_ mA xAt
        leaq    512(%rsp), %rdi
        leaq    448(%rsp), %rsi
        leaq    160(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
        leaq    544(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
        leaq    384(%rsp), %rdi
        leaq    512(%rsp), %rsi
        leaq    544(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
// mR2 = sqr mR
        leaq    96(%rsp), %rdi
        leaq    192(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmulbase_sqr)
// xB0 = sub mB2 tB
        leaq    224(%rsp), %rdi
        leaq    256(%rsp), %rsi
        leaq    288(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// xR0 = sub mR2 tR1
        leaq    256(%rsp), %rdi
        leaq    96(%rsp), %rsi
        leaq    128(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// xB = sub xB0 tB
        leaq    96(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    288(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// xR = sub xR0 tR1
        leaq    224(%rsp), %rdi
        leaq    256(%rsp), %rsi
        leaq    128(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// xBt = sub xB tB
        leaq    256(%rsp), %rdi
        leaq    96(%rsp), %rsi
        leaq    288(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// xRt = sub xR tR1
        leaq    288(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    128(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// a = sub xA xR
        leaq    128(%rsp), %rdi
        leaq    320(%rsp), %rsi
        leaq    224(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// b = sub xB xR
        leaq    448(%rsp), %rdi
        leaq    96(%rsp), %rsi
        leaq    224(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// nAR = nadd xA xR
        leaq    480(%rsp), %rdi
        leaq    320(%rsp), %rsi
        leaq    224(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_nadd)
// nBR = nadd xB xR
        leaq    320(%rsp), %rdi
        leaq    96(%rsp), %rsi
        leaq    224(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_nadd)
// yB = dot sB W3_ mB xBt
        leaq    512(%rsp), %rdi
        leaq    64(%rsp), %rsi
        leaq    160(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
        leaq    544(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    256(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
        leaq    96(%rsp), %rdi
        leaq    512(%rsp), %rsi
        leaq    544(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
// yR = dot mR xRt f1 sY
        leaq    512(%rsp), %rdi
        leaq    192(%rsp), %rsi
        leaq    288(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
        leaq    544(%rsp), %rdi
        leaq    416(%rsp), %rsi
        leaq    352(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
        leaq    0(%rsp), %rdi
        leaq    512(%rsp), %rsi
        leaq    544(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
// PP = mul a b
        leaq    64(%rsp), %rdi
        leaq    128(%rsp), %rsi
        leaq    448(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// f1n = sqr PP
        leaq    160(%rsp), %rdi
        leaq    64(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmulbase_sqr)
// W' = mul W PP
        leaq    128(%rbx), %rdi
        leaq    32(%rsp), %rsi
        leaq    64(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// dA = sub yR yA
        leaq    32(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    384(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// dB = sub yR yB
        leaq    192(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// mU = mul dA b
        leaq    96(%rsp), %rdi
        leaq    32(%rsp), %rsi
        leaq    448(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// mV = mul dB a
        leaq    32(%rsp), %rdi
        leaq    192(%rsp), %rsi
        leaq    128(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// n1 = mul xR f1n
        leaq    128(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    160(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// P3 = mul PP f1n
        leaq    192(%rsp), %rdi
        leaq    64(%rsp), %rsi
        leaq    160(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// xU = dot nAR f1n mU mU
        leaq    512(%rsp), %rdi
        leaq    480(%rsp), %rsi
        leaq    160(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
        leaq    544(%rsp), %rdi
        leaq    96(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmulbase_sqr)
        leaq    0(%rbx), %rdi
        leaq    512(%rsp), %rsi
        leaq    544(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
// xV = dot nBR f1n mV mV
        leaq    512(%rsp), %rdi
        leaq    320(%rsp), %rsi
        leaq    160(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
        leaq    544(%rsp), %rdi
        leaq    32(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmulbase_sqr)
        leaq    64(%rbx), %rdi
        leaq    512(%rsp), %rsi
        leaq    544(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
// nUn = sub n1 xU
        leaq    64(%rsp), %rdi
        leaq    128(%rsp), %rsi
        leaq    0(%rbx), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// nVn = sub n1 xV
        leaq    160(%rsp), %rdi
        leaq    128(%rsp), %rsi
        leaq    64(%rbx), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// yU = dot yR P3 mU nUn
        leaq    512(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    192(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
        leaq    544(%rsp), %rdi
        leaq    96(%rsp), %rsi
        leaq    64(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
        leaq    32(%rbx), %rdi
        leaq    512(%rsp), %rsi
        leaq    544(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
// yV = dot yR P3 mV nVn
        leaq    512(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    192(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
        leaq    544(%rsp), %rdi
        leaq    32(%rsp), %rsi
        leaq    160(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
        leaq    96(%rbx), %rdi
        leaq    512(%rsp), %rsi
        leaq    544(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
        CFI_INC_RSP(576)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmulbase_column)

// ****************************************************************************
// Local routine: the final addition (ARM's p384_comb_last) of the two
// points of the state. Arguments: %rdi = the output (X, Y, Z), %rsi = the
// state.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmulbase_last)

Lsm2_montjscalarmulbase_last:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_DEC_RSP(296)
        movq    %rdi, %rbp
        movq    %rsi, %rbx
// d = sub xV xU
        leaq    0(%rsp), %rdi
        leaq    64(%rbx), %rsi
        leaq    0(%rbx), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// e = sub yV yU
        leaq    32(%rsp), %rdi
        leaq    96(%rbx), %rsi
        leaq    32(%rbx), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// sU = add xU xV
        leaq    64(%rsp), %rdi
        leaq    0(%rbx), %rsi
        leaq    64(%rbx), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
// sY = add yU yV
        leaq    96(%rsp), %rdi
        leaq    32(%rbx), %rsi
        leaq    96(%rbx), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
// q = sqr d
        leaq    128(%rsp), %rdi
        leaq    0(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmulbase_sqr)
// ZZ = mul W d
        leaq    64(%rbp), %rdi
        leaq    128(%rbx), %rsi
        leaq    0(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// e2 = sqr e
        leaq    160(%rsp), %rdi
        leaq    32(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmulbase_sqr)
// u = mul d sY
        leaq    192(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// c = half q
        leaq    0(%rsp), %rdi
        leaq    128(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmulbase_half)
// t1 = mul c sU
        leaq    96(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    64(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// oo = mul u c
        leaq    64(%rsp), %rdi
        leaq    192(%rsp), %rsi
        leaq    0(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// X0_ = sub e2 t1
        leaq    0(%rsp), %rdi
        leaq    160(%rsp), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// XX = sub X0_ t1
        leaq    0(%rbp), %rdi
        leaq    0(%rsp), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// Xt = sub XX t1
        leaq    0(%rsp), %rdi
        leaq    0(%rbp), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_sub)
// Y0 = mul e Xt
        leaq    96(%rsp), %rdi
        leaq    32(%rsp), %rsi
        leaq    0(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_mul)
// YY = add Y0 oo
        leaq    32(%rbp), %rdi
        leaq    96(%rsp), %rsi
        leaq    64(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmulbase_add)
        CFI_INC_RSP(296)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmulbase_last)

// ****************************************************************************
// Local routine: z = p - (x + y) if x + y <= p, else 2 * p - (x + y),
// for x, y < p (so 0 <= z <= p). Arguments: %rdi = z, %rsi = x, %rdx = y.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmulbase_nadd)

Lsm2_montjscalarmulbase_nadd:
        CFI_START
        movq    0(%rsi), %rax
        addq    0(%rdx), %rax
        movq    8(%rsi), %rcx
        adcq    8(%rdx), %rcx
        movq    16(%rsi), %r8
        adcq    16(%rdx), %r8
        movq    24(%rsi), %r9
        adcq    24(%rdx), %r9
        sbbq    %r11, %r11
        movq    $-1, %r10
        subq    %rax, %r10
        movq    $0xffffffff00000000, %rax
        sbbq    %rcx, %rax
        movq    $-1, %rcx
        sbbq    %r8, %rcx
        movq    $0xfffffffeffffffff, %r8
        sbbq    %r9, %r8
        sbbq    $0, %r11
        movq    $0xffffffff00000000, %r9
        andq    %r11, %r9
        movq    $0xfffffffeffffffff, %rdx
        andq    %r11, %rdx
        addq    %r11, %r10
        adcq    %r9, %rax
        adcq    %r11, %rcx
        adcq    %rdx, %r8
        movq    %r10, 0(%rdi)
        movq    %rax, 8(%rdi)
        movq    %rcx, 16(%rdi)
        movq    %r8, 24(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmulbase_nadd)

// ****************************************************************************
// Local copy of bignum_montmul_sm2
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmulbase_mul)

Lsm2_montjscalarmulbase_mul:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        movq    %rdx, %rcx
        xorl    %ebp, %ebp
        movq    (%rcx), %rdx
        mulxq   (%rsi), %r8, %r9
        mulxq   8(%rsi), %rax, %r10
        addq    %rax, %r9
        mulxq   16(%rsi), %rax, %r11
        adcq    %rax, %r10
        mulxq   24(%rsi), %rax, %r12
        adcq    %rax, %r11
        adcq    %rbp, %r12
        xorl    %ebp, %ebp
        movq    8(%rcx), %rdx
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %r13
        adcxq   %rax, %r12
        adoxq   %rbp, %r13
        adcxq   %rbp, %r13
        xorl    %ebp, %ebp
        movq    16(%rcx), %rdx
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %r14
        adcxq   %rax, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        xorl    %ebp, %ebp
        movq    24(%rcx), %rdx
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   24(%rsi), %rax, %r15
        adcxq   %rax, %r14
        adoxq   %rbp, %r15
        adcxq   %rbp, %r15
        movq    %r8, %rax
        shlq    $32, %rax
        movq    %r8, %rcx
        shrq    $32, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r8, %rax
        sbbq    $0, %rcx
        subq    %rax, %r9
        sbbq    %rcx, %r10
        sbbq    %rdx, %r11
        sbbq    %rbx, %r8
        movq    %r9, %rax
        shlq    $32, %rax
        movq    %r9, %rcx
        shrq    $32, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r9, %rax
        sbbq    $0, %rcx
        subq    %rax, %r10
        sbbq    %rcx, %r11
        sbbq    %rdx, %r8
        sbbq    %rbx, %r9
        movq    %r10, %rax
        shlq    $32, %rax
        movq    %r10, %rcx
        shrq    $32, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r10, %rax
        sbbq    $0, %rcx
        subq    %rax, %r11
        sbbq    %rcx, %r8
        sbbq    %rdx, %r9
        sbbq    %rbx, %r10
        movq    %r11, %rax
        shlq    $32, %rax
        movq    %r11, %rcx
        shrq    $32, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r11, %rax
        sbbq    $0, %rcx
        subq    %rax, %r8
        sbbq    %rcx, %r9
        sbbq    %rdx, %r10
        sbbq    %rbx, %r11
        xorl    %eax, %eax
        addq    %r8, %r12
        adcq    %r9, %r13
        adcq    %r10, %r14
        adcq    %r11, %r15
        adcq    %rax, %rax
        movl    $1, %ecx
        movl    $0x00000000FFFFFFFF, %edx
        xorl    %ebp, %ebp
        addq    %r12, %rcx
        leaq    1(%rdx), %r11
        adcq    %r13, %rdx
        leaq    -1(%rbp), %r8
        adcq    %r14, %rbp
        adcq    %r15, %r11
        adcq    %rax, %r8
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

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmulbase_mul)

// ****************************************************************************
// Local copy of bignum_montsqr_sm2
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmulbase_sqr)

Lsm2_montjscalarmulbase_sqr:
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
        movq    %r8, %rax
        shlq    $32, %rax
        movq    %r8, %rcx
        shrq    $32, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r8, %rax
        sbbq    $0, %rcx
        subq    %rax, %r9
        sbbq    %rcx, %r10
        sbbq    %rdx, %r11
        sbbq    %rbx, %r8
        movq    %r9, %rax
        shlq    $32, %rax
        movq    %r9, %rcx
        shrq    $32, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r9, %rax
        sbbq    $0, %rcx
        subq    %rax, %r10
        sbbq    %rcx, %r11
        sbbq    %rdx, %r8
        sbbq    %rbx, %r9
        movq    %r10, %rax
        shlq    $32, %rax
        movq    %r10, %rcx
        shrq    $32, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r10, %rax
        sbbq    $0, %rcx
        subq    %rax, %r11
        sbbq    %rcx, %r8
        sbbq    %rdx, %r9
        sbbq    %rbx, %r10
        movq    %r11, %rax
        shlq    $32, %rax
        movq    %r11, %rcx
        shrq    $32, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r11, %rax
        sbbq    $0, %rcx
        subq    %rax, %r8
        sbbq    %rcx, %r9
        sbbq    %rdx, %r10
        sbbq    %rbx, %r11
        xorl    %eax, %eax
        addq    %r8, %r12
        adcq    %r9, %r13
        adcq    %r10, %r14
        adcq    %r11, %r15
        adcq    %rax, %rax
        movl    $1, %ecx
        movl    $0x00000000FFFFFFFF, %edx
        xorl    %ebp, %ebp
        addq    %r12, %rcx
        leaq    1(%rdx), %r11
        adcq    %r13, %rdx
        leaq    -1(%rbp), %r8
        adcq    %r14, %rbp
        adcq    %r15, %r11
        adcq    %rax, %r8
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

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmulbase_sqr)

// ****************************************************************************
// Local copy of bignum_add_sm2
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmulbase_add)

Lsm2_montjscalarmulbase_add:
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
        movq    $0xffffffff00000000, %r10
        sbbq    %r10, %rcx
        sbbq    $-1, %r8
        movq    $0xfffffffeffffffff, %rdx
        sbbq    %rdx, %r9
        sbbq    $0, %r11
        andq    %r11, %r10
        andq    %r11, %rdx
        addq    %r11, %rax
        movq    %rax, (%rdi)
        adcq    %r10, %rcx
        movq    %rcx, 8(%rdi)
        adcq    %r11, %r8
        movq    %r8, 16(%rdi)
        adcq    %rdx, %r9
        movq    %r9, 24(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmulbase_add)

// ****************************************************************************
// Local copy of bignum_sub_sm2
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmulbase_sub)

Lsm2_montjscalarmulbase_sub:
        CFI_START
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    8(%rsi), %rcx
        sbbq    8(%rdx), %rcx
        movq    16(%rsi), %r8
        sbbq    16(%rdx), %r8
        movq    24(%rsi), %r9
        sbbq    24(%rdx), %r9
        movq    $0xffffffff00000000, %r10
        sbbq    %r11, %r11
        andq    %r11, %r10
        movq    %r11, %rdx
        btr     $32, %rdx
        addq    %r11, %rax
        movq    %rax, (%rdi)
        adcq    %r10, %rcx
        movq    %rcx, 8(%rdi)
        adcq    %r11, %r8
        movq    %r8, 16(%rdi)
        adcq    %rdx, %r9
        movq    %r9, 24(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmulbase_sub)

// ****************************************************************************
// Local copy of bignum_half_sm2
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmulbase_half)

Lsm2_montjscalarmulbase_half:
        CFI_START
        movq    (%rsi), %rax
        movl    $1, %ecx
        andq    %rax, %rcx
        negq    %rcx
        movq    $0xffffffff00000000, %rdx
        andq    %rcx, %rdx
        movq    %rcx, %r8
        movq    $0xfffffffeffffffff, %r9
        andq    %rcx, %r9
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

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmulbase_half)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The read-only object sm2_montjscalarmulbase_table (32992 bytes): the four
// tables, then the constants of the lookups and h2. Table s (s = 0..3)
// holds the 128 entries (x/2, y/2 + H) described above, in Montgomery
// form, as byte planes: byte b (b = 0..31) of the x part of entry e at
// 4096 * s + 128 * b + e, and of the y part at 16384 + 4096 * s +
// 128 * b + e. The constants: at KOFF the four 32-byte vectors [16 * 2g in
// all bytes | 16 * (2g + 1) in all bytes] (g = 0..3), at C70OFF 32 bytes
// 0x70, at SHUFOFF the byte shuffle of the transposition, at H2OFF
// h2 = (2^256 - 1) MOD p_sm2.
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(sm2_montjscalarmulbase_table), %object
.size S2N_BN_SYMBOL(sm2_montjscalarmulbase_table), 32992
#elif defined(__APPLE__)
.const_data
#endif

        .balign 64
S2N_BN_SYMBOL(sm2_montjscalarmulbase_table):

// x planes of table 0
        .quad   0x874941132e146cfc, 0x10289de43d6e84f8
        .quad   0xd73afc7591c77499, 0x212018eb7dbb68e6
        .quad   0x3524827810e669c2, 0x082027ba4d86b8ea
        .quad   0x132fbc1f5636a361, 0x2d1b9db6055452ba
        .quad   0xe40a1c2ff99e36b4, 0x26e1f043492dee7e
        .quad   0x61f65715b012fb26, 0x309d1c683256493d
        .quad   0x6b4bf3ed97dcc709, 0xabae9395fd10c441
        .quad   0xfcb17d03633006e6, 0xe123a6d96e0454d5
        .quad   0xd5e6bef1f0e7c978, 0xd943a8b2216e36b8
        .quad   0x7bd46aca1fc1abbc, 0x43614c38b588c0ac
        .quad   0xb49eb75a34c7637c, 0xc175c1ba7880dce4
        .quad   0x7f69e1aad68d6b56, 0x65af002fe0a81bdc
        .quad   0xad57b41ec7d25d70, 0xe8d0ccfc51b6e5bf
        .quad   0x77380cd92842d920, 0x7b690da86b25017d
        .quad   0xab5e315bc5f4096e, 0x72cea1ed9c496b54
        .quad   0x7bf23dedf5bc6ba7, 0x3a563d99c8836310
        .quad   0xa4cc90625f51e4c9, 0x15040afa4418c6c4
        .quad   0x4ab3d70b4d746db7, 0x0658a3ebd29919b1
        .quad   0x030406ba13a493b0, 0x6ef8d5e2317c1f7c
        .quad   0xc3ab18d7192cb2dc, 0x16c7566a3f3f5da9
        .quad   0xed6e747f98e1d981, 0xbe45a1116798fd50
        .quad   0x8d4562d94a3c6768, 0x297d631d71bfea2f
        .quad   0x9fb7e4fd97a6f0f2, 0x1e9ab74d55c28f53
        .quad   0x219b4a1676450c30, 0xda867ff6b816059f
        .quad   0xa2e5b03e1c340e8f, 0x8cebe0b96fa02b45
        .quad   0x58a75c273d49f65c, 0xc46c471c8e440cad
        .quad   0x70503597898782d9, 0x73b5398b99fd1d2f
        .quad   0xb23cd357bea27786, 0xc8d69e75555d81c6
        .quad   0x9c8d476b86808472, 0xaf9d3801a23fb86a
        .quad   0x4cf62a07e49dd3b6, 0x9c8f3f821deea183
        .quad   0xb750179381ea3f6a, 0x5fc878f668d73dd3
        .quad   0xb6d7f1b812e2d5e9, 0x34d75782aae52ee7
        .quad   0x06cfd3cd2ee9f524, 0x5d17c809e03f5114
        .quad   0xdb487ec5d3a5c829, 0x8fc6158718099dcb
        .quad   0x36dd4d62208853aa, 0x482022ffcc7fcb2b
        .quad   0x06ec99289278cbdd, 0xca47f15931890329
        .quad   0x9611544ff5a49ebf, 0x05146d7fc94b69e4
        .quad   0x8d2d18dcaf730903, 0xb998d89f7e2045bd
        .quad   0x8ed6b6e4ea2acfe6, 0x6d8ae1d8a69b30fb
        .quad   0x738f8e4ed202abad, 0xb62aba326b4ff980
        .quad   0xf8d75187dd8e9312, 0xc5a8df717a9e0607
        .quad   0x3a9cb713e1fa9a20, 0x854a65c8ee147406
        .quad   0xbdb2eee788906d48, 0x28b38ca5e8c2d1bc
        .quad   0x49d10be7d3043c57, 0x9ef497a104fc1982
        .quad   0x093e3985961454c7, 0xea27fe0c7eb9f225
        .quad   0xf7008095b221e16f, 0x99c7f5b471fa496b
        .quad   0x05d2423ded396cee, 0x345cf8ae452cb5fe
        .quad   0x5bda689555e5f9e0, 0x891cd7570271bd6c
        .quad   0xbfc2f87a7cb7e787, 0x341460c1e22d3dfe
        .quad   0x2afb08d01891988c, 0x651046f3a2158fc9
        .quad   0x73e2c8b61f455625, 0x3b72a3b951236d20
        .quad   0xff1205aa398d4381, 0xe18d6489bb316d0c
        .quad   0xc7160beba2aab569, 0x9197824d361bed30
        .quad   0x69025f2ab8fa097c, 0xcf5cda33c6ce58e6
        .quad   0x01d9d21c2a58a4e0, 0x2a5d82a90c7e0c47
        .quad   0xe8369bee615481a1, 0xa46c8c3c2ed882da
        .quad   0x7c3c3abda589366f, 0x1c0e8fc73ed83d71
        .quad   0x45fd518ac959fc4d, 0xbe12547579610b45
        .quad   0x579a5ac837a17b6c, 0x9c21a71a971122cd
        .quad   0xa4adb77c8d0bf80b, 0x7ef9b75096e63ec9
        .quad   0xac36d237e8d7505f, 0x4f9369b91415ef2c
        .quad   0xc16ccd155af49826, 0x30f5420edf036b89
        .quad   0x41ecdb0a0ca4d14d, 0xd6ada8ed69e2276d
        .quad   0x4acd2eeeb4f954e7, 0xaa584d552a1eef7d
        .quad   0xc834ffe88b47c4e9, 0x3a5b6ba714c83f7d
        .quad   0x2906930cefdb5bf8, 0xc76a47c00176455d
        .quad   0xe48a1beef7d96b00, 0x419233e8968bc764
        .quad   0xa05ef5eb58314f80, 0x5bde6b0fc88d961b
        .quad   0x770ba36508aaa0a6, 0x2a082eda8aa15689
        .quad   0xc3a7bab4bc070ff7, 0x42fafdf45d16d20c
        .quad   0x9bf713d481cac8b6, 0x3089877fc0436c2a
        .quad   0x5bcc62e5453fd44b, 0x68a2c38c6637d7ff
        .quad   0x3a669a9c6a80208d, 0x797f8be9bc31bb40
        .quad   0x38e2273f3500b660, 0x214c610c7ce24b8d
        .quad   0x1ec187b9f5f0d9e7, 0x1cb593e1817eabbd
        .quad   0xa665b3eff3f0d958, 0x9153393b52f45466
        .quad   0x7496bbd243d9f509, 0xcb544a4816c835a7
        .quad   0xcc5378cc218330a1, 0x61ec4ba348756f75
        .quad   0x753ff4427d56edc7, 0x35806fcaecba78af
        .quad   0x3f4ff71578426b7d, 0x0d54e4a6762010df
        .quad   0xbd39f0aca27ce815, 0x8c3452d29221db52
        .quad   0xc584e0264dbe322a, 0x2c12c53428c05d4a
        .quad   0x2a6c5a85d2f0b81d, 0x46b3409249fb5884
        .quad   0xe9d5409a24583919, 0xcd8c3e4b5dd57deb
        .quad   0xad1a1f6b2aae7dc2, 0x13df0710defd90ff
        .quad   0x2f960c5e9b49172a, 0x444e62043f11dbeb
        .quad   0x3c09379662666c5b, 0xe8a7f6c5b2ba5639
        .quad   0x4d6e873f898f3ac7, 0xbc5f149a0abc3d6e
        .quad   0xc9501787bf7d8a54, 0x4ed2190837414936
        .quad   0x59d01db9f8c8ae91, 0x7d10ad6100be541c
        .quad   0x10610c601f6a70fe, 0x96fb405c4b17ff9a
        .quad   0x9dee8573349854ff, 0x6cbcebe8b505ec9e
        .quad   0x0e2453c4e7d70c25, 0xb3dbeaa1a36f56fc
        .quad   0xfcc46c5f6203a9ff, 0x668d76d57e7b2344
        .quad   0xcc2923345d4318c6, 0x7600acdb2e21370b
        .quad   0xe95540e8745fcf94, 0x2e870868002273d8
        .quad   0xd236991b5e2ddc4c, 0x1dd3bf0c64fe9548
        .quad   0xd9d9ed9eef34fa9a, 0x9d6a3391b76c7b9a
        .quad   0x546ff89463b54875, 0xbdc364ecc5599eae
        .quad   0x6b56e8f04d7e6f10, 0x0c74cdae93ffe589
        .quad   0x6a422dc4a1d85a25, 0xd6cfcba16f461a73
        .quad   0xd6185505416c4637, 0x3532bd90f880bfb5
        .quad   0x8e7711c83e118e22, 0xd7c6ca460568b7b2
        .quad   0x6b0d269bdf63dd78, 0x8bacf647f9fe8612
        .quad   0x7d17a5c86e755478, 0xcbfa0aa305073744
        .quad   0x184279bb64828b10, 0x68d36ff9912be3d1
        .quad   0xe2315dac6779d597, 0xd106f699f97e911f
        .quad   0x6493c0af1f7f2d0c, 0xd227ee1e20c6193f
        .quad   0xd143261f2cbd5fc2, 0x8e441174e271b1a2
        .quad   0x7e079920412350ac, 0xda1e8aa0dafe3224
        .quad   0x89dd219b78203fe9, 0xb0afdaed8cfa4b63
        .quad   0xc6e4eb07cb91bceb, 0xb786f5a0ddabe03d
        .quad   0xd19f7350bd5720b1, 0x66724721374c833b
        .quad   0x1c0075b254f2afdc, 0x006ce6bacca78b3a
        .quad   0x2fb26c58fe711c6c, 0x16e77d1a7b5f2662
        .quad   0xd1581e8ebd8a9446, 0xbbdceacb7d8a1baf
        .quad   0x3acd323f6ad3ca46, 0xbbe6032a3260f8bd
        .quad   0x0aaab52cd1ea13e7, 0xd8e2d7d90cc1ec6a
        .quad   0x4aa0f15888b07166, 0x9eed1115c0aad503
        .quad   0xee7ae444a5a2389c, 0xdc5850928ae9aea7
        .quad   0x4f05c668d2043f2b, 0x9f641bf10e4b6963
        .quad   0x320431713ba7de66, 0x58a63e76747a671b
        .quad   0xc69ccdbd4af56887, 0x0719c26d3fd20577
        .quad   0x61b362eed2fae6ea, 0x13f4b319fdb8bf7d
        .quad   0x0c04a07340718677, 0x42811310730df791
        .quad   0x048bcccd0597c788, 0x7b14bffc1bc69693
        .quad   0x9aa94c2619428185, 0xd2f86000ef87e734
        .quad   0x0aa5e03fd34b446c, 0x879f105b4d494c55
        .quad   0x4f0828fe97d101ef, 0x6a1553e3a05b7d4f
        .quad   0xc39e67efa73a6166, 0x209b079f5c527e2b
        .quad   0xde313087b6cb7471, 0x8128897a807de4af
        .quad   0x4da9894d32276baf, 0xa0ed26d0d674c5c0
        .quad   0xf64869fcd54010b5, 0x6d6941bcf97b8964
        .quad   0x5d62fe0d549b675d, 0xc9cefac19c67e995
        .quad   0xed1fb897ca5d50f9, 0x9620d3585f90c76d
        .quad   0x4eaa86350cd925e6, 0x914303f4ed1e0dcd
        .quad   0x5b54468dda996fe1, 0xa02827ccbcd41cf1
        .quad   0x3a318072870a4a2f, 0xa3c4cee36c0cf796
        .quad   0xf0a179cd94d6dee8, 0xdfeac9dc0ab97277
        .quad   0x7787a926ae022fbc, 0xf18e9e851500fe94
        .quad   0x946b328212e15318, 0x363c239eaf6b0394
        .quad   0x21b3e5b8a3c24b43, 0xfaf5b14af2d76274
        .quad   0xf2dbe163f66dac4a, 0x29d04089477545f7
        .quad   0xbdad70230caab4df, 0x4751e5c07170a880
        .quad   0xd77ed922b0f31156, 0x1507e703652f192c
        .quad   0x27dae89e6b23f79a, 0x2ac7b1f89e4bba5e
        .quad   0xe70d2879a42e5c72, 0xcf21fc8faca88ae2
        .quad   0x193e4b0e3a6b523f, 0xe5f016f5650e4113
        .quad   0x3f78f37f38e49c25, 0x6bd06bf81e360589
        .quad   0x5f19d417278bb0fa, 0x0de60a4e337c34a6
        .quad   0x5195f2c6a60cb7ed, 0x93248eb9dbd5dbc5
        .quad   0x727a3b9c65020d48, 0x61ba2da92f97e935
        .quad   0x72074f1733b21679, 0x0799b849320a2552
        .quad   0x7e60353ef6f846b2, 0xdceff25ddce28406
        .quad   0xe57d72f106f927c2, 0xda6eab9189022a12
        .quad   0x2520f27186c1c99b, 0xabe4b2827393a07d
        .quad   0x89e58d06f0adce18, 0x855c827501f1bd5e
        .quad   0x48841c978676adc3, 0x59cb7612aefc2c0a
        .quad   0x67d126a87d34895a, 0x8fb52b36e572d14f
        .quad   0x247bdaff4066c8a7, 0xd91429d9ea4b5cf3
        .quad   0x73910c973195bb6d, 0xdd0d6e4ce65216ae
        .quad   0x2bff74218def3027, 0x7bd1c40d7405f4bc
        .quad   0xd9b461c941b73884, 0x77541740769d6cab
        .quad   0x88b06d12e6faa7ab, 0x9338ddd240d7c075
        .quad   0x98aa2a79fc19348d, 0x8d9ec9291f1db62c
        .quad   0x496199c041c12645, 0x1ac29ae788b6ffc0
        .quad   0xd50bcaa8e20e1b35, 0x166a210f17698ada
        .quad   0x0a9cc471a7ecd3fb, 0x487f062c4518c125
        .quad   0xccc936a69de92eed, 0xd62010e31183a985
        .quad   0x437ac5a5bb9f69a8, 0x56f7565e42ffd054
        .quad   0x266ac0e76a289114, 0xe4c2c2fdc8e82f7c
        .quad   0xf449a2d05c9fbeb5, 0x9e2f1cf200cac6b2
        .quad   0x36452731ad04f32d, 0xda316a28de7130f8
        .quad   0x62d998394cd35053, 0x329742814a6f81f8
        .quad   0x9dd3a9089d82ad68, 0xcf416d67403b0a62
        .quad   0x457c0cd889d877f8, 0x3e8342c013c0dc7b
        .quad   0x6df852372a725f81, 0x5ddf0269c726f54d
        .quad   0x3dc219e2effa3136, 0x5d4586ff8ad921bd
        .quad   0xac52ed52a31d5271, 0x0d03d3e54d297334
        .quad   0x79c306cd1d2eb587, 0x2e0a7338e547cccc
        .quad   0x781c9b947e90ec3c, 0x55085a32e4057420
        .quad   0xbb9c3ac30f6843e5, 0xeb0ed489f341ec19
        .quad   0x13098527de7a71ab, 0x66e84dd656d0b186
        .quad   0xb8e39b5efab6e4a3, 0xc9940a2da7f91bb6
        .quad   0x01b35b4fde6db8ac, 0x38710633528bfbf6
        .quad   0x8dceffa4ed06e86e, 0xcb7b871af1c7c07c
        .quad   0xe225880b50a20493, 0xdef51773be89a32c
        .quad   0x7a1b7282df320af0, 0x9f7eada64b752aaf
        .quad   0x7a5d8a494432c6fb, 0x1a4a34a05213b673
        .quad   0x96ea9d516fb6804a, 0x102cb2b3ae5ac3cc
        .quad   0xf3b36b8d779f3593, 0x03b93e338644aab1
        .quad   0x2d3656b3e6a6921b, 0xafb568d16b3b1e6b
        .quad   0x2995c18df888ab4d, 0x7097bb23c4522712
        .quad   0x8d7e4b194998e1dc, 0xa019dbc0db0c1ec1
        .quad   0x43fa317435ca491c, 0x9fb2761ee36cc0bb
        .quad   0x358d8039df4acc8a, 0x81a7054d2b2f3fd9
        .quad   0xf69a8240675fe258, 0x04e1f271ff28a99d
        .quad   0x7996af12d50072fc, 0xbd33e3724853ae2b
        .quad   0x6838f3d35ab77857, 0xa5d6b721429b582e
        .quad   0xb89595ceff7cf75b, 0x7c8804f41d22f26c
        .quad   0xafa5ad39dae8ee9b, 0x5e04672c646d360a
        .quad   0x0b66736680f8a702, 0xbfa21260c772bb50
        .quad   0x88c50f51ed946195, 0xb65a5e170265e133
        .quad   0xcf83ad0cfcc63ffc, 0xf3859fef9b5bcb28
        .quad   0xb33ad662a1f8209c, 0xfdcdf55178851a47
        .quad   0x11cd892d2ed856c6, 0x49acedef897e20d5
        .quad   0x6b1ea9f44c65f3c8, 0x87da6d6b15a5819d
        .quad   0xc042e64add5ce2b3, 0x22ab82279ed6fb4e
        .quad   0x4246d38898fc46dc, 0x4b6b9debaa7dc666
        .quad   0xfef8d713ec89c7d2, 0x84c3495192ff2f6e
        .quad   0x883ee85084620e28, 0x36327c4e0d6df29f
        .quad   0x348cfffce3745c8c, 0x1f8550baa99e0009
        .quad   0xcfd336558d7ece37, 0xa3764fda12f4a6de
        .quad   0xeaddc0f3af8524ea, 0x1f02844c1dfbc0e5
        .quad   0x025b2e2a1d1ad909, 0xc7210995725f44eb
        .quad   0xa73bb8601a502768, 0x91e436d6d5a79a25
        .quad   0x6671d4f2d865b874, 0x70cf61acbd39826e
        .quad   0xcae6b95cc32174ff, 0x9308088965a4c915
        .quad   0x3aae6e46504967c6, 0x17c7d0aeb0cd4c26
        .quad   0x64ffaec30c6e0256, 0xebe4838a21521c09
        .quad   0xb891447c1200c599, 0x013bf9c24f119e67
        .quad   0x83881ae0db92e617, 0xc0b65887fd9b4d2d
        .quad   0x00f5aafd53be0602, 0xf81f654556606834
        .quad   0x38ad79f2ccbfd4af, 0xeead3e44bb09c37f
        .quad   0xf933f6a3f5e0321e, 0x9fc76a9ce0b31b52
        .quad   0xe1e14029fe812763, 0xf34f78a820569659
        .quad   0x210226e2cc5586d4, 0x6c0f219133c92831
        .quad   0x02493818260949b3, 0x420c712fe8a7eff3
        .quad   0x31292b663956d86d, 0x70c5c9e5531a9993
        .quad   0xf596262b867d8875, 0x228230e26a2bdf90
        .quad   0x041a015da9fa7427, 0xb4b70430a051de02
        .quad   0x6da4164cc75525a6, 0xe9a3734aad8f8a19
        .quad   0x70c4247b126f790f, 0x160337e47ba13063
        .quad   0x7dd5f9046f90b12d, 0x58222073ea871fae
        .quad   0xcae779f0a426f227, 0xf1f18fedcda3dc66
        .quad   0xa06bf808ea77732a, 0xa61522653a3cf5cf
        .quad   0x119bbc7c381f5bbb, 0x91824358336903a9
        .quad   0x69b65ccfdce05542, 0x680a7d7de0e292b2
        .quad   0x7bb3de0ec5e091a2, 0x905ffc26063739f6
        .quad   0x8492f6881078cf7b, 0x7517e129bf277b4e
        .quad   0x3d0e30cc4f8a173d, 0x3759242a1d6e3372
        .quad   0x69dfc1a216da611c, 0x94f18195da3fe871
        .quad   0xcd993cf5eb151a56, 0x73c7ad1f669a2ceb
        .quad   0xb965030694319398, 0xcc503249c7384cbb
        .quad   0x0944a7391e4016f3, 0x35fe5b4f23c5910b
        .quad   0x54d75f3185bcf728, 0x72c6e2c3bf72a1bd
        .quad   0xdae31410ca9bece5, 0x63322a3acb4cff07
        .quad   0x847927fc270c3949, 0x57cb3f74215a4072
        .quad   0x781880acd8b527d8, 0x65103a67e18278a2
        .quad   0x357e4618ebd367a7, 0x32ab95cb2ac7fe7a
        .quad   0x4dcc9ad835f84e3e, 0x0db9cea782cd5220
        .quad   0x0d67b0e6a652c327, 0x3a6a6370d0681ede
        .quad   0xe3672ab4aaffc8b9, 0x7dada0337b81ad7f
        .quad   0xfd6126aea020030a, 0x4daa3772f34a23c8
        .quad   0x4f92dc84210b85cf, 0x6a397e3bf4d6ab24
        .quad   0x2a4f988b460bf153, 0xdcfd408c4eea9cf1
// x planes of table 1
        .quad   0x43ccd95c36c3e5d3, 0x7c9a5b7713ef6d62
        .quad   0x01f58a83c0fedafb, 0x8edce85b1ae7fb55
        .quad   0x251c3fbba2a21c04, 0x4239a7277b637747
        .quad   0xa664ead9d8cbc79b, 0x73dcf3c7f00b46e8
        .quad   0x574edced186234d8, 0xaa273b01fe992063
        .quad   0xaf8702ce6adf8426, 0x7ab30205dfaf3760
        .quad   0x5a3f78577d3c7ef4, 0x9a0f93263a7cc9e2
        .quad   0x66de8e7b9e76fe8e, 0x43827b9fd494597e
        .quad   0xbf6636db8cf465b1, 0x9cf093553f9b75db
        .quad   0xd03165b3d90885d5, 0x564da6a6801bd4a1
        .quad   0xe1f05fd78a6d45da, 0x93aa22b969979a14
        .quad   0x3bff9b9f995b1ce6, 0x4bac22406a96305c
        .quad   0x5552f2f0a804607c, 0x5a74dd519e8ecd4b
        .quad   0x5db4ca0bd1dd459c, 0xe6636ada4aabfb2c
        .quad   0xf34f261ed670e232, 0x2be7e6c44bdb94d7
        .quad   0xbeb2f836cec128af, 0x5c2e48d1a578fe14
        .quad   0x7005e5ebad20634f, 0xeffb9cf00c039801
        .quad   0xf04788038680946c, 0xc010d3b98f441add
        .quad   0xdb14ef700205089b, 0x459300d5a3d61ce8
        .quad   0x9b12fb38610c789f, 0x4c3520f0a86b8b24
        .quad   0x8625ebed14cb4bc1, 0x1570f5799f1354e4
        .quad   0x6bac818ee27a1357, 0x7f12cffeb4f71129
        .quad   0xc10f966e7a5f8cea, 0xaf00763e77b28844
        .quad   0x0ae06052517a3723, 0x4c24894e5590bc77
        .quad   0x513f382d24eb621c, 0x98f662c7449a33d4
        .quad   0xb38b28a35dd1d593, 0x871b8a065f9afd79
        .quad   0x4c97e33ada615a89, 0xab2920902a128066
        .quad   0x122b3222d04c8f37, 0x64e9db334a273791
        .quad   0x0d4b1745079df007, 0xb464ad024596eb45
        .quad   0x1f3f8daf81a639a7, 0xb5619fbf93bfac91
        .quad   0xb71b8e0c09a29f53, 0x57d808c9b6605e3d
        .quad   0xdda70d6c66b8e3f2, 0xfecb22e485fe5400
        .quad   0xd34a1833c636581a, 0xadb69a79e191a2a8
        .quad   0x781c5624a5ef1d3d, 0x904ec6dff6c8c168
        .quad   0xc240ab14ef035903, 0x00f3ebc2c16e50b8
        .quad   0x447aa5dc0793f878, 0xa5c3104d129bcb95
        .quad   0x90b0acc904455c94, 0x955c11a55029ebe1
        .quad   0x6274e5c0c5d8d2d8, 0x7880f11f88bd5517
        .quad   0x26a4448fc849121d, 0x5e51b2fdefeb8e68
        .quad   0x6fcdb2e3917dcfb5, 0x00ef133ef76a4afa
        .quad   0xefa5fcda1e340316, 0x230eec469ef19725
        .quad   0x0ecbd114290813b5, 0x6bc2e4b548ecafce
        .quad   0xc6e42848c62de58e, 0x9cddf9055ff18063
        .quad   0x1b9de8da39558ea1, 0xfbeaf82e96a90e45
        .quad   0x0242005725123f2e, 0xcfd27241e1a2ef47
        .quad   0xc35e66d064ae97aa, 0x002e97aa771587ea
        .quad   0x56456cc187a5eb39, 0x07b4ff919bdae559
        .quad   0x28aec410fbbddfcc, 0x9928337b9e7f9e5c
        .quad   0x1c964683bcfd2191, 0x41e8c76e404413b8
        .quad   0x93921b022020bfdc, 0x0e6d40037143899b
        .quad   0x2a4f6e07b187f67a, 0x20ef4f5c7ca50910
        .quad   0x1cb3e0c41674e825, 0x29024b0e925f319b
        .quad   0x35b7494df1b199ce, 0x112abd0c6e78b7d2
        .quad   0x0d4f0f86ee0643fd, 0xb88a5e3d8af42d8c
        .quad   0xb949d15831194d9f, 0x8d28f2e46d4a1766
        .quad   0xe51f4c3c8ae43128, 0xa95a7eaea0d3df74
        .quad   0xe418b7adde501b8c, 0x4e9d73ced38cee79
        .quad   0x9044e483066c6226, 0xb14af4a960a09c65
        .quad   0x7151b71da8751a1d, 0xfae3341f2055b1f6
        .quad   0xca384903debc78c7, 0x05ebad85b3d6b78b
        .quad   0x6ae11b2884252d79, 0x9d40b4a3f47c36f3
        .quad   0x1b0ff8ad4c4e086b, 0x5e9a08a3aa527848
        .quad   0x7edfb2b4c0693fe1, 0x83a9f502b96243f0
        .quad   0x4fc53bb4f1f14dd5, 0x8b7eedd68f6d123a
        .quad   0xee2b3e8df5cf8f3a, 0xab77fc766ae42c26
        .quad   0xf267e971db98be2e, 0x1a8fe7c64ded594a
        .quad   0xeb156c5249942f91, 0x23d3f5c8bcfa7eb0
        .quad   0xb8aab88ed34efb0a, 0xbaa158d4349bb6f9
        .quad   0xfa0a4ef1fc811ac5, 0xcfdb5b879d5bd70c
        .quad   0x28e82fb5de3359ea, 0xdcca67523657d3c1
        .quad   0x81fd661a286336d8, 0x8dc37cabf38d8e0e
        .quad   0x5dba330d0ea9396c, 0x2c3f6fc400257cb7
        .quad   0xdb2e4d65242d9ded, 0x0a98db5461e8f767
        .quad   0x2a821f09f99382eb, 0x6d2fe37ac0bda964
        .quad   0xf0c5be29b7c64ba6, 0x69e03d0fa48a1cf9
        .quad   0xab66bcc4b0428989, 0xea4dd0280e38c44a
        .quad   0x0d7a4b92f59fb32c, 0xe36ad9ff5b69b38f
        .quad   0xbba7c5ed4a047359, 0x2b1b29d714fdf8f4
        .quad   0x9b1bfaa1f653474c, 0xe67f183c805a6497
        .quad   0x261126817b58991f, 0xd8c526d281c5ecea
        .quad   0x21c3e41d14aac9ce, 0x878623b675dc8c04
        .quad   0xfdbff19047875b95, 0x98914a5dd634807f
        .quad   0xad7473990c693e52, 0xad21c05374eff3ae
        .quad   0x6eb63efbac256a4d, 0x08d09d897301a9a0
        .quad   0x8bfefca615ab474c, 0x9b90515d22824ef1
        .quad   0xd9331d20a5115d4f, 0x30cac26313f34e34
        .quad   0x7e0e12722a99fa2f, 0xe05f10897d655b30
        .quad   0xe3d0bc3d1fcf4ee2, 0xd092669e594479ac
        .quad   0x1ef42757890aa094, 0x11fad977f3812d6e
        .quad   0x49db7c7076d1b883, 0x0fa05dd6e1b0f634
        .quad   0x3050a0acffaf9c7b, 0x10fe9a28f9bc1866
        .quad   0xa896dfe8e4c1ddc2, 0x1c93c482223fb3b1
        .quad   0x419f5eb9f02fb015, 0xa5bb0ecb1f327307
        .quad   0x5fb4e3f0776fad6a, 0xb0dfaff412561948
        .quad   0x4d7da4fa80858720, 0x61e29e8e22baa2f8
        .quad   0x48e7283886f51d49, 0xfc8e91b2cdaa3460
        .quad   0x0984f1a19ca72829, 0x8a09a6612d9bc9fe
        .quad   0xb463ed2ac423c6c4, 0xc3f5eecb5f229baf
        .quad   0xa4b8e574fbd087dd, 0xd2107c4ba3f01f95
        .quad   0xcae6dae654f0674f, 0x2300c0568becf866
        .quad   0x43fbb04c6e6f03b8, 0x8ea04e9f431c049f
        .quad   0xb72d8c5ab9d506df, 0xedb2a2e36529be76
        .quad   0x659a3182939c2ebf, 0x9e86feeb184d28cb
        .quad   0x6507f3e9e43f761b, 0x4d8e93ca46163456
        .quad   0xa18f6bb89781b53b, 0x1bf98a72bd253c78
        .quad   0xb302f029f92676a6, 0xfba838de97ae4da7
        .quad   0x3bcdaf7d6f4bd192, 0xa6dcf6afecdf5832
        .quad   0x22fcc5e330846319, 0xd13c51afd0413333
        .quad   0x3d5bab045301de89, 0x9a268a585f131e89
        .quad   0x1bbe335e7b7ec30e, 0x37fa3a1ec084986b
        .quad   0x385fde53b1f81a83, 0x545bfbabeb6a1c89
        .quad   0x5d1bedce1f8108a9, 0x3279b3b101b24844
        .quad   0xe677f525476839c1, 0xeae1440fa350aacb
        .quad   0x6acdec2710cb71f7, 0xa06bde2742139c59
        .quad   0xbf7e1edea26063af, 0x9e3073d161792b31
        .quad   0xb64850db646dba12, 0xe72d12e9489de970
        .quad   0xc95ef142ab28e72c, 0x769e2fb32e2d54db
        .quad   0xca0afd37e1f2c2da, 0x6cb6ed50ef46da1d
        .quad   0xc9dedd8bf308b225, 0x6b08ccc8d1e34db0
        .quad   0x3229c77ae4d25fa8, 0xe361cb2967f89eb1
        .quad   0x981288bdb31933f5, 0xa40c35fe7e9d0876
        .quad   0xb2d6b1a3ae66cd96, 0x29050131c5e1f52d
        .quad   0x0e0b0caa7278413a, 0x00353f7bda9c573e
        .quad   0xbcb84f5e1720278b, 0x2348c0fff8bd69f3
        .quad   0x71bdf6e8e08fc771, 0x015f732f884cccf5
        .quad   0x02cdea056ace981e, 0xd65ba5a31dcaf60d
        .quad   0xc673c3a3656f0c8b, 0xe8f7bf3774546ad5
        .quad   0xb29e6690c1a82cd1, 0x23e9b80cb39bc1ce
        .quad   0x5775badabac3b6c4, 0xe64af8db15322a07
        .quad   0xfa2de58656f314dc, 0x5341f67c6acce801
        .quad   0xe37d19a1198c6bde, 0x707f80a5000ebb00
        .quad   0xe012ef56609465fa, 0xfbbfea5df174c3a0
        .quad   0x0cdabdda58c492a8, 0xd36a266034687e19
        .quad   0x2151e32bcbeb551a, 0xaa726d8b1486dd2d
        .quad   0x2392d66398e4e5c6, 0x6a7ea7b3d1ab9a20
        .quad   0xd2a86458acb0cb73, 0x17aa4faf608057fe
        .quad   0x57be4dccb78d7e1e, 0x88c5228830fc9918
        .quad   0xc504d3d0eafb1bb0, 0xe23bf30752b4d357
        .quad   0x0e8f3339cea60d66, 0x64b02a072f812703
        .quad   0x93bd8ee2802b9b6e, 0x9d300662237eb1c3
        .quad   0x2372d5a1db2a5910, 0x69c01c2c7ab19fb2
        .quad   0x07a5d5d5f1971187, 0xe034ca0d0ed6f8ec
        .quad   0x2b8a8802fbd17e79, 0xcbe01974da848b23
        .quad   0x854f32e9839583e9, 0xc5c3bc7b80e3a137
        .quad   0xac8cfd9af814fdab, 0xa745b8fcfdfeff2a
        .quad   0xca9c1feb6a9949b8, 0xacc4f725e8418075
        .quad   0xa06f7d16e2988c27, 0xd6a37581dc50be78
        .quad   0x94f90b08a2645e71, 0x5a729fae03f34d9c
        .quad   0xa9e58648f0c7f6f6, 0xa8bbdf066d9439b7
        .quad   0x7ed80ed5a4bae0f6, 0x05ee77f72d29e210
        .quad   0x2d2be455c4e3ce1f, 0x624c1203754763ad
        .quad   0x790fb28a107092b0, 0x7853be8b06bcc727
        .quad   0x1a28d60b5d699844, 0xebd5dc8e34e641f6
        .quad   0x30ea29fbed3750d9, 0x0899c00b195acde5
        .quad   0xca580328cafffa3c, 0xe17c5d27b16bef15
        .quad   0xf2c7dab5f8a0fb3f, 0xe09d8d05c5904a75
        .quad   0x8f5b59e4ef115415, 0x50574345047c0198
        .quad   0xb9705296ba06f15d, 0xd45f72ab2d02264d
        .quad   0x612add445c015762, 0x09320cc750ea1995
        .quad   0xf2388b86cf59d82a, 0x3f0796291e82ca01
        .quad   0xd27c61bd2aa63505, 0x71f501ba6f69b767
        .quad   0x33c992b4405a2c63, 0x71c484dcd4f4c5ce
        .quad   0xe2a33e965fe7c28c, 0x57f5c7796965ac9f
        .quad   0xc24fccf6916927cf, 0x857961e4b8ebfa30
        .quad   0x8f402957b67ac775, 0xf7eb6ba584e5b505
        .quad   0xe093dd70b2ae5c94, 0x146d4a8dc279be5d
        .quad   0x221c035d8d346557, 0x36a89fe2fbc90472
        .quad   0x1fc68bbda8d05174, 0xed7024729f0b9812
        .quad   0x2b5005a9cc792fc2, 0xe1120222abdbdc42
        .quad   0x640586290ab93544, 0x28c197f30d5d3ae3
        .quad   0x2371cf6daa586f90, 0x2ead74b520d6c8d1
        .quad   0x933c94589c30c730, 0xb14febe5122105ae
        .quad   0xc024f22b5b7d728d, 0xd6b1d489e3a80493
        .quad   0xe14982af0ae1acfe, 0x181de2c4989af87a
        .quad   0x2a77fe5c6b72cae8, 0xdb53f85e635f53f8
        .quad   0x3bd874ceb0b5e7a8, 0x9c96a238259f7681
        .quad   0x75e02577617e60e6, 0x1ed7a605160c516e
        .quad   0xae9f41ea429b2d7e, 0x822612a019e6df90
        .quad   0xc2c5a3a5c407eb18, 0x5b644f14417246de
        .quad   0xadcb7c73926a36e6, 0x118a0bb06c99ba50
        .quad   0xef286c9aa2b688f0, 0x5e5ecc7e04fe7c73
        .quad   0x905e8ce0d3ae98e0, 0x5e43239102b65ee5
        .quad   0xf1d2e1c88c7a2128, 0xe6fff5761cffe0a6
        .quad   0x8f9d5d85b6d52972, 0x527b769372385c2b
        .quad   0x63ba6b9cba589084, 0x2191f8eea183cc20
        .quad   0x48d0634cd672656b, 0x163b57f587539f0e
        .quad   0x90f5e5f73ae4607b, 0x1643acfacf4d28ce
        .quad   0xcaad530709a19439, 0xb6c32ca5469b09b0
        .quad   0xdfb2b58bcf51dcd2, 0x4e2bf1baef4695ac
        .quad   0x56b13890771c2f0a, 0x7eef770d6476d7ff
        .quad   0x64ad3f4b8624a641, 0x985f8544231d8888
        .quad   0xb721c1c00b4bb72b, 0xdaa22fa86d47bd38
        .quad   0xa3c515e976a6762f, 0xb3409569335b519c
        .quad   0xac0c1b3fc17da3d6, 0x477a4c85cfcc6b7a
        .quad   0xb3e5e47d8ebe17b7, 0x9cf07909890009ab
        .quad   0xdd1cf2d68d843dc1, 0x48f7ca8ee50341e5
        .quad   0xfabb688b88afff43, 0x188d40b36e136e6a
        .quad   0x58d22b0f83f3e91f, 0x2ed5a485a8abc416
        .quad   0x389dae9dce0f5937, 0x3632897cd67aef02
        .quad   0xa19fe3b4d91ca6f9, 0x859a094a25b39de1
        .quad   0x91f015354c5ea2c8, 0x8856c58b6d0f5064
        .quad   0x46af8ae7f9cc5c18, 0x9a783d888700c9fb
        .quad   0x1bf72fbc3d1c6c8e, 0xf6d47df7e706cb24
        .quad   0xd34c3f54a736ccbd, 0x9baca06c1c7b6951
        .quad   0x5a59073648e08d13, 0xd3592fac50b4e394
        .quad   0xf140b5f23fcec85c, 0x0027001eeeb7d355
        .quad   0x680f87410cc529bb, 0xca81175bac278705
        .quad   0xb474dee26f54f11d, 0x2cebfe27600f2b2e
        .quad   0xc072b7825781066e, 0x8bfb9552db3718b2
        .quad   0x170cceeb8fea40ba, 0x0be9df68fd3ecbe4
        .quad   0x97a982631a383fed, 0xc68c00b0dc8ad746
        .quad   0xc024f5575ae7a948, 0x18fb5e3d27b59ea5
        .quad   0xb9f63afa89cc48f3, 0xbedbba5cf1dcae30
        .quad   0x39df95819879518a, 0x7a0688eaae91a65f
        .quad   0x1b08a93ca09b4870, 0xd9b926fd6b55045a
        .quad   0xb40d44e6ba12890d, 0xf57978493b94f2c5
        .quad   0x3750a85d4069650d, 0x3f1a9dbbde35bc59
        .quad   0x58ba553235443f31, 0xc084383e51d157e1
        .quad   0x030e5cf60c67a7b5, 0xeb2baaa162d05c45
        .quad   0xed28e029704978d1, 0xeeb416acc9e147fb
        .quad   0xf4282e519567003e, 0x7db219529beb53ad
        .quad   0x56af648453cbe395, 0xfe8759f10212dfc0
        .quad   0x42da2e59fdb14db2, 0x786edacd796b6efd
        .quad   0x8f623edb1cfce2ea, 0xb7ab8cd9ce5e0f8b
        .quad   0x4f9b74396a7b47ae, 0xd237a5e896f036f0
        .quad   0x38660ba3bcbc46b3, 0xec10265050db7adc
        .quad   0x41d07c4e068c230f, 0x2f35716e6eb7b0b6
        .quad   0x9fa46cdea1b10fb0, 0x9e86211a475f18fd
        .quad   0xf5f709ea8af3fae4, 0x8144fcb79c6b19e9
        .quad   0x18d15cdb9fe23e6c, 0x6a6bdefd36c7159c
        .quad   0x80c31823c8aedd1d, 0x3d26aa1806b38098
        .quad   0x43472c5a615cde5f, 0xc120475f0a1c1281
        .quad   0xc19ccd605afa9784, 0xe0de23f33d9ea6d0
        .quad   0x282c3b05053e9d9f, 0xa4f2a88a554c6d85
        .quad   0x882430d7cda02275, 0xce501a9fff9eaee6
        .quad   0xeb70e27a31565072, 0x9640fd19ec6e17a9
        .quad   0x0f3d21de6e2e5930, 0xb743eac434f3c8f8
        .quad   0x2beef5de0e9872f0, 0xf82ddec2a8916260
        .quad   0x069fe1b5120534c7, 0x1de3d8e6c4cc9b0b
        .quad   0x0c1dd83c0e6d8801, 0x0c29935cd7dfb0c7
        .quad   0x48efe4d79df78c13, 0xc237c100fc1acc7c
        .quad   0x06492571bb59f3c6, 0x0a89ae4967e0cbdc
        .quad   0x03a0c4bddd1b26a8, 0x3461bac6a5748ecd
        .quad   0x39b0c368a54d58d1, 0xe2dc700ed1c001e2
        .quad   0x0651737fcd9c0d6c, 0xc2c218467a9a50f1
        .quad   0x60ac9328f20471ec, 0xe68514482f755b00
        .quad   0x26e4d9071c933939, 0xda58aa49b1edf93b
        .quad   0x655d9384cb18d74e, 0xdd2d495eb67b0e33
        .quad   0xf186cc09ee620c14, 0xb2f2f57ec57fdc67
        .quad   0xa08df90c58357bc0, 0x5b766807add2108d
        .quad   0x64314221a4cfadb1, 0x4094292b52c2c561
        .quad   0xfa1256fa3336fac6, 0xd8e7db129d45ab72
        .quad   0x7f178064fcfbefa0, 0x53c4f9e7b67c80c2
        .quad   0x53bbbb61de7902b5, 0x9f643fc042474f10
        .quad   0xe03ce9020da80ab0, 0x1ffc247420224963
        .quad   0xd6c61bfb296604ec, 0x422ed41dcf1de536
// x planes of table 2
        .quad   0x2925b49cb63a8c33, 0x26b8fea950d84dbd
        .quad   0xfb305688e2ae7f60, 0x193f189cf69d2b24
        .quad   0x1f7ebf566931901e, 0x2ae56a138af15ddb
        .quad   0x44233a0c380543c0, 0xea2bdb6b5e491bfb
        .quad   0x3ad136dc5fff7308, 0xbbabafa757a3d9ba
        .quad   0xfc1d7a5036ef656d, 0xe79ea9c2f27f381a
        .quad   0x9b3d2ca52eff8f17, 0x6c03a1be8b48b0ce
        .quad   0x1328049894a67e8d, 0x9d39fa21002a11bd
        .quad   0x3d05e2663fc14425, 0xbb8aa5cf1aaf6d83
        .quad   0xdcea3eef310a2718, 0x5e4eafbf0519060f
        .quad   0x33d82399a1841f47, 0xa4fe999a9c62f88f
        .quad   0x9c335047bcafcb38, 0x379386bc2b2b5102
        .quad   0x562bbc423a56a479, 0x4e14da5b5322efac
        .quad   0xcaf9259fc074e429, 0x1c377b5b6c0589ff
        .quad   0x00e4c75df6b02a0c, 0xdaf7253741ffb50f
        .quad   0x00752bd2c29ebb83, 0xfa0ac862db70a637
        .quad   0xe23fbfe727ef0b1c, 0x0b9ee56a8a47b029
        .quad   0x1e5aef51fab0298d, 0x05aa47b532f30e7e
        .quad   0x10a96a991bf30a5b, 0xe7b972ae73780811
        .quad   0x2e62250d964524c6, 0x17311c68cfe2f860
        .quad   0xb59ff569f47c5ee6, 0x3dbea1c8675726f5
        .quad   0x03ef2c1918328806, 0x1411fd46d20866e5
        .quad   0x3a730409f367c4e6, 0xe346d4d22ce4fa2e
        .quad   0xe2adac86516e74df, 0x21d05da1891b7391
        .quad   0xe7c6ee0631457595, 0xff39c28131b8cfc8
        .quad   0xe8b46e57d41c5db3, 0xfc122e76a5143e07
        .quad   0x5c2b971f3f972c46, 0xe56a0b6d3374f45b
        .quad   0x7c6d8bd27fb6c972, 0x65558786db71c606
        .quad   0xbcbb25f53e38b65c, 0x244410273c929dc7
        .quad   0xf788600619dfbdf2, 0xc8f6b6c1c528a866
        .quad   0x37c3aa77a3ff4ea3, 0x9cf88714e80f51b3
        .quad   0xaabc8c947ee80e28, 0x24a1f4017d16c55d
        .quad   0xec6d74b217d38bb3, 0x2b8301ddaf793840
        .quad   0xd6ce923d1f4cff85, 0xf864902b12e8363c
        .quad   0xadb4b1262638ad8f, 0x33c078b6a91e44ce
        .quad   0x7d0db9d83e66250b, 0x451b98d8b6f1c123
        .quad   0xe341ee90ffae42c1, 0x009c3cf4e1f31690
        .quad   0xf3522eb03a6364ff, 0x0ae123b07b142733
        .quad   0xd47ebce321da37be, 0xfbdde9a53ff1210d
        .quad   0xfee204a8de0eb1bf, 0x80fa956ce84976d6
        .quad   0xb03ec65c8fa6b922, 0x4afa16cafa3ff1a2
        .quad   0xceaadd680a43e936, 0x93a3fc97eb05fb1b
        .quad   0x8fdae5a4f0194209, 0x9e331e4898d2043e
        .quad   0x75d9838633310029, 0xa7763b382b95ba9a
        .quad   0x6a43e2744ffcd4de, 0x7218f376a00ea8f6
        .quad   0x2e5b26e063189b3c, 0xb2dcee2f8be553f5
        .quad   0xc1a4b1cee981d298, 0x87ab7dc7cb6a14b4
        .quad   0x4317ebea59e885bb, 0x9b09ce1b5e37a9f7
        .quad   0x63476d31693c0b88, 0xd2fde1bdb85bbc7f
        .quad   0x81a73fdcd1f7d19e, 0x29f9f18b294629ef
        .quad   0xf1a1186664b38aa0, 0xd625e47bc18e6d7a
        .quad   0xa6b8bab3afb45eef, 0x11314f9fa9248117
        .quad   0xb17cc6f29ecbabbe, 0xe75c15ff95f286bd
        .quad   0x8f80d0aa99568745, 0x967a4649f1a25773
        .quad   0x51a0d49e1abc1c42, 0xcf2832e160337f11
        .quad   0x867300ba0b15c1b6, 0x19382a1544e3da4b
        .quad   0x7484b044d5f897cb, 0x82b89fa2b02de015
        .quad   0xaa45027153d605e2, 0xb7310dec15295c2f
        .quad   0x3fbc433311c8ceab, 0x8707c7325a889b88
        .quad   0xb914ef08adb71bd7, 0x63c73a3108691c36
        .quad   0x64076978eb41245a, 0xbb5fb61b49a962f2
        .quad   0x6c63a703eb1675bd, 0xec4a7bb867a352f6
        .quad   0xd4a6b130805e65ed, 0x8cdb7a2e85fc209b
        .quad   0xba3e6ecfdd56011c, 0x175f70b2ea0f6a2b
        .quad   0xeafd3ae6497f61d7, 0x8743165452243cd6
        .quad   0xe2a47bc4d3c3acf3, 0xbce1950f463a9ca0
        .quad   0x3cf2fff44ff901f1, 0x6523171956da702d
        .quad   0x86e4ea2072c88e71, 0x50028fdbd711c512
        .quad   0xa2a91a942770f33e, 0x2a909fb554822b4a
        .quad   0xf50fd57dfab1b046, 0xc31aae8153e33947
        .quad   0x1d3a2b3b407f712a, 0x3762e56926430cb7
        .quad   0x1c7aa5a8fbb38fc7, 0x5895e1438434942a
        .quad   0x8ca351d49932da29, 0x90901f50fe0e548f
        .quad   0x4f76436862fcb35b, 0x4bfe409dae1ee501
        .quad   0x577ad9b9cf02eee5, 0x0b9cf22b924d3df5
        .quad   0xc1d59ba6977793eb, 0x0168647ba1191479
        .quad   0xdbbaaddd10e5a0f1, 0xebe64a32c2b1b37f
        .quad   0x206ebd9c90ee6a8e, 0x60505cfb54b1c769
        .quad   0x66d2eb738d22caf0, 0xf9dbf87d9ce5ac73
        .quad   0x4df8949bf957c95a, 0x58ebea7b6a33feb2
        .quad   0x3369c57fe0a5a2c9, 0x3cbe007a752448d5
        .quad   0x3e66774153d9c000, 0x23b9cf246ceb10df
        .quad   0x46d3de366e159730, 0x9c9196ccae05a2ab
        .quad   0x52b25f46b3275011, 0x9fe240490afc5268
        .quad   0x2272e03699388869, 0xe5e4f41040749306
        .quad   0x42d3753d8ade253a, 0x3279c0758fea45f9
        .quad   0x583070ba4cd52bca, 0x426be484f09c0bac
        .quad   0x060db30c28ca3d91, 0x12cfd75dab59f157
        .quad   0x0eb8b495cd429ce5, 0x234efe9fc94b4e50
        .quad   0x35a3a27562e922f9, 0x38cd9442b3d6f2a9
        .quad   0x5c7a410288d84f4c, 0xf793f28f6f79bbf5
        .quad   0x309439f07c45f9cf, 0xecb5545617b6e381
        .quad   0xa0b931adc557c9ee, 0xb24909a6052c58f0
        .quad   0xc631288f9784b8a9, 0x1e44196a03a82559
        .quad   0x37d817513fe24356, 0x4a505ace64869b87
        .quad   0xecce8e58ddbf8af8, 0xb5355a77b59874d4
        .quad   0x8741a0158d6a925b, 0x08019a0de8858ea7
        .quad   0x4a2abd62d0b543fe, 0x5b5d210792bf14e9
        .quad   0xe474e5fc719fb361, 0x8d2f3e229bddf256
        .quad   0xe7aef0b548dbb026, 0x74427048d441ac8a
        .quad   0x6777e981d020ecba, 0x184412491cbfec6b
        .quad   0x95c514d5eff52987, 0xf2691c2850cea267
        .quad   0xe882979c4a1fe889, 0x775cd260a97e5edc
        .quad   0x04da9d5c25b6d824, 0xa791e7f49eff1ef9
        .quad   0x81ed47772c3df3c4, 0x74ebb30d11b9160b
        .quad   0x7dbfbfe0ebd65756, 0xfa3d182204a608c2
        .quad   0xf0f6ff6253c6542e, 0x202eedd949093674
        .quad   0x71a6dd3461e62d35, 0xed81c62e29d9ef30
        .quad   0xa45d2afc93ebffb7, 0xe2b652c26fd56c40
        .quad   0x429a769cfcead632, 0xb639791055ccf826
        .quad   0x2ba0a7e67a1b035c, 0x63b8642dc9c8e722
        .quad   0x7c8772e0bda89e29, 0xe8f0c7e1eb8b22c1
        .quad   0xc6696dbc87d6c473, 0x7617f2757529ec9e
        .quad   0x1fa7ab7f9777617d, 0x6e2b52a76e4e4ec1
        .quad   0xd598eea8d216a567, 0x9c11bfad4695c255
        .quad   0x34afbf04b0993fcc, 0x95c72e42e1694968
        .quad   0x52e214de278b3035, 0x697ccc631cc40952
        .quad   0x7729f26c0abf0ea2, 0x2b6ee6449d436cfd
        .quad   0x57841323458f6724, 0xcfc423d98c7d937b
        .quad   0x3bb6a0fe91e063bc, 0x570998c2c7a47a8e
        .quad   0x423cb4e7e428b5b3, 0xb50b33dcb18f0671
        .quad   0xa2a75bfd4bf2473b, 0xeb706d198a0e5e22
        .quad   0x88adccea33833f0b, 0xb26039ee5c356cfe
        .quad   0xb10f358c34f56a51, 0x89baf5227ff607ef
        .quad   0x0bafe43b357f9181, 0xa7490ae575858caf
        .quad   0xb8bac65b92d7f23f, 0x290aef4c10c6e338
        .quad   0x9565cae043f1bc0d, 0x4d5ff8adf15130a0
        .quad   0x9678c3776a25c854, 0xa8e8904f4c53aafb
        .quad   0xcc2ea2c32619f384, 0xf830ced45941e586
        .quad   0x64e9a9ff48d4f2cd, 0x7e70a1549bae146c
        .quad   0x71f7626715b47f89, 0xcedf8d8a5da02265
        .quad   0x40ccffcfbef6efb5, 0xa299bd8c3c7611f6
        .quad   0x01c07c6a1f6a4527, 0x7e2553ab5a97d5d4
        .quad   0xe962b00a5341deb5, 0xac8ecf5a8ed4639b
        .quad   0x248f2172a4816904, 0xc4bc8af7de3e2487
        .quad   0x05d34d382ae2dd23, 0x7ba13a68d50990dd
        .quad   0x9098c5b7b5878fb1, 0x6ac9c798169e3598
        .quad   0x545225ef7b77fbf6, 0x1338218a3f17ba26
        .quad   0xcc7203e97585a012, 0x80d50c4e8baf2f91
        .quad   0x96c22ac3b3510105, 0x6dd8707c899ce8c5
        .quad   0x65a5fe24a9a250c6, 0x7ef0ddd7a7d3ca8d
        .quad   0xe6c061b2ce2658bf, 0xd714e6083dd589a6
        .quad   0x22892745bb28b3de, 0xe761cf86b51f4f2e
        .quad   0xb22555ca6d5675d5, 0xe79a6a32e3cb1e1e
        .quad   0xc6de503b8b931fc8, 0xc25ea15bdfa51e11
        .quad   0x428aca7cfafcec66, 0x4446ed4f0e6585c1
        .quad   0x63045bd6f2e497d5, 0x7ee4a10b7bda7575
        .quad   0x9841a59cb3d3e36e, 0x358365d586a73cb4
        .quad   0xb354d747c616c513, 0x71d96a183f07b014
        .quad   0xbd4a712c62a45b00, 0x5f303de03803db9c
        .quad   0xa7a1ed44ec33f09e, 0x80eb11967ccdba3d
        .quad   0x547615c5c376f69b, 0xe4ea2d3f2d1064f0
        .quad   0x783703d77b8ea299, 0xfb0296507d419913
        .quad   0x94abbfb521a19084, 0xd9f834240fc7c9d7
        .quad   0x13311e2d952ecba0, 0xad7f7f2162e21afc
        .quad   0x23d3733e5ae65b0a, 0x0361e82fe434d99b
        .quad   0xf379daae9b663bfa, 0xa3efbb685f3bbf0f
        .quad   0x458f25c4e49ca118, 0x4d63239d35e52a8b
        .quad   0x40e7c88ba1e8cbc7, 0xae9e7bcff1bb7c92
        .quad   0xabfe81e8dcb7d3a8, 0xd31dca29572f0de8
        .quad   0xfd7c90962d19d54e, 0x00ede9107d517541
        .quad   0xa9a5f946be1a809b, 0x7af528c1c6873269
        .quad   0xd571e3e026bc3c4c, 0xda031a7ab354f037
        .quad   0x5e2b1b14f7e00f71, 0xf3e3606b2e76050a
        .quad   0x7202b30d9f5b01dc, 0x31e1dd5d649c9fa9
        .quad   0x3ba5bee175855511, 0x045e3821801d8619
        .quad   0x095c0c2c259e7bf6, 0x7fbf2f404a677a29
        .quad   0x6b21ebadf0a5650e, 0x0e1181183f8704a2
        .quad   0x6c87e0e4c116d824, 0x4675496746b778f5
        .quad   0x5d3fe1103649bb2a, 0xe815e213e966ecbb
        .quad   0xe1bda26e654b8c98, 0x2a9730eeb00c699c
        .quad   0x136a53839e2e32f5, 0x165f95f13205888f
        .quad   0xadba756da50eac3b, 0x47867d83ea4422e7
        .quad   0x6f45ef4d6a63e6e4, 0x39763f9743c5c8a8
        .quad   0x745645f3ff36fae2, 0xb215a9d89c3801a2
        .quad   0x367cbb1244bab85e, 0xbc4786288b468cf1
        .quad   0x1c5be5fcbce9d161, 0x9845a3532df0fe37
        .quad   0x3e27e1509d8d2bb2, 0x27452788387f94b3
        .quad   0x105bfac35e3790bf, 0x51f59c4fc0354b84
        .quad   0x7bfbf16ba985c93f, 0x15abb2a6be1f124f
        .quad   0x40eb5adedd09c637, 0x4c3d20dfdc18d671
        .quad   0xaecec36e66c87ce2, 0xf00537c988034def
        .quad   0x82191e66e53edff2, 0xeb0982237cc9de4e
        .quad   0x4b78652909b205f6, 0x2abcde576bc61054
        .quad   0xd25e08fb0b0e8e71, 0x7330d62f0de659e5
        .quad   0x0df3b655756b147d, 0x8fe3ca0d97d4d5ec
        .quad   0xea37b876e6d83211, 0xec847bc16ecdabf4
        .quad   0xc0359bf60d6cd056, 0x9c9c17088557397e
        .quad   0x79e497e21cefe551, 0xd824134dcc42b3f1
        .quad   0x8c6a1b1c18cd0eeb, 0x99ef8cbff218d9a2
        .quad   0x0cb9aac0b30a7199, 0xaede5f2948fdee7b
        .quad   0xc71f4fa15a3dd2ff, 0x7555e795978f70b3
        .quad   0x8598148ca4fb35e9, 0xb1035fc197566578
        .quad   0x78a822b25f232d13, 0x789c1d43ebc5fc88
        .quad   0x4d57690ba1fb6f2e, 0xdff38bb644fb30bd
        .quad   0xe63867ea165f29ed, 0xc7c0b582153027a7
        .quad   0xd48302aa21378853, 0x4c4b279014135977
        .quad   0xae04c5b1812eb705, 0xb8fdb8b8a8a1d0d6
        .quad   0x0908bd6b4b053b6f, 0xaba6daa6bfcd3b72
        .quad   0x1af78952787b5022, 0x5108c452084b6d1b
        .quad   0xbc1f41ed179781e4, 0x726f0da0d82a4c89
        .quad   0x75ed5c363f8df6c4, 0x23157fe67a3fd22c
        .quad   0xca25987ed1ba6877, 0xfd2e2f9bb897a754
        .quad   0x2e8e010c3149051d, 0x18692cc98b0b3158
        .quad   0x8f0440eb3098b645, 0xa0db9734d126e652
        .quad   0x9094332c11353875, 0x0afe0a44ba53d559
        .quad   0xaec85f366550a907, 0xe83791b978b16c8a
        .quad   0xbaa464894366e209, 0xfafb8379744ad9cf
        .quad   0x2a9502be7cb9a226, 0x17706e23d0759e8e
        .quad   0xafc8b1cd4273e295, 0x4f9cdb82d8ff865e
        .quad   0x094cff15e501c753, 0x66b02e0e51370bc9
        .quad   0x215fe75d2c0d44b2, 0xbf7d027fe7af28b9
        .quad   0x03f67e244e0de68d, 0xc0d8087a8ca4487a
        .quad   0xa7e29cee8c584587, 0x0e87a019ed4657ab
        .quad   0xd11057b2551d40e0, 0x074b202edb7a2a09
        .quad   0xfa21998aafad6467, 0xa585210096160472
        .quad   0x211756957bf703c7, 0xd0c2df0947f08ae1
        .quad   0x32cc27fa2d566979, 0x5e2fa1e9c4d2b4b8
        .quad   0x9f7167af04be1f48, 0x3147c128c9c009f4
        .quad   0x61512995a5bcbeaf, 0x0d4565d515b88e97
        .quad   0xacf500a084ad5d22, 0x9ffbf288bb7ca31c
        .quad   0xc2b29fefb3be59af, 0xbd90fe49d7c8aa11
        .quad   0x1b106a550853fd35, 0x7230d6b7fea89ae6
        .quad   0x8b45894a6c1f8ddf, 0x3d2a38341e9c5f10
        .quad   0x685558c2c8730f95, 0xffb6125294d85a21
        .quad   0x4ebf44eecfd65699, 0xac27060eae207351
        .quad   0x11743f4184e72b8a, 0xbf1394614fd6deeb
        .quad   0x86b09bc1fad96d64, 0x554d460362f237e4
        .quad   0x280cbbd56f799230, 0x4b095a8ea5bb7390
        .quad   0x5dff2ead6275fd6c, 0x3635aed18133a6c6
        .quad   0x450b1b7c1eb2816d, 0xa74b3566cdef86be
        .quad   0x0a1e4cbb3eb9fc53, 0xe530ee7fd2a8d80e
        .quad   0x4c6e09762a4866ed, 0x5abed0a956ac373d
        .quad   0x553ac57d5bf0fca6, 0x5b48f95b75aa4dea
        .quad   0x271680eec49fbb0d, 0xf69bf7879d091d86
        .quad   0x19f407a8cc9119fe, 0x3b8a0a26979132ff
        .quad   0xdbf7a14c52be5477, 0xf73316049f8d84e4
        .quad   0x86a3ba9dd2a49221, 0xbe8c4cd16de24975
        .quad   0xe1e1e09c011dc837, 0xaeed693740d73ae0
        .quad   0x34362aed40dcd2bb, 0x031a9661213f6e08
        .quad   0x329a216ec829d57e, 0xef716fee2193f27d
        .quad   0x8371f1a27be10f4d, 0xd830196019f07583
        .quad   0x26c29b4302fd16d6, 0x7a2694e3985ac9d2
        .quad   0xe8dcc9854739a6b7, 0x4ac9f20e7444f781
        .quad   0xc91b25d5d520066d, 0x02130e911a3e072e
        .quad   0x7d1cfebe8ea211d0, 0xd7d2f7a85b2cea1f
        .quad   0xd619a9cd31f52044, 0x79a2d1e73f271130
        .quad   0x0a82752c746548aa, 0x88cc9350df0733df
        .quad   0xf206cabdab99978c, 0x7c734d431a41a497
        .quad   0x37e8040c2fb01778, 0xdf75ca0debf5cf38
        .quad   0x8636c261a64613d5, 0xf6b3fbf609118dc3
        .quad   0x18f613112455ca78, 0x99a9d330542ae775
        .quad   0x15eb275f9d46088e, 0x138073071c7c34aa
        .quad   0x169a51b7396d4603, 0x8399fb815efe94eb
        .quad   0xa8b69092d7918e14, 0xda811221a49dbc58
        .quad   0x83537a53562e09b4, 0xdd7393cde2fbc043
// x planes of table 3
        .quad   0x7263149110498389, 0x9ed3cb8446f17903
        .quad   0x1532286bd4ca20c9, 0x24b87b48ad89a4d4
        .quad   0xf4868985991db11e, 0x6ec7b69db138c29f
        .quad   0xfdab02ce432ce6ba, 0xd28990fdef28dd9c
        .quad   0x1b45e435a5b05b76, 0x1e81fd3faa3030c7
        .quad   0x7f2a7ad6f8d06f94, 0x282acf41b5f3fc80
        .quad   0xc819cad25b08f54e, 0x79d54309dc6d2cd8
        .quad   0x9e9610b7fae18b27, 0xf8e878f1322b2f32
        .quad   0x13821fca9bd53b40, 0x97b03661e0739042
        .quad   0x2fd5af648da5636f, 0x8c3d70f73280ac65
        .quad   0x279d59ab014b7ba4, 0x244f8cf87b59017b
        .quad   0x46c78eb5dd787bbd, 0x0c0726b3ee88f53d
        .quad   0x73f964ba1110a613, 0x3b1d97e838818fa5
        .quad   0x22b17d16367b1ef9, 0xe1eba537169849bf
        .quad   0x39229dc7d22f2edb, 0xc7f439bec6171126
        .quad   0x32a243ab29a9075f, 0x56a5e9fd50153842
        .quad   0xa23307967d1f244e, 0x4cfa6b997e3b774b
        .quad   0xf7b8aaaef471f19a, 0xff3e0d735b2d91ad
        .quad   0x3a311071f23e7517, 0xbfe2a4b9d80d431a
        .quad   0x75e51d020d0bc293, 0x42e65fa11e57918e
        .quad   0xf19cea2192bc8b3c, 0x12b75c279175437e
        .quad   0xe2883deab3111973, 0x5fdc553878814590
        .quad   0xe2a0ed4155725944, 0x032598912e3fb884
        .quad   0x3b1d5a7a5feee7ad, 0x5df7e21be0ae327a
        .quad   0xfd8e4ccacd4dd3a3, 0x7827831ab0c0e293
        .quad   0x95e9e584ceeb54c4, 0xa9932cfb1ab8eb06
        .quad   0xec5bb24d82d62324, 0xc66f391a581fc875
        .quad   0x01544ede7eec88e6, 0xa3cdaa320b5b0ad8
        .quad   0x8ea663cf6503e065, 0x271d511d5aa1d857
        .quad   0x3ce1f4f4829b5eda, 0x55bb54e46d0f849a
        .quad   0xf7fbb22419edeabe, 0x1691e8424fbf8bb0
        .quad   0x1d49eff02973d300, 0x0daf061d156c1c61
        .quad   0xf10c705944290397, 0x66b12e5b3552e4c1
        .quad   0x2a2728dffca86e55, 0xb7369c9de44e2988
        .quad   0x97b7848c272bc645, 0x162e6d354aa7f72b
        .quad   0x348b784830644cc2, 0x35430da45b822670
        .quad   0xaf01d7a29f556fcc, 0xff1fc77f22739ada
        .quad   0x7f22ff97542ade1c, 0x95109d3c72f28ab1
        .quad   0x71ed709c462e65a9, 0x29d2013e7c3875b9
        .quad   0xfe47e7699dd9cf99, 0x8518c930c7300106
        .quad   0x750a198ffe19778f, 0xef7539996f42460f
        .quad   0x6b3ef3d7ee09c4d1, 0x372603a345157782
        .quad   0x08850679553a2e0b, 0x037816f8abfb1a7f
        .quad   0x9bd269c3e2507602, 0xad6e28644fb7380a
        .quad   0x8d7a75452978cf16, 0x46720c15c5bc0873
        .quad   0x836c9c0de62533c0, 0xfb25bf7007b1b805
        .quad   0x155233ef48053e24, 0x2d44a6577d023ade
        .quad   0xda22df9e52761753, 0x73d0d9ddf7afb39c
        .quad   0xd83cf4b2f483deee, 0x2e5c36d5fa01cf5e
        .quad   0x84960b04ccc9a2ca, 0x547425293e1431bc
        .quad   0x003f73a72f7474c5, 0xd4449389f6f015b4
        .quad   0x1cbb6498fff26acf, 0xfe2157bfc0c98616
        .quad   0xd91399b3e91ac93a, 0x1e25aa7444b96db6
        .quad   0x6ce6c8fe87228fd5, 0x8cdd8d434d47e24e
        .quad   0x168646cc14a40db0, 0xb6b60dcc017a63bd
        .quad   0x6d76ae5c22f16bc0, 0xe00d1c9dca4536bc
        .quad   0x237f11a286df9b20, 0x501d4b99c2fe9caf
        .quad   0xc902fd88ed090cac, 0x672322184fa32717
        .quad   0x342588a7bda4f5a6, 0xfaf81440a2a58c0c
        .quad   0xd9a0aa555cdb5e59, 0xb0646f73155878e0
        .quad   0x50dbc404038a7dd2, 0x9e1664f0b2517a18
        .quad   0x6e98b7081fa3378b, 0x73186a586364d0ac
        .quad   0x831d681218dfb567, 0x581712bd51f2ffe8
        .quad   0xab95bbc777a7af78, 0x4c66c54f339f91f8
        .quad   0xd4de3946767fa05a, 0xd90b41393a830483
        .quad   0x4adaa98c4d076f36, 0xe41e3268d2550f75
        .quad   0x563c55b3183d0d44, 0xdd89353ad9d13cf5
        .quad   0xa3cbb081a6ea8667, 0x2430f7cd4a3a7484
        .quad   0xd894eed8ef0532b1, 0x44ecd2d3df392baf
        .quad   0x9a3bd1f9b1061617, 0xe5c31861fc3ac995
        .quad   0x4e555cd20ad33ff4, 0xe31c0db1114b5217
        .quad   0x992f08f9b2152538, 0x2afa19a3f2b46677
        .quad   0x8b7077514546e365, 0xaf03a7f71360037e
        .quad   0xe060a6d4ab70ac2c, 0xba2834bf80ddecc3
        .quad   0x5666136d3a57ff0b, 0xac3250d9a58ecfc8
        .quad   0xf5007d378eb5766a, 0xb91795ff47d9634c
        .quad   0x42c8a9bb7fef593f, 0x5dad856debb2ba80
        .quad   0x3b3565c5c1273dd2, 0xd0d54bf73759701e
        .quad   0x265f6974c17f1c73, 0x6227652e3a31d815
        .quad   0x51a2dece8bcece28, 0xc959222c762b2168
        .quad   0x96eeb3acddb3f74d, 0xc82f48d71c64c570
        .quad   0x4a013eae7997bc59, 0x7a99f795db2ab353
        .quad   0x4dd6384bedd54b8a, 0xb6e19ebdcd6b1339
        .quad   0xbcd2bf732093faa5, 0xac5a3b31d9950e25
        .quad   0x10bb481a50af90a7, 0x640b3f3b81723bf7
        .quad   0xf14052d8d0a2753d, 0x29102313bb43e72d
        .quad   0x6ca91ce70771b4f7, 0xd96e5735f94300ca
        .quad   0x8988b35e9d86912e, 0xb3ccdc3ac34f707d
        .quad   0x1b616b35a86ad2d1, 0x218860b23768f58b
        .quad   0x1db0fe047f0f50b0, 0xec7dca0c6855d2bb
        .quad   0xe829cbf275c98b96, 0x66a19312cfb64c8d
        .quad   0x4e858891f29fbb95, 0x5ab8790aa97e8c78
        .quad   0x6a996f5fcfc07797, 0x6a70a789e2e52d1b
        .quad   0xe31f77d9a84997e4, 0x5061d18d5875342b
        .quad   0xa129360b411e8af5, 0x2f27b40621e50828
        .quad   0x7ebff91ba079ba3f, 0xe12ccf116d3e5085
        .quad   0xd87f8367c1ab5017, 0x3f0948ed86bc8460
        .quad   0x1123a361e8c2da49, 0x3f0fe4d244193975
        .quad   0x2014b2ad1ad18f25, 0xc93b7111bc27aaf8
        .quad   0xd55ee18df05c4336, 0x4864958cf4180436
        .quad   0xb427d28f5efa4296, 0x444e7ca3ac1138c9
        .quad   0xe5fb07dab3177be8, 0x7f2195df60279070
        .quad   0xb2ff0ca7ad6bcc18, 0x7ac70ff3b89b43ff
        .quad   0xff4102974269be0e, 0xba72197c59a11b51
        .quad   0xa370ed844163fde4, 0x0099f00d78da21ef
        .quad   0x0382bb713adcd784, 0xd796a432d96df68a
        .quad   0x59dfd2b89f09b681, 0xc7ad84d8b400a5bd
        .quad   0xc59830d0cab44d96, 0x2d103811addc74ce
        .quad   0xc25699fb57810966, 0x5cb863c424c6acdf
        .quad   0x46ba1dbdecf6542a, 0x16397c3d0b4cf012
        .quad   0x8d8647eff7a22547, 0x07ff614339731163
        .quad   0xf2ae775a1f86dfba, 0x6778f7a0fb4e76b2
        .quad   0xb0de64850d51f91a, 0x2e9c97582bc3ab9d
        .quad   0xce33a1f3c43f8307, 0x77cf3c962b303a7b
        .quad   0x7f5b7af29526913a, 0x6e268ddbc7f5afce
        .quad   0x1cba748f5ad89121, 0x87219a62e210230c
        .quad   0xcf38c503db4b45c3, 0x335d06759ffd6480
        .quad   0x3596dbdeda116152, 0x43c178f0d29b519b
        .quad   0x80957274a62662cc, 0x0f20e41dd1a06ea9
        .quad   0xa102d54fb5772293, 0x847e2c3e2bbced27
        .quad   0xc51a75c4e527d412, 0x78601848a60cd43c
        .quad   0x7e7ecdbc4381a3c2, 0x8f54e9a1b44c7c7a
        .quad   0x7a8e220e831a18a2, 0x0916a8ce2dd3fa4f
        .quad   0xf08ba6f34af479d9, 0x0644190b8403c4ba
        .quad   0x679bb052a88e7b8f, 0x4f8e9189a1be4630
        .quad   0xead6d08e150e4938, 0x2f8e52be1c1094e0
        .quad   0xb067996b3f367bfc, 0xef79bf8c09722a14
        .quad   0xd3aa73f9a36e2a03, 0xfbd3707f1bcf46f3
        .quad   0x014c3d83d122bf48, 0xa6502cbdafa89952
        .quad   0x0876ec3c38c46ba3, 0x77f8b823fd1aa249
        .quad   0x9df971ae1ca14183, 0xc8e3b38f90dff34d
        .quad   0xc244be0a8034c85d, 0x70219b83a178b438
        .quad   0x9bddb9c24ee43fc9, 0x1fd2c5705f1c5ad3
        .quad   0xaf097f28f8896521, 0x72a86c41488a055d
        .quad   0x273123a4b7257420, 0xbc3c8553e406e156
        .quad   0x749e030b3f1b233b, 0x0c147ce068faaaac
        .quad   0x5cd38ea2db7634d3, 0x240c8c21460b3c40
        .quad   0x5620a756caf22c11, 0x17d3ebf7eed1442a
        .quad   0x4b2e17778ac17bf9, 0x77d52242cd302b46
        .quad   0x01084fa6c878b7a5, 0xb040d6ffdecf24f5
        .quad   0xf9feffeffb5bd239, 0x63dad311ee204cf4
        .quad   0x4cff47f679e1fdc8, 0x7de0cee667059612
        .quad   0x67c91fa0c41cfccf, 0x351158d833b57d3f
        .quad   0xce8a5e756e4f9ec9, 0xacd9e7dbae94bfaa
        .quad   0x4b4cb31199b98311, 0x32933731062fbb0b
        .quad   0x65ead9850f645edf, 0x393dc50e681c927c
        .quad   0x08339a86ea69d1c5, 0x5b40ed0b42a8d554
        .quad   0xd2745ffaab4c0abf, 0x7dda274ad176f684
        .quad   0xdac85b9eef003e34, 0xf48543e016498415
        .quad   0x4d4aae30db358369, 0xfa30c9a462a42587
        .quad   0x764c1ec6ba796b7d, 0x7e608bc139432d25
        .quad   0x54d19dcc42dd9adf, 0x70a32016694480cd
        .quad   0x2cdec0d08a74e38a, 0xc8b0952e915e494b
        .quad   0x75483883deb155d6, 0x6c6915d23ab13a8d
        .quad   0x6779b635a26197f2, 0x56dfb5973816918d
        .quad   0xbfb450326256e60c, 0xf57a468013f63709
        .quad   0x4ca0e90a50433f2e, 0xd7030ecfbe955d38
        .quad   0xe48e35eda3384c18, 0x7616ba2b1e6a593a
        .quad   0xaadf80bd4bc92c69, 0x1cc96a750b08c71b
        .quad   0xeb1afc60dbadfe8f, 0x401933f433c82061
        .quad   0x36525cac424c8d65, 0x202da39b7aac7441
        .quad   0xf2d09ed8c74186e4, 0xa91e197922acac82
        .quad   0x24fdf4dd81e4aeff, 0xa51b26d9a0313fda
        .quad   0xf44200b320f13e8c, 0x2d641e9a454b049b
        .quad   0x2b10c93e2fab18ad, 0x88c7cbd93b10bff2
        .quad   0x635d9179eb479ff2, 0xed248ed7d4066683
        .quad   0x9f4bc40ffb848de7, 0x9c7d7bc078205960
        .quad   0xb446100df2f8dea3, 0x4d193a5d21973674
        .quad   0xf4b5385230f4d8ec, 0xa85cda3af3d9277e
        .quad   0x901f9bd853af3902, 0x65342a0a63ee14e3
        .quad   0x4da3871a8c6a0490, 0xe113e3a9818bba1e
        .quad   0xdc580ab5e9130684, 0xe92eead2fbea1db4
        .quad   0x1379fdb473a62bbb, 0xa53dca8c8543305f
        .quad   0x31fd7c291a88c6a6, 0xd9f6eeaf39913126
        .quad   0x343852918cac481e, 0x90e3cbea164a3c44
        .quad   0xecdf09337813b620, 0xec2f646c28f5e9f7
        .quad   0x1556eede8e8fb64c, 0x76284d5e31834e0f
        .quad   0xce93a80c41e9f851, 0xbe86ee68a8ac01cc
        .quad   0xb6977a0dea6d3b3f, 0xeb1f786eea00444a
        .quad   0xe85f68f7a098a609, 0x6f452be404fd1295
        .quad   0xc8c4e78966fe977e, 0xf5aca03b828479ec
        .quad   0xbf5229b8ab3eb563, 0xac45a4df96379b4a
        .quad   0x4380b383ddb859c5, 0x7f2e86fcb1455831
        .quad   0xdb18fcd09bd6d362, 0xea3ffc95522eb82c
        .quad   0xca825aa52ff8ef88, 0xd862252753b84486
        .quad   0xba2a3eb3a75f9fac, 0xde2bb5ada0dfeff1
        .quad   0x071cd3ed7516bb65, 0x8db9dd4f4e2ccfd3
        .quad   0x75000b76a3ac8711, 0x04683381afda03ec
        .quad   0x2d71736cbfb1537c, 0x8c6c9b32fc35fa34
        .quad   0xe722ddae1292d6c6, 0x16ed766f05a4db40
        .quad   0xf7b5adf8efdbbdbf, 0xd2798decad82454a
        .quad   0x7a50be7896099b7c, 0xaa15b41f30a4e7ea
        .quad   0xdf2234c7118b8713, 0x7037036023d07a2b
        .quad   0x1c464c5bf66acdd7, 0xd1c35149a43b3660
        .quad   0xae534b56b967f97b, 0x47bc62e34c117669
        .quad   0xb85cae826b2a48eb, 0xfc999011178104d8
        .quad   0xfae3c0f8cfd27f0c, 0x54f175457de043a6
        .quad   0x804eaf216ae3515b, 0x00dddeaee20b0f32
        .quad   0x7aea614d5e70364a, 0xe204884b80ad4d11
        .quad   0x5d8627ee6da99779, 0x05a30a7a91326400
        .quad   0x170373c5bd46566b, 0x50a817c654db9934
        .quad   0x23a699c375b1564d, 0xebdbb5a5bc7521cb
        .quad   0xe29368f15e9166dc, 0xec9e2d05cad1da03
        .quad   0x894ace7fd180bd78, 0x611367942dcd87fa
        .quad   0xbcb73680586fb63d, 0xdff1ddd324e9073a
        .quad   0xd06b9d02bac8f2dc, 0x31ac65d64ed5d54d
        .quad   0xbb049c02f0723b83, 0x0c9050c1203f7156
        .quad   0x9297d7d6403cba74, 0x506dd4a78f37dc14
        .quad   0xc60954cfc5fbaaa1, 0xd6ebb722fa81796e
        .quad   0xe1fcfb1a94f10822, 0x02aa9db5025cf3cc
        .quad   0xf26264bb5ed7c084, 0x8fa1c07d6972a89a
        .quad   0xf9d3f7b9e11623fa, 0x184f392c80a3ae66
        .quad   0x33221a0928716a96, 0x18a7b23542938d29
        .quad   0x300ea4da9ab02414, 0xf62209022658501c
        .quad   0x496bcca01f64c1e7, 0x53fa2e5cda290f45
        .quad   0x2eb77ef10e6e7464, 0xfcf2665788391ad3
        .quad   0xc77a3a369d1c7e01, 0xe851648be4a30fbe
        .quad   0xa4706bb90badd8dc, 0x19936ea75b84e02a
        .quad   0x405db8658ce9d6f1, 0x2a80db9a0b581e1e
        .quad   0x02d498b212fb4072, 0x8d3e08258328c288
        .quad   0xaba532d57ce3e9e1, 0xc144222f3065764b
        .quad   0x78a8df139a886161, 0x79ba10d5e824404b
        .quad   0x7173aedf5c86c9b8, 0x987cb11c0128acdd
        .quad   0x65dffddc20d20f2b, 0x844898cc071b4d33
        .quad   0x20add7250500f501, 0x071bd6586d857a7c
        .quad   0x5c5411540fa80932, 0xbdbc5a01f75c42bb
        .quad   0xc74bbe79c41ceff8, 0xb825e876880b6b45
        .quad   0x0564173b12411496, 0x48ded5a99c6e34db
        .quad   0xcb9356ba61adb862, 0x64ea388f8b3f00fa
        .quad   0x71b8f7dc83986239, 0x365fb0350405bff0
        .quad   0xcb51ddac9ca0c700, 0x35b5f600e77f54f5
        .quad   0xb70180c176e02961, 0xf463059027b3aff7
        .quad   0x8f8458f55e12ff5d, 0x3dd024efdaea10a6
        .quad   0xc667f1d2b7595d76, 0x22214737db0645b7
        .quad   0xc48f43f31802d530, 0x9d2ef087cf6ae056
        .quad   0x85be1e1f00bf464a, 0xc8dc66d172b545a7
        .quad   0x156bb7adb77a1520, 0x2b1bf06223232be6
        .quad   0x072b7ab96f625185, 0x62f40dffa0e04ab5
        .quad   0x8a861e0974b89ce0, 0x03e1b69f3d1bb8b8
        .quad   0xaa810ca25cd2fcec, 0xec0815218267954b
        .quad   0x3ccb12b866c9b62a, 0x70dff427835997d9
        .quad   0x9e4135968fdf3a3a, 0xf0a287525246d6a8
        .quad   0x67bb9b980226fe81, 0x292c596859ba2b06
        .quad   0x621543875eeca917, 0x3526c43ff4b4bfbc
        .quad   0xd87836eb51806fbb, 0x6f571297148373fb
        .quad   0xbed702f7d763b299, 0x20ca351f08974ebf
        .quad   0x1f357297c93569bd, 0xd942c178d3e748cc
        .quad   0x90f648f0452b612d, 0x9bf0744f21ad0ee2
        .quad   0x366b7373feb093a4, 0x2d79d12fff32029f
        .quad   0x0a2a86208153de4f, 0x1c9af89f524ecbf6
        .quad   0xfead4a2522942152, 0xddbd5336c532d278
        .quad   0xa8b2bd2140ca121a, 0x2bd9c9d00d90a133
        .quad   0xb12085a6abbb2a1c, 0xc026c1cd8a47477b
        .quad   0x3983156597fdc841, 0x6d8b2c6d4586e455
        .quad   0x23c961680304b4a3, 0x415c05ce1475463c
        .quad   0x97e5f4df3c2cb2dd, 0x02375c656b8684e5
// y planes of table 0
        .quad   0xc001eed0f3fa8d87, 0x6cb49c028ba61cc9
        .quad   0x23d67ea828b62d87, 0x74fec33045fe4e3b
        .quad   0x2717690afd1f3326, 0x54ea3c87b20979ca
        .quad   0x9106dda440b9cd59, 0x4cd18637cd0339a2
        .quad   0xf124e4275b849f04, 0x8848a894ec174d01
        .quad   0xda89096e74c5c592, 0x49f153d25058a411
        .quad   0xc9c2ece7f874dd36, 0x01b840210f73165c
        .quad   0xf8bbac5fdf07f4ec, 0x1d89ea82785f54ed
        .quad   0xdfc77725b1bf4e42, 0xfbd08afceb576a2b
        .quad   0x82e25af44664c134, 0xeaf2b98f33e49317
        .quad   0xf5cfd0d9389c8852, 0x3385ff59eaaa460c
        .quad   0x8ee0be7d4479ba7e, 0x3243fc87c469a489
        .quad   0x31a4bce736c6d3c1, 0x8f1f7c3a648c797d
        .quad   0xbf8695c8ecbdbb5f, 0xdcc9eefe900466f1
        .quad   0x84d10c08494f7c1a, 0xd071ddfd51ff8ff2
        .quad   0x39371ff0cc7592ac, 0xfbf75a83c19f3b46
        .quad   0x2da435354662465a, 0x877f4af8a5a157d3
        .quad   0xbde0acc66859d309, 0xb284b4cce5641894
        .quad   0xd1a13934f62d87c7, 0xc4769475dce1291e
        .quad   0x8a7cd686dd6bace1, 0xe37232a732ea23ec
        .quad   0x7f51850ebfd2b480, 0xc14b092664eb254f
        .quad   0x44fc2e890a967a18, 0xc83df32ead8536df
        .quad   0x46bf94fc3747c5b0, 0x16b46ccc14babe0e
        .quad   0x4c9929ac1acab393, 0x46ff2ba29d071ff9
        .quad   0x4d4a26bc58e7419a, 0xe691c4f4cd7d49c2
        .quad   0xf693569a3f261083, 0x0db2047f9d34ebb3
        .quad   0xd6284e0f88831d0c, 0xc6d623746bb37be6
        .quad   0xe9ff738e53560a97, 0x6aa6354c7dacdfa2
        .quad   0x9cd95bb9c01c3c99, 0x9859eabe936762cd
        .quad   0x4831582d8ba5c419, 0x289a5fae2935efdc
        .quad   0x44b104c4b2268cf9, 0x4a16e07b77558ffd
        .quad   0x8be21ee66ab54afc, 0xd67a4d24eb9a40d8
        .quad   0xf9712996ab48bc00, 0x09ddeae3a0314e6c
        .quad   0x2b2410857224ed5f, 0xe181bba8083520d6
        .quad   0x0ca102e791163e8c, 0xc71a318cba0db4e6
        .quad   0x54c468cf6aaab6c9, 0x66e2f15fa1b3c72f
        .quad   0xc51c098461b146a7, 0x002e122a1bf3e9de
        .quad   0x717405362adbe49f, 0x5054c6fb5b85ca02
        .quad   0x28b08ffcc8b2339b, 0x96aec01505258522
        .quad   0x4953e760b724bb40, 0xf67be1a1cc1c71e3
        .quad   0x3bd3470a35ebb2a4, 0x91f656e63b876bba
        .quad   0x654e213bf61e0622, 0xa53c6fb2973693ab
        .quad   0xc0c6027a62fe7fe9, 0xee064ea48e6dda42
        .quad   0x79bb9710a6e22143, 0x6bd3ab5d1775ac25
        .quad   0x9c4213504d802603, 0x6c398adad5b9b428
        .quad   0x6027b58b9386f24c, 0x4f9eb9dcf7164017
        .quad   0x5e11b13493702437, 0x15199417b9383060
        .quad   0xaff45e6af9c44da6, 0x203b9602b0c2d779
        .quad   0x8a0b73a16731b97b, 0xaeda9ed1aac23efa
        .quad   0x9bafd853f750a406, 0x2b1065beab8f12df
        .quad   0xf8e52cf4206ba868, 0xdae31299eda5f1b2
        .quad   0xe7b4597ccff488c2, 0x9d62b766f23af564
        .quad   0x3e78a54b11e10ca2, 0xb7807f2a032c1f88
        .quad   0x8df188e31f314456, 0x7c9277a458720dcb
        .quad   0xa2c0475684ee5a45, 0x59029f8d64acd01d
        .quad   0x2a2f8d442e047605, 0x35c65b510dc66758
        .quad   0x3e64c344f91be68b, 0x6d890afe87450653
        .quad   0x5ca0e730f38952c0, 0xb6316868d711dd7b
        .quad   0x4c8eac92dc7758bf, 0x7a4a9f2a69f70085
        .quad   0x736149659749b0dc, 0x62358b8e21fbd009
        .quad   0x858e78413f3bce6c, 0x0f170e1000d90a26
        .quad   0x2d8b69261fbe941d, 0xe389eff185900f08
        .quad   0x76ccc88efb94d685, 0x2254f29b675be717
        .quad   0x6c16120cabf2b1fa, 0xc199e4d316c2315e
        .quad   0x64891e1c02c945c3, 0x5c4640fe42e34569
        .quad   0xcc3feaeca3520b98, 0xd49301dc02fcbaff
        .quad   0x3dc0a98239605656, 0x2e682d9131999f13
        .quad   0x4aa9815629bc00ee, 0x67c8ad6f19cd33cb
        .quad   0x2874ec0b7958dad8, 0xbb06d5947ce21bcf
        .quad   0xc7cfa28a4134d0b0, 0x44ca79e2ccf49c29
        .quad   0x6ed38a9676b1ae03, 0x084008286a9851b1
        .quad   0x1e406b02de7aae56, 0x918cb925c3a69ce0
        .quad   0xc84bf1e8107fc5bb, 0x50f436c1d035d279
        .quad   0x9c48e03eec474b9b, 0x1158341d43111b7f
        .quad   0xe6009a18872095b3, 0x13692d5f7a6a2dd2
        .quad   0x027cdb71d5f66b6a, 0xe3b0d14b3a302b8b
        .quad   0x30a1a9681e63916b, 0xba2cadb3d0f2fec8
        .quad   0x769ded5e2e753cab, 0x82809f90ab2a6d6d
        .quad   0x80bedbf70f11a3fa, 0x411997e419a8d70f
        .quad   0x47c6844106602e09, 0x3fc82c43dc0bbd11
        .quad   0xbc8b49b9e3a6e65f, 0x01e13f37e6451b63
        .quad   0xff8784966cdcc89a, 0x51a19cde2315f7a1
        .quad   0x68314d6336ce698f, 0xf1cb2d616fb9da75
        .quad   0x50c996bd592f2571, 0xba219433a9ee46cb
        .quad   0xdfe420fcf21badf3, 0x60c07fd309cae50f
        .quad   0x007dba0dc08c28f6, 0xb0729462727e764b
        .quad   0x47b0854a21d4c591, 0x00b990040defde51
        .quad   0x8d46471663cf48bb, 0x326e763d7bda116b
        .quad   0x716a4165b8d9fd2b, 0xce6980e0e505b222
        .quad   0x1c6290103c368afd, 0xbecf4caadc4a61d5
        .quad   0x3c3a7473eed5daa5, 0xc490be690b0f3a13
        .quad   0x7b0d8a0d605ae521, 0xbd3ba640271519cb
        .quad   0x99a879c9324c344a, 0xc81b8e94b12d1b9f
        .quad   0x41a75da7b290bde2, 0x5f888524a5c16935
        .quad   0xcb48bc708690df21, 0x17c28d4d162012b5
        .quad   0x449d67d44c39773b, 0xd5006ebda1159a1e
        .quad   0x94029e96a6b36b38, 0x12138d5a597684b4
        .quad   0x3dd56e69d2d142f9, 0xd6475f566127c9c5
        .quad   0x0943cf1b33d74c4d, 0x49864385f2682073
        .quad   0x6a0156b7d8f76fba, 0xcc84e32bb1875379
        .quad   0x45e3e40fbd2075e5, 0x895d1e294b7887f8
        .quad   0x046482d8911d35d6, 0x9b4361002c3ca39c
        .quad   0x982eecee2a1e662f, 0xfe5df476330b7d77
        .quad   0x6ef067eca43a0d9a, 0xe01208254902558a
        .quad   0x75a6cb07e448fa2a, 0xfa85b69d14d5133a
        .quad   0xafa8e6002fc0bfe6, 0x551be1009e61d79c
        .quad   0xc153bfdb54247eff, 0x716ba32f8bc3d138
        .quad   0x35b818cdd8865ed9, 0xdd255ddd64ee17f2
        .quad   0x3de531496659960f, 0x08681ca639c90630
        .quad   0x1d1beda55d26e349, 0x67b0aff760959a41
        .quad   0x065bba48784bf6a7, 0x4ccdb253ac2e5def
        .quad   0xfc09930a835dd329, 0x2cade77ec2b51c63
        .quad   0xdf7b45d9e392e17c, 0x372fb4c25c922027
        .quad   0x739c28e1331f2906, 0x0c831c404506d2eb
        .quad   0xaacb145f27b58da7, 0x827b463cc9ddd42b
        .quad   0xc32131aa6a04dcc4, 0xa285e6bb529d90a3
        .quad   0xb8d8120f83ffa337, 0xf1121134617fc49e
        .quad   0x1bb1912bd699a596, 0x5ef4155993716cbd
        .quad   0x9420adb05f55673f, 0x0ca1e1bfd2c1e0fb
        .quad   0xc48ed72c1af4c4c2, 0xf573cfab6ae1395b
        .quad   0xca31f8d9f7b8dfdc, 0x7af92d68c674d7ac
        .quad   0x7dcfbee124b6515f, 0x621e439aac7ed957
        .quad   0x1109d3b5d5a8ed02, 0xe10ecbee3fbd5a6f
        .quad   0x3ac37a8d19b69068, 0xe220dc02a8b394c8
        .quad   0x3fbabc078fa3f21c, 0xef455f9d3b51b9ad
        .quad   0x42599d44ce21a92c, 0x29e7b581e459c516
        .quad   0x35377bc3dbd45c76, 0x3ed55c9fdd96c054
        .quad   0x54a429a73a092aab, 0xc8af190d242171f0
        .quad   0xbeb87e5d2cb3ca31, 0x18fe2e96ac8eb23f
        .quad   0xf3c8676ab3c71d24, 0x11c07af3a9219ce2
        .quad   0xc0dfefd1b8b27e95, 0x72b2a8645d45cc38
        .quad   0x334789224a8c5fb7, 0xafe482bb1ead7d7e
        .quad   0xa4d5afe1158026c6, 0x552a2332a3e36c6b
        .quad   0xd6220fdc1eb51167, 0x13ed09cb13668f4d
        .quad   0xf63681e15f68c70f, 0x5c176461ccc49a2c
        .quad   0x9e4efc8237608af2, 0xb26b14c5e3cadc79
        .quad   0xbc8cfacda4738b10, 0xea874962b5d228d2
        .quad   0x786efc40dc06712e, 0xe99d77e94537fb2a
        .quad   0xf8e86e37e68e6b00, 0xd0cfce775a8fdbd8
        .quad   0xa402d58c3cb9cc94, 0x1ed2e3fb8a93434a
        .quad   0x788333fc71a06400, 0x473d463bc16fe1c3
        .quad   0x4ef40a00b4acd407, 0x1dfb69c1abbdd2c6
        .quad   0x680868043bce2134, 0xf1080c4a0c30274f
        .quad   0x1f76cccbeca2ed96, 0xd0f1abafc926f587
        .quad   0x60ec65cecd1c826d, 0xf4248e8a954eb487
        .quad   0xa3f344ed2b1d1d2e, 0x587a52529b17f0ba
        .quad   0xed15f666787b5d01, 0xcf40c6da0c795ce1
        .quad   0x676c96551d9b10ae, 0x73e09f878ed1b5b6
        .quad   0x72507b41357fbb24, 0x6a88f01abcd3165d
        .quad   0x591a6c8a6694f20d, 0x31a2f2f921074688
        .quad   0x653af435ca7019e3, 0x0f90086728979bd2
        .quad   0x6e05b18c18eb2e3e, 0x0d0393343f2ca1e5
        .quad   0xe25a34e344231dee, 0x2889078d5dc04f4c
        .quad   0xd5ec16378ff343d1, 0xafbe1bcf30693c63
        .quad   0xd224e6d9c1a69452, 0xdf4e769f900ce22f
        .quad   0x7243953220646e30, 0x731e31c700224cd9
        .quad   0x2fe449124bf5a02d, 0x51f4974677432337
        .quad   0xb50c423155dbedc0, 0x5d56516ee9b492cf
        .quad   0xd56e31deb179c9cd, 0xb9520a91348cd22f
        .quad   0x8ad133e27973162e, 0xeb6869fb0e381718
        .quad   0x298fa6d6d1697971, 0xc368b626bc773f4c
        .quad   0x878d76d566274437, 0x6a8b1a6b8e7d9166
        .quad   0x124f574695b1ed75, 0x1468938b075cacee
        .quad   0xf69141fa1ba8a79c, 0x1229e9c084200853
        .quad   0xb0e22c5c8a96c01c, 0xc302e6e1af27c11d
        .quad   0x342a73ba9381d95f, 0xb25c36a29972230b
        .quad   0x3b38497ac97618df, 0xc82785271510e3a6
        .quad   0x4914d81a6ec2510e, 0x3f61f1d07e75d549
        .quad   0xa72277e7fe0c3af0, 0xd554c61beeb8e96d
        .quad   0x72df9a1bff02d72f, 0x771b1a1ee2f44439
        .quad   0x2a261a19ded84172, 0x23186e5ab5ec0b4a
        .quad   0xb3357c89db5fe1b4, 0xa09ab6e1f9a2baa5
        .quad   0xefa18d9b96e8f69e, 0x82cc66b818c813e2
        .quad   0xb22b8b489c98b7a2, 0x5eaab17e72b1fc46
        .quad   0x49de93327d8df311, 0x512eace8b83d29f7
        .quad   0xe539989ad0d19c85, 0xe42d9bece8ef7894
        .quad   0x481d822e83ca3a03, 0xd74f9025572dbf4d
        .quad   0x786f2ed8b4cfdb84, 0x64176061a925a995
        .quad   0x0adf362d9aaf84df, 0xd8241240485f293e
        .quad   0x721b6f6607929e33, 0x87c6cb6fb299552d
        .quad   0x1db7851f5f930b83, 0xa92296d365c9bcda
        .quad   0x57d921d1e4b5050c, 0x6b9f84cb44195c0e
        .quad   0x346d9b62450b35b8, 0x9daef7469f412043
        .quad   0x1ac9a30911bc4807, 0x703a1dd5c6cfaca3
        .quad   0x52818d668b8d63b1, 0x46eeb217c969e0e5
        .quad   0x5b31a1d496135804, 0xe2629fbd9b885aab
        .quad   0xf33ca78e857c8526, 0x34eab791c1a0e032
        .quad   0x1c3ce50c6aa7ae7a, 0x16892f08253f6303
        .quad   0xfa36f95a6e3a34c9, 0x3cd3caaf1c29d15f
        .quad   0x6a22d24b287bfa6d, 0x5ea72e2bae7dc13a
        .quad   0xd6f4c2d4ce9699c1, 0x6d75c2c0b9ce9a5d
        .quad   0x472e8c9f4e9de63a, 0x52aec05957f96a19
        .quad   0x57b185aa717c4074, 0xd3657ee601b2b699
        .quad   0xad1505f030904f5b, 0xbf7bc219826c7fd3
        .quad   0x8d692ddf178bddb6, 0x9eef8cf025ff7db3
        .quad   0x1a4bd2b4f02c6a9e, 0x76d1eeffa612839b
        .quad   0x954abc5bd182c051, 0x7202c17211facb13
        .quad   0xdcbdeb2633629774, 0x025a29add86c0da3
        .quad   0xc70bddc9e6148ef9, 0x89167d995cd0b0e2
        .quad   0x34faa1c23c9e8e63, 0xf308dac3d96de909
        .quad   0x76738e7f063ce1a2, 0x8c23b0e5324639e5
        .quad   0x0a2cb20bffe5b887, 0xc204ad7742e812f8
        .quad   0xaa18934ab538e58c, 0x5b5b8c237c4d990f
        .quad   0xcacd5ba410b4d84b, 0x993568babe96ed55
        .quad   0xdc32b618ed92adec, 0x82aa800c61f44978
        .quad   0x0b84f2cc04bb2019, 0xba2fb2b42617c473
        .quad   0x4d29d2bffa5e35c7, 0x92b8774b5e59d6ed
        .quad   0xb6790112235a8941, 0x2a5ccdecc65eb1d2
        .quad   0xace8c70f379ed4ba, 0x02e25eff6e28f35e
        .quad   0xff34857a8379dbbc, 0xf9936a3bc0851d00
        .quad   0x3e68a848a29f944b, 0x7871e37d75912025
        .quad   0xd8358ca4b30bb2b1, 0x5798eacb3a660204
        .quad   0x81e39b8f29a05f36, 0x53b683db35c790ba
        .quad   0xbdcfdba99d16ff5f, 0x7329144e64c9ea05
        .quad   0x581492884120fd3c, 0x30370917d0aca05f
        .quad   0x18610055cbad823a, 0xc87a52eec3caf489
        .quad   0xa45551b09e72f265, 0x64ec68250ca9b11d
        .quad   0x9c80c0fd93cb267f, 0x4204e2b22965c8e7
        .quad   0xc9b82b8f8d166ba0, 0xc2af514144d490ee
        .quad   0x7493223508ab3a0f, 0x0dfa0965d598e791
        .quad   0x09187c0e6dee7f22, 0x53a750d1b26ac828
        .quad   0x55f9e0d22d754eb8, 0xe9968d15f1db5385
        .quad   0x508d2405e2cf1a3b, 0x48c2f827bc3f3d95
        .quad   0x2d100502bbec6077, 0x62dc74a891113f97
        .quad   0x226ab3ffacfce1fa, 0x0843d55186a24a36
        .quad   0x448dfc765f48f9fd, 0x63f2e105495c6a22
        .quad   0x143060245fefe92f, 0x2ad3ddcb7b69ab9c
        .quad   0x3011bf58b9b761b0, 0xf3ab57d5c60bd6fa
        .quad   0x6a595a7df187c0f8, 0x0ba7dc21fee081d0
        .quad   0x73b79b1c164766f8, 0xbd961c04775046a5
        .quad   0x89ec6a8cc431d54d, 0x538ea17319c8b28f
        .quad   0xa46f05872d11cbe4, 0xc243256a6fddea54
        .quad   0x1e6d40b559b22e7d, 0x1dcf4751c05790e4
        .quad   0x93ec2dbf417e08f0, 0x09d276c8b68b2c89
        .quad   0x17bd00c0c2a68633, 0x85da1cbc1d65f2e8
        .quad   0x0c522cc6d5aae6da, 0x913196191dc17ae7
        .quad   0xf3b42bddeefd9ef0, 0x73262b03a2e3fc98
        .quad   0x728fc5d0d5d0aa55, 0x7adf05d1ccbe10af
        .quad   0x929d98f0dbb74493, 0xc47d72429ba7aef0
        .quad   0x6c75fd5287e6221d, 0xcc251daef1391f98
        .quad   0x301dd25984d41363, 0x87895a03704dfe7c
        .quad   0x4bbb7316f414c911, 0x213d727b85996bd0
        .quad   0x1ef6b069d0234cdf, 0x2800dd8399481c16
        .quad   0xed074b49035441a8, 0xb99890341e1d4a12
        .quad   0xb095956613b7a30e, 0xd7023ad04c000bbf
        .quad   0xea01831faf86d5af, 0x7f6e5aeadce31a1b
        .quad   0x97308819a197d21d, 0x9c8ae06aa61f47f1
        .quad   0xa9b45dc7cc2527d9, 0x87df4a019725d314
        .quad   0x348aced18b59f933, 0x251d00864733aca8
        .quad   0x290342afc2f8a5c2, 0x3304aa5f1e47343a
        .quad   0x0dbfde78b7c4997f, 0xb66912ad33f4e44d
        .quad   0xf7fa5a0e515e6cc0, 0x94d6f10ba625832c
        .quad   0xaa37aec37485bb01, 0xc82da417cf5994e3
        .quad   0x736fea12121cc3a6, 0x0a73428b025ae034
        .quad   0x7780128ef389a957, 0xb8cbf87e62933c38
        .quad   0x48624f1ae21e7a9f, 0x9a839502d2f5fe07
// y planes of table 1
        .quad   0x6161cbdd8d7ffe90, 0x45648bfa2f822fad
        .quad   0x7d402c47c7a1183e, 0x6d2dfbaa488acd6a
        .quad   0x2992c005e955a188, 0xfbb0affd421d961c
        .quad   0x022371f7576b76ad, 0xa1bc3f6820e30878
        .quad   0xa33453ea9cfd09be, 0xb61437863f95a842
        .quad   0x7c0c38f5c1fd71c3, 0xb34cda74fadc050e
        .quad   0x92e28ff9a794e4d8, 0x72c38c7638bdd41c
        .quad   0xa566d2870af38f2c, 0x4197178c3bd91a93
        .quad   0x1c9dffea47e4ccd6, 0xafdc70323134830c
        .quad   0xc10f3202262c1ee3, 0x562b44fc520c3d0f
        .quad   0x35d480e43c2d588d, 0xa36c471b557ab55b
        .quad   0x325ce59b075cdd48, 0xdb93ed89d274c105
        .quad   0xa602ead9c65da026, 0x015eadba4a5ef8cb
        .quad   0xecc9a3c27a7efea9, 0xf06b2801eda24723
        .quad   0x5f85f90b274a60f9, 0x4e54672633ec8397
        .quad   0x74196021b7eacafe, 0x0267624d6987e6c7
        .quad   0xb2f1e05b57452aa1, 0x34bf66f94f040cdb
        .quad   0x648a1bf09e2455ca, 0xacda73b87dd6c855
        .quad   0x860954acfa72807e, 0x594d0c4869719999
        .quad   0xb1518b41b0b3fbf2, 0xb029882334814746
        .quad   0x2564dfe9ec2cee69, 0x7693789dd1e458c5
        .quad   0x41ddc27d3892ffe8, 0xd7bbbc624fc2115f
        .quad   0xf1a6602c2cd74940, 0xf2fd028c6e78a4de
        .quad   0x73f33e1432c9b2f1, 0x4c1493a59e141654
        .quad   0x30f318f4d9d4befe, 0x5702632308d03005
        .quad   0x79b0e00bb776b8c1, 0x217d129f5f54b611
        .quad   0xb382861f46a4697f, 0xdfc3499c51821b9a
        .quad   0xac3bd6469684a19c, 0xfc991fe4647d8b28
        .quad   0x225c41c4567c0383, 0xff8592957c0b8d5c
        .quad   0xe5f16340d030b368, 0x0e68bb8a032873e6
        .quad   0x1dba945d652443bc, 0x7488dd6174d3b997
        .quad   0x8ea0eb60e5b21c43, 0x3627fb98abaaa405
        .quad   0xf4d3fc96d44d31bc, 0x47e415fc2daf3290
        .quad   0xf7f445f95f9033f0, 0xcdf8690a6dc04440
        .quad   0x4db3d5de9d095f30, 0x264d4b8b16d7a0fb
        .quad   0x022deec184864a58, 0x319a860e676c5107
        .quad   0xbeb3ee771af531ee, 0x537c5ec16b7918dc
        .quad   0xcf8a4dae411dbcd3, 0x55ad8f2e17b6de6a
        .quad   0x98bbfeb8445f242c, 0x62d09e2b161b8296
        .quad   0x9a468e42e7943196, 0x252cf6eb7342fcea
        .quad   0x9a976ea3cd99199b, 0x3f100b22eb7b2e9b
        .quad   0xa7ebc57ca6c95ad4, 0xfd0511a7902cbc0c
        .quad   0x7d3e64c1e83c7dad, 0xae6a011e73deed10
        .quad   0xa6d62b87defdb2a1, 0xc0ee6c0fcb596908
        .quad   0xbc2c8401a8804510, 0x631d848f83744bfa
        .quad   0x197f32964781750c, 0x449e3a596e3f47bc
        .quad   0xbe1c7a273dfb8622, 0x251031afce701167
        .quad   0x76684380693151a6, 0x35731036dce77a3e
        .quad   0x5a88b5e75b8a9722, 0x2ab3c725274e5e8d
        .quad   0xab52ba4170cf3f1f, 0xadb8b335438b09d3
        .quad   0x2298c3d352e3f4b6, 0x9230c67a9a260c05
        .quad   0x3f96a6bd68fd3891, 0xa5ce7c609dea8f3a
        .quad   0xd372d3fc5e4ec656, 0x9870c337a3ed381f
        .quad   0xdb01c97e5a4e6d83, 0xb70764acd9e008cb
        .quad   0x9056925a7bdd35ea, 0xa8a88304d99fc945
        .quad   0x8f3177ff72e450cd, 0x1721ab4ae621fbc7
        .quad   0xf4de3ea314b77773, 0xb41a850f9be10669
        .quad   0x856584a6edd0e5de, 0xdd21611e72114d54
        .quad   0xa9e76c0a299240b7, 0xe8068b6317e05fbf
        .quad   0xe090bf0d4b28f19b, 0xfbce5f8f70dd4095
        .quad   0xbdad4826836147d1, 0x23b5769cb50211c5
        .quad   0x78726b7db42cb8ac, 0x0576b7ec8de9ae3c
        .quad   0xdc6dcfbf47b04cc2, 0xad747a792cda8f87
        .quad   0xccb0c56009c2e7ee, 0x31192ba2a18bc146
        .quad   0xddbd4d2f70469147, 0xdc238e9b54e549b1
        .quad   0x4cdc9e8944ed9cd1, 0x12379aa7331db176
        .quad   0x83272daba4c81e39, 0x4fcf7a4c5c387e4f
        .quad   0xa10c0026496269b6, 0x30212030a2066699
        .quad   0x6ba303e4de66fadc, 0x485a3fdc144ec159
        .quad   0x13247a2c94e42b1b, 0x8ea49af2f9417522
        .quad   0x8728eb1323a57cdb, 0xb808a8662ec25913
        .quad   0xe9c09228ced100bb, 0x4fc700cc114f3b29
        .quad   0x0f4e50dffdb22123, 0x7798b29eba93cd34
        .quad   0x37f64d10a9ff387a, 0xf3b673c846ed4ca6
        .quad   0x46d77e1ed7c046ca, 0x4dfef26cb9d19a8b
        .quad   0x184fe6cbfd23708e, 0x54351e9f71ad594d
        .quad   0xcffb002856fe17fa, 0x3217161e20298022
        .quad   0x87d7b6a71e3922cb, 0x29102ec2359901c1
        .quad   0x39cbccea43f2d02d, 0x9787b928f9ad40ba
        .quad   0x5a726bb1c0ca40a9, 0xecc2840a8af47310
        .quad   0xa5a1db2209377620, 0x6fa2d611bda1d144
        .quad   0x90afe760b96f7e89, 0x4e763ab30986559f
        .quad   0xd87fc270d2808864, 0x10e75b3c776fa348
        .quad   0x8ad01a525f63fc88, 0x5b1ab2181b61e593
        .quad   0x3bf943e6854b194f, 0x8d857e6b2a82ddaf
        .quad   0x52c2129012cdcd24, 0xe9eaec240b38788a
        .quad   0x207f5cc6f947fc2c, 0xd29af97291a64b1b
        .quad   0x7c0de3d269139962, 0x2120de5b6c0e6847
        .quad   0x50d41ade427bad59, 0xfda2ee7248dbde0b
        .quad   0x6f4685407c216592, 0xebf432525d2a562e
        .quad   0x1b267160898e448d, 0xb3219efa3f0fcab4
        .quad   0x031549b7268fdd1c, 0xa29b711db1376e6f
        .quad   0x827d566a614ffcf5, 0x4ffb3bdd72997fc0
        .quad   0x55ddc7df9fa37b07, 0x8e412248e081277e
        .quad   0x8da3f02f9b2fd07e, 0x547e7cee4c5b2d7f
        .quad   0xea6808a61d1e9558, 0xe33f1394f8dde588
        .quad   0x919957c3f0670b6c, 0x83d8c63101439f34
        .quad   0x7dce5896a9b13fdc, 0xccae8d3f19b7ed88
        .quad   0x5b8b38ca66fe2fb2, 0xb75487ef0dbcd8ae
        .quad   0x559cc04765a47d44, 0xa4bc9209d9bbec2c
        .quad   0xacf57718155e051e, 0xedc362e28fe2fb99
        .quad   0xd68916c4df124f72, 0xfdb0afc64394a6d6
        .quad   0x87a5268f3e9db02d, 0x0324b7d8ce776b19
        .quad   0xe0c75fee68e6194b, 0x1d0c9e6333fc7ae4
        .quad   0xab6f1b84f05532b0, 0x8a8ff71254e5a0a3
        .quad   0x2907a23a61182d87, 0xf7f5d343e124fed8
        .quad   0xdb2f88278671bb33, 0x0cec90337de23644
        .quad   0xd0a04d700a588577, 0xecf840f53aeebbbd
        .quad   0x80c451bdd1a8692f, 0x91a2a5ba791953b8
        .quad   0x48b4dd9ae7639aab, 0xec6c8f43b51b576b
        .quad   0x97a6546abb570d32, 0xcf800618373abba8
        .quad   0xf525eb4a53caae46, 0x8f10ce3105717e09
        .quad   0x307bf2ba748f6573, 0x77bbc3954c0a6afa
        .quad   0x2b54d601143b7c48, 0x616504d0d8e2e75c
        .quad   0x6dce1d977f11f4f6, 0x3886210ac1afe632
        .quad   0x0e9a119a2d58cb20, 0x20b5c1e2d926e43e
        .quad   0xe80fb3469d1c645d, 0xb47513664755afc1
        .quad   0x6f72a1b9b3a33a01, 0x54ac8ce824b9bfdf
        .quad   0x32c6af6bc2b98341, 0x0575d58931a45474
        .quad   0x240932dec0516e92, 0xe8d0ca532c4682b2
        .quad   0x2b597ba07d345040, 0xfd2e88ab78a30f94
        .quad   0x452e18b4ad997791, 0x8eca0a7edce1e77d
        .quad   0xd2ca0f9670b925b4, 0x81e8aaf7bf1d5979
        .quad   0x0bf0ea219ff3b7b6, 0xf24428ef18bb33ee
        .quad   0x876ecf85bf0d2f3b, 0x39ae2325b37d8347
        .quad   0xfb155420a2c68f76, 0x384becf85a77859e
        .quad   0x8c36e0fec6d1e639, 0x564f49742fa14c24
        .quad   0xe63390e79bc043c2, 0x01b2ef62b28e3920
        .quad   0x00db72cfba35009e, 0xec593e44a71ef920
        .quad   0xec464fdd12a72d16, 0x899d675a80779a5e
        .quad   0x9d7c929c754121ae, 0x5ad02c6322b185cb
        .quad   0x4bb549f63103c3b2, 0xa00689b376ebc711
        .quad   0x110813138546cfd3, 0xb4360082ef0c073c
        .quad   0x20536272d601c563, 0xcb042078911ff6fc
        .quad   0xdd7f55d6c6fed1df, 0x4aeae7e3af58fbd4
        .quad   0x56c313663ba4d221, 0x01a3892e847b185b
        .quad   0x91a6ea273cde197a, 0xcf6a38499baca62b
        .quad   0xfe5c7b95d4b5ca5f, 0xbc2673d3c087199b
        .quad   0xd5ce311e976568d5, 0x883df8d18c6e56ea
        .quad   0xcd2c228e30a6d7ed, 0x87721c0a50160a55
        .quad   0x10dbdca138896500, 0xd45252eed739e27a
        .quad   0xc8a2d0429dbf8bf2, 0x9745901e0fa5b984
        .quad   0xa7f15657d85ecf44, 0x360feae0f3b62968
        .quad   0xf40ecf9b9322477e, 0xf5468a08c901cb95
        .quad   0x7412c4b76f5e9bde, 0x8b1b5e8be185aa75
        .quad   0xb4723ba40a99c11c, 0xf8e89c409631cba4
        .quad   0x8336a5e0e65b5740, 0x3aecf33e184acdf7
        .quad   0xa13860dcd42ebc17, 0xe510f7329be3f4d0
        .quad   0x5d9fa0d71937e7f8, 0x179fd46f0a1d2854
        .quad   0x9dfefb99e1347d2a, 0xb5dda9fe6af2c6bf
        .quad   0x344dab6000a2d7a4, 0x76f8d5be75b6f26b
        .quad   0x61b154d2ec981649, 0xd505744c29c01d07
        .quad   0x40c2f0e21b7e2651, 0xd5279d04d1399913
        .quad   0x229c68cf925d43bc, 0x1dfbdb599ad2c16f
        .quad   0x626e34f42a4b981c, 0xe85cad9fa85f7990
        .quad   0xdd625746196ecdef, 0x94559221a26c7567
        .quad   0xfd1bb7ab08cac1a1, 0x41338d252bbbf464
        .quad   0xc780639a26d23e5d, 0xba06b427d65b4f59
        .quad   0x79d1c0c55c0d546c, 0x9416294ef7526913
        .quad   0xf46ee31f09ac9035, 0x7aba64963918fd52
        .quad   0xad97377137859781, 0xf7633d414c4c4c8d
        .quad   0xdc784938276974cb, 0x54f89894e3ba9b5a
        .quad   0xaa08e8823aa714d7, 0x333ae08b3f49c683
        .quad   0x5d822382bcc37697, 0x18283a3d5f010313
        .quad   0x0e78b6514b8f8b96, 0x36e4531872517686
        .quad   0x82a1c7c6a1a6495a, 0x236a630779fc372f
        .quad   0xa8bc59107d688fb0, 0xf63574eff736955b
        .quad   0xc0b149245f22e7b6, 0xff98408b65a15ad8
        .quad   0x825030427eb92971, 0xd530775c38f9c3a7
        .quad   0x5fb0cc323e0236af, 0x9c62a392b75525d6
        .quad   0x79b4d9e9ae0b0470, 0x21c995da78f9d853
        .quad   0x42049e36d8f5d02e, 0x286303cd47a4003d
        .quad   0x06b1426a6e005848, 0x5a42478f746c8e1e
        .quad   0x475d261136df68c3, 0x479493e00e9dcc9c
        .quad   0x9b4da704e8605a06, 0xae6f9d34043a2023
        .quad   0x4500f09f8f1ae826, 0x1f1dd03ed8588adf
        .quad   0x8f819d981cfde694, 0x7d5047de2e4579af
        .quad   0xf4ff0a00962f3e0f, 0x0454d3f1d2147c5b
        .quad   0x83d610c280201a79, 0xc199f63178f66b9c
        .quad   0xbacb696c7e8d0c2c, 0x64487b3981e0bba8
        .quad   0xdca1f94423a1bec7, 0x74d760853ebc092e
        .quad   0x6c769efca5385f4d, 0xba3dbb682265a9e5
        .quad   0x67aee2bb6d03b3da, 0x5d098f241f6f768b
        .quad   0xdd8b6982ee440696, 0xf58be6bb9651f10e
        .quad   0x8ca904ed722d2092, 0x509d3e3d08b713f8
        .quad   0xdc4c0651b9f096ef, 0x2d3003a4e67b892a
        .quad   0x29ad9d705e9cd37a, 0x9c972e454a313b4e
        .quad   0x37be4c31e55fa6ee, 0xd9d56340afdc3922
        .quad   0xf56b474b185842b7, 0xe8f27df208746b7a
        .quad   0x7da677dc2d6088a0, 0x4da42dc6af1be5bf
        .quad   0x9ceb885afc7f6520, 0x261ee442b68bbf3b
        .quad   0x11324f5d1ee82c00, 0xda2c4e87ea093ddd
        .quad   0x367eb89d1b704dcb, 0x26c8de8c48038349
        .quad   0x075369862323cf84, 0x13bc9afc73e37438
        .quad   0xe3e477a38508ab37, 0x27a078e9de60271d
        .quad   0x62b832fb382f13f6, 0xba8c144dadd86b7d
        .quad   0x3d760548dee18582, 0x121a695f8027106a
        .quad   0xc5ab9f0b848c349b, 0xca0b6896e56ca854
        .quad   0xd2094926e1ea1fa8, 0xa649dc5c7dfd29f2
        .quad   0x15a7618c1d6898bb, 0xde0d198698ecad98
        .quad   0x4537ec230e770204, 0x06130f05ac81ef81
        .quad   0xd4bc401d88904a65, 0xe3f7ea990322b344
        .quad   0x2ab3dfadb9bb596f, 0xc74cdb457fef5b9b
        .quad   0x4ec7001972a727eb, 0x920ea5b939b2c1b0
        .quad   0xcbeccc346cc49290, 0xc462a83d86d3676e
        .quad   0xc7810e37467ed5ea, 0x39523f060be705b5
        .quad   0xff52e4ea5c158273, 0x9cc1dfaae6879fe8
        .quad   0x78c582b66e276eb7, 0xf5a7da9d700d176d
        .quad   0xba38e69b6b6766b1, 0xaeb6a6f42e0f00f3
        .quad   0xe17ed2a99456a304, 0x8834b7d6191b5ab5
        .quad   0xaf31a36ab66f12c2, 0xd697c367c6af1a1c
        .quad   0x295f813b7918b240, 0x2d99f623a6d6fd20
        .quad   0xcb57768a673eb24b, 0x9394598b29573c79
        .quad   0x11bfebc145d18434, 0xd7ed7219053cf92c
        .quad   0x523c88c49d478188, 0xad4c7df2c964b7be
        .quad   0xb6e44930d8f82de0, 0xa0f92960d005436c
        .quad   0x1d5394f9013abca3, 0x886362fd5c814719
        .quad   0x78a84e726c7e1316, 0x1b90188f5af96192
        .quad   0x98b82337b68275f7, 0xba7db91d3e3079f7
        .quad   0x15eeaf8bc842e56b, 0x142bc358cea8f4f0
        .quad   0x874e1bd9fecad1b0, 0x1348645f0a56710d
        .quad   0x84ac03779f6a791f, 0x386d8b16d37c5dd0
        .quad   0x5dd80a8e50078264, 0x7a3a9dbb5540fac4
        .quad   0x154cbb8c734577f8, 0xba62031fb2e9d9ef
        .quad   0x55ccd69b050fda3f, 0x4ec8f5c226d006e7
        .quad   0x8fe7675fccd52ae6, 0xc79509fdf68e1577
        .quad   0xbab2e2cf3814568b, 0xf636e7a788683309
        .quad   0x2781d356a9fa2983, 0x24abcb7afb30b37c
        .quad   0xfd6d96eefa2d3b56, 0x817fc0026e482fc2
        .quad   0xddcc031c2a4679f3, 0x16df2179e2807156
        .quad   0x9cac2132762486c5, 0xebcf47b7d52199aa
        .quad   0x75160bf44d6b7af9, 0x77d23d75a7e33266
        .quad   0x33b62a04fdf93ad7, 0xd716c1f64428dc2e
        .quad   0xbbe4dde0db231523, 0xec06b2f909c9acb4
        .quad   0x577b47b1b7f241ef, 0x5a9d04f9c8bab8ed
        .quad   0xc08532fe432be9cf, 0x932191a3b6257e90
        .quad   0xdf34854cadbd5921, 0xc681ec4e7a73f1dd
        .quad   0x5acff3a7e9efb6b6, 0x93513f9313dc8a8c
        .quad   0xee558e4154820e46, 0xd69c412efb8ac41a
        .quad   0xa987312aaeb13475, 0x137a44a32c12fb64
        .quad   0x0a9b9e9bc367dd0c, 0x285cd3013227211a
        .quad   0x0fe4d68c3afab9f5, 0xb6bb1cb067c1bcb1
        .quad   0xa0b6e4ee863e41b5, 0xaa6e517e216ee300
        .quad   0xd4200636987a3133, 0xaa3e78276312eb2a
        .quad   0xd69680dc5c104cff, 0x1ccc3919f9113d4a
        .quad   0x4fd8cb6e9754a832, 0xc4996c91bb32a3b8
        .quad   0x3ea26b263c89304c, 0xaa6d4b3f8336a77c
        .quad   0x90686490b77e3b1b, 0x85977a5445c92898
        .quad   0x41856a3f25688364, 0xdc0424655713e3d7
        .quad   0xff891ba690acda10, 0xa0019c49b6423ca0
        .quad   0xc936bd195cd365e2, 0x08f4ab1c658a8b75
        .quad   0xa65de4abb7c372fe, 0x1962e487ca8e64ec
        .quad   0xc15e8baa4f0d1653, 0xcd186d27316c79f3
        .quad   0xf00c0433c6818a91, 0x3d5c7c5a3a3289d5
        .quad   0xd9028e51b1c1f9a8, 0x6be896874fcf6f6b
        .quad   0x13a5bbb0f2577626, 0xef155620f6525d54
// y planes of table 2
        .quad   0x48ee160ab4671e8d, 0x8cd9ba0b8947b7d9
        .quad   0x8de1ad84efe2848d, 0x72bcaed87ea7abad
        .quad   0xfae560693e03aa72, 0x866f9aa79e5a9572
        .quad   0xb8ad68dd0a8eb82e, 0x286529370db90d0c
        .quad   0x7668eff717c89f70, 0x95cbbc5d51e4323d
        .quad   0x877546e9e77cbad2, 0xf9a423682d6b6e7d
        .quad   0x750a57e52ac0b4d2, 0x537cf48276781c19
        .quad   0x736ba44e7da3d6ff, 0xcfe1b7daf78fb5a0
        .quad   0x44b4c1aabadeebaa, 0xd073022640ade82c
        .quad   0xd2fafed6a72a22e3, 0x2fed8a7e1628ff61
        .quad   0xe9fabafd34ee7eea, 0x45f2494c77fe89dd
        .quad   0xbea4184c656993b8, 0xc36600de25ea6f34
        .quad   0x6dc3dc8434946808, 0x4440968a3df51329
        .quad   0xf294ed6d80a70a8b, 0x9d51df2eb4669b88
        .quad   0x9403e0a5bd1f834b, 0xa6b001b0420eb2ab
        .quad   0x1b81d315aef8d415, 0xa209ac561158ef38
        .quad   0xb40adbeba45b3fa4, 0x3c97bd430ca1e1f5
        .quad   0xc0f250a77428d9cb, 0x1447032a478b397d
        .quad   0x454f5273ca5ea835, 0x96e9dc9d3cdd8d83
        .quad   0x6dab2a64074a21f3, 0xc7f791370c229bd5
        .quad   0xe9da3bb423dec997, 0x52cdd58ceb802d73
        .quad   0xfce1d45b34de836e, 0x77e7bb786207efe6
        .quad   0x5ab68931330bacc2, 0x532db0a7f610fc56
        .quad   0x115d56d74eeaebb8, 0x26bc7390616cf112
        .quad   0x5e40a428f75db4ee, 0x04ef7b2e2773164e
        .quad   0xaeea95701ba52292, 0xf3f7a1a23447fc3a
        .quad   0x08bc38557dd4d81d, 0xe40096c9be134a69
        .quad   0xe5faf83d8bcc5df5, 0x4997c5284f815ace
        .quad   0x393c2d253a655814, 0x90f4f1f18e409657
        .quad   0xfb118e6e19c28329, 0x573e05f10fb500b2
        .quad   0xb00ec76c3e2d67e3, 0x5991af0ed361c575
        .quad   0x88e12ee79fc9dd83, 0x9be9285da7346d1b
        .quad   0xa141b133ec9ff607, 0x3f3615eab941614b
        .quad   0x751706ba1f2e9fae, 0x957ae1b2b7e1eb2c
        .quad   0x32c399d67e168540, 0x0719cd6cb5915752
        .quad   0x974c5c5d10acb262, 0x692ac505271b49fe
        .quad   0xbf402106364bfd50, 0x18599e57a6a6b97c
        .quad   0xf9627a2c73ada250, 0x3a678af944ba5f9f
        .quad   0x31d4f2e68636b100, 0x03b48993be36b0e0
        .quad   0x38828e15527961a1, 0x2bac2164e00a7a9f
        .quad   0x13838d237b9e298c, 0x25e5b5814bdf62a1
        .quad   0x51f90123d4ed79e1, 0xfe853ed5e8d24967
        .quad   0xe9f84f2b42b0f243, 0xcfd86e9be4944077
        .quad   0x36e3d08463d740f9, 0xeab8341da425f84c
        .quad   0x7c52b4f1d6bb873c, 0x8a20f5da856741a7
        .quad   0xf2ab63d862eea503, 0x1439e00ebfd87859
        .quad   0x3f1f5cf320877afa, 0x5ead58f9fcc00834
        .quad   0xca56411c89e2ed18, 0x5c2d12911b12681d
        .quad   0x4762138c37be3f87, 0x54d665781c546bfd
        .quad   0xd6f04c338e323906, 0x3ac20159c84f5102
        .quad   0xe5f9e77e4d0ab830, 0x9a8cd94e8613294a
        .quad   0x965fc898c91fa966, 0x7de0be99d9f22e7d
        .quad   0x524327e553d67954, 0x33f33b0154939bed
        .quad   0x8e2a593dd4ef7638, 0x28a4c5ff91054857
        .quad   0x5297d767ba9926a9, 0x37a1b42a70fc00c9
        .quad   0x10c6bf8b6ca8cc5d, 0x96231b0b81c45664
        .quad   0x40f47a96391344ae, 0x46af7b18c6797532
        .quad   0xb67ec4451b97cdeb, 0xf0ef72a94695b746
        .quad   0xeef57490b1c4ed88, 0x96c363eb09c32306
        .quad   0x5dd02c58ce46e640, 0x514c85908b0f9f39
        .quad   0x7d4b85199a8b97b1, 0xce2cd0b63470e9a1
        .quad   0x4606ff87c5fa03ac, 0x462476b565cc43ba
        .quad   0xfde315bf45a03b21, 0x93f109a32f34fe4c
        .quad   0x2b7d07e6a6adf88a, 0x51cce914afe47ee2
        .quad   0xacab3053a7e8aa3a, 0x668df569cc9d0b93
        .quad   0x15ffea32b75fac78, 0x7a99ea9194729a8b
        .quad   0x40ac72f8d62edda9, 0xc62d01af87bbd0d5
        .quad   0x6253bf736f108c36, 0xa264fb7568c0355b
        .quad   0xc758280815237c7c, 0x4f7d9b6b04dca152
        .quad   0x05cbb906ea2df268, 0x4df25589c95be613
        .quad   0x8fa2a47a8abea0be, 0xfc58997073dfad09
        .quad   0x7c82714d9723768d, 0xf84da63cc2cd10ea
        .quad   0x10d00d70e9812d72, 0xaf3b13f48b037a71
        .quad   0xb16a64e8c2ded3e2, 0x5218c733ed6c3845
        .quad   0x6ebd2c7c92afd83a, 0x5bc7f51cca827e8a
        .quad   0x80d774abe31f3dfd, 0x895f7beceabcacf2
        .quad   0x205e5831d18fefbd, 0x3450db1bf434f60e
        .quad   0xed7fd8a526ab8395, 0x05d5142a762583d9
        .quad   0xb4671614e2508b7b, 0xf2bd9729aa7fa5dd
        .quad   0x88529699b954cdce, 0x262ad86c467612da
        .quad   0xcba8b16807fe255e, 0x0237519f8a0bb59b
        .quad   0xa722b2ef813e1f71, 0xeb1dbc12ea3b7240
        .quad   0xfd21729dfa0c0035, 0xca23e957348349da
        .quad   0x69ada8515f1f9d68, 0x4a53b89365ab5d2f
        .quad   0x151763b5b4d451d2, 0x9083c5542f022e08
        .quad   0x9e26f8ee7ea0b3bc, 0xff836fd1552d8c87
        .quad   0x2ed1e4842949e017, 0xb27c2967d0b418d2
        .quad   0x4b82a9e61940f1f4, 0x5994dcc7a1f174c4
        .quad   0x2df21ad056b82523, 0x177d9467c6707dea
        .quad   0x94d0cd2a60ffe339, 0x679a3450b659b97c
        .quad   0xc712acf3b36b289c, 0x83b60dc06050e894
        .quad   0xbeff18fc55217447, 0x1b586617fe9203ca
        .quad   0xe7ddd9689e83f5bb, 0x62927f84d1494597
        .quad   0xb473edda15b6a0c0, 0x41388114f82e1f44
        .quad   0x5e85938affb24a64, 0x6d6c7368132a97f7
        .quad   0x0d1a403577275a77, 0x8c7c3e3ba217f338
        .quad   0x7cd84353cc5bd190, 0xe9e84214c4d26b57
        .quad   0xf25ba244215d4d19, 0x2cbada241d18a9b1
        .quad   0x3e73251e9d7f4196, 0x30eada876d52597d
        .quad   0xac19eae3ba2d1bb2, 0xde6c7ad801d61620
        .quad   0xd51c23a12556d931, 0x4c5d878edf1ae9e6
        .quad   0x50367a67dab933d6, 0x7fe262d0f66556c9
        .quad   0x51abc0e659ea7767, 0xec228aae244aa9ee
        .quad   0x63d91b2ef2c46869, 0x0c6d7c6fb57b5d49
        .quad   0xf8d99c3742bb132d, 0xc93fa4e78f805368
        .quad   0xe43be66581a15e61, 0x9b68ba7d8b3020af
        .quad   0xb40efc32cd7d8729, 0x426071a6d99a1364
        .quad   0x3eb9a1b3e16a0cf2, 0x35a2feb65a9cb4e7
        .quad   0x373a0cccbec4091a, 0x3986c8a2b42f1af2
        .quad   0xc61ee8c43b36eaa4, 0x484e2026f9e903a1
        .quad   0x3c4a1c450ac9e4e2, 0xd4edb259260fbb0a
        .quad   0xc7fb5fb35c33dbb9, 0xe78c2a6f2cf8aa30
        .quad   0x83e9ac764a0f1431, 0xbb4b96af2f51d66d
        .quad   0x7b0e930294760c71, 0xa42ba82a0b6d5256
        .quad   0xfaf9165461b2b8aa, 0x5ad3413edda730ed
        .quad   0xbf1fd2da18b9d22c, 0xb95a8e25a66f4912
        .quad   0xcfa58b73f4c508e9, 0xb7cde1721eae524a
        .quad   0x6626acf5e4bed2dc, 0x4b8a92a49c7aa100
        .quad   0x1731cc2f1ba2a404, 0x3e0cffae48cb7677
        .quad   0xb6469114d82ee0fe, 0xa6a3d825507f047d
        .quad   0x1673336395680f3f, 0x505c11cbd6bc295a
        .quad   0x404020fb085c6eb6, 0xbd7abb7a513ed794
        .quad   0xd8a731e93ff00f2b, 0x3b4620955af034a5
        .quad   0x5de022e138522f17, 0x9d290aa152348a8b
        .quad   0x98d83a784a91df26, 0x6e37d51f583021e3
        .quad   0x38c91130c3a800f7, 0x9276991a4a7ff9af
        .quad   0x0648ce57bfc7e8c4, 0xafb9d0db272c0600
        .quad   0x1f4a4cdf02344607, 0x5042c0bbe0b9d5a3
        .quad   0xa821b0818bc4fcf3, 0x12c7c3f37c09f2df
        .quad   0x73d27f450c78138b, 0x1adc5b1a19e23750
        .quad   0x94448406a2105c65, 0x10772d81504d3619
        .quad   0x6c1ac1f8275a24ed, 0xadac4365987cfae4
        .quad   0x832f8340f901eb98, 0x88ae8b175c57a5ab
        .quad   0x3e48394fe405a46f, 0x60218627633fb1b6
        .quad   0x74a6d4d7c4721234, 0xd70ef50bb641c971
        .quad   0x062c21cdc174d500, 0x0a722e61598c216e
        .quad   0xb81c78d47685f4f1, 0x76d7bf5c285a4a23
        .quad   0x6d856cee7210139d, 0x4f420fab0b39ea61
        .quad   0x07f652afb971d9ca, 0x358c395a3a1239b2
        .quad   0xf6b5855424c01dc6, 0x63a420b8e400f76a
        .quad   0x958bf3a0917762b5, 0xed6d770d904b048a
        .quad   0x1ad3e5a0098a01ee, 0x70b831fd9f68fc90
        .quad   0x02a3d6df100e417f, 0x10e2a2dcf6bd043f
        .quad   0xf70e80605fda935b, 0x0876ce65ba832f9a
        .quad   0x69494f0e64bc4b5e, 0x306623aadc52ff4a
        .quad   0x9a1200ed2e2876bd, 0xbbe423ec180c3b73
        .quad   0xa00acd25cb7c10c3, 0x58fbaccdd8657634
        .quad   0xfe4bdadb0dc6291d, 0x7ab72a65a5a0d4a0
        .quad   0x9380657f0d7f9653, 0xa40b422aaf40ef76
        .quad   0xebc13e92da89c288, 0xb583b70de56b2c29
        .quad   0x4f3e63cc324a5593, 0x943e172e44fc5411
        .quad   0x853671fa1fa54f99, 0x6ac08c066322051e
        .quad   0x96f60fd2795bf737, 0xc61db31da9b90e9b
        .quad   0x35d65770d1c783ac, 0xe578ee8b3cbadc41
        .quad   0x6b9837360ecd9ac5, 0xe34edd4d6b9d453c
        .quad   0x87f21a07774d78ab, 0x3b0a1dee59e65b99
        .quad   0xdff995357fe0299b, 0x5025b44416f62d05
        .quad   0xb667c4c74c85a51a, 0x8b90c1f45e23297d
        .quad   0x8a16b2cce37d6013, 0xb4ea321aac5f6d9a
        .quad   0x125777a2a47b07cf, 0x1bb430ef17c8a3f4
        .quad   0xa0f17fa220d3cbac, 0x94ad06eb2d46f4b7
        .quad   0x89914eca845357c9, 0x4bcaf2452f21e53f
        .quad   0x3421531357ab68a4, 0x8adf3087ee64fd00
        .quad   0x395d38b8e92d20bc, 0x93ab5f2cea6c03dd
        .quad   0xc20a8f7466ea7e53, 0xa2b7aaa8494f51ff
        .quad   0xdcd6b18c33e97901, 0x926c1540cf71d9f3
        .quad   0x98870a4ea1edd7e7, 0x0d5996a9c8010e08
        .quad   0xdd36b446b4d115ae, 0xbf2f21768839ed77
        .quad   0xc99745ad489a40c4, 0x279c1ebbb1d53da7
        .quad   0x2106e71b24760cb3, 0xd52d649a9303d35a
        .quad   0x51d563b991d436ba, 0x191b6bcf2e6e7565
        .quad   0x95fbb0de72c6e548, 0x03396697e2242f23
        .quad   0xa4cee8b53a7d3aec, 0x0923cfab9844f747
        .quad   0xd179b3576e51cc60, 0x44f3927752d3e10d
        .quad   0x35868a97142c2e68, 0x213f7ffe8b6cbff5
        .quad   0x998fd3a1158da9ca, 0x09833d2b08414570
        .quad   0x527df164826d5959, 0x8500d2964f37520e
        .quad   0xe38c66e1d9237fb4, 0x2e490e28cae5f95e
        .quad   0xc66802d9fe797932, 0xb6ad444d8395fb64
        .quad   0xa1eb8a97055857a0, 0x9f2931f1d74a9b7a
        .quad   0x1ad0d9ebcbafaf16, 0xd607624dfcc3877f
        .quad   0xed185e1d68cc3c54, 0xa4d405c554376e08
        .quad   0xfa31cafb44831f95, 0x1f4f3209707c6a78
        .quad   0xfbbb691324317ae5, 0x645a94aa5afcd179
        .quad   0xbfac172380cacf60, 0x3275b4e5fe3acbae
        .quad   0xc4d49c1d1b72c3fb, 0x5fe3248912e28c11
        .quad   0xc7e057a99977a788, 0xd5ec2fa9d1b06722
        .quad   0xdb6d9eb76e4ccb26, 0xe067b0b1d600b94e
        .quad   0x8496d2f626ddf37c, 0xf27f2d858b304bfd
        .quad   0x242d31c961238480, 0xd698a5d68cf2d684
        .quad   0xf7e86ecd0b3ec50c, 0xb6fcf558bec984b8
        .quad   0x6a95975c8ed97d6d, 0x300763e9013aa903
        .quad   0x53e9e652e4acda2c, 0x3701348539ae80c5
        .quad   0x7837cd551349da2f, 0x15ce3557947d496a
        .quad   0xca95fe37a81c1da6, 0x7132f7ef9d12fa0a
        .quad   0x2634ecd78150a776, 0xfcc93424fad3de60
        .quad   0xaa827a3e38023c1c, 0xfaae4bd9b5f3014b
        .quad   0x4cc27fa0868866f0, 0x24312dbd18fdee19
        .quad   0x4c92ae7853784be1, 0x97653bae06356abf
        .quad   0x1fb69d0e2a8b8d9a, 0x17f3fde7e505e539
        .quad   0x554ac3015a128b03, 0x31c16a314f174c8b
        .quad   0x19666a67685fcb31, 0x6ee37df477ff3126
        .quad   0x1f5b482024f20768, 0x0c468062cb0b6d67
        .quad   0x10c55b3cd0ed5213, 0xdfe14ce26559465b
        .quad   0x216325c2913b6f93, 0xc2f28e732a54412d
        .quad   0x4b3c468b5d92dd50, 0x0f066483fc1decb4
        .quad   0x5d260a1df19a0e2b, 0x7ac0fa0f714f75b4
        .quad   0x4d3e6804747bb818, 0x772b60acbe8aa93c
        .quad   0x2cc1d4ad3c9dc7d0, 0xe33d7b617c923f4e
        .quad   0xceb094ab77a7d5a8, 0xb68c0ce1c4b88907
        .quad   0x8151ed76c09b7f2d, 0x0a93d9c05a068d29
        .quad   0x8f126a68a0c1685e, 0x4e7c9c427a32ed06
        .quad   0x5c0bf061c647f1de, 0x384bef8148ecbfa0
        .quad   0xe918383592ca9193, 0x8d687f414cd5e8d7
        .quad   0xf4ce25100a340f8a, 0x527dc911d6b96f32
        .quad   0x1b62474666809658, 0x24f5fcb02f749a34
        .quad   0x55017a6424f5f046, 0xc647f37de58aee26
        .quad   0x6aa65bf4b41fb20d, 0xf59434c7ec38a7d5
        .quad   0xd62f670c75020c42, 0xc0140b4f84fc9e82
        .quad   0xbab68fc45e66f2f1, 0xa0ea7b36a978b49e
        .quad   0x27ea5a129b3df18c, 0xf88ccd87d8fdef43
        .quad   0x76ed7a2e126bd8d7, 0x99bcc2d8684e84d9
        .quad   0x42346ad8c688ea3c, 0x60ed823f7cf3feb0
        .quad   0x8a8134ea948be19a, 0x31a5142cc46670d4
        .quad   0x9406097b3d2dbb37, 0x7b74a43c5ce6eab4
        .quad   0x7f3bb9d1c793caab, 0x2b3c35d628109569
        .quad   0x8c791365c146489d, 0x9e66a833b14e7d5b
        .quad   0xd571e81c8880a331, 0xafb64eeb0f6bf766
        .quad   0x0617776dc7e1fe0a, 0xf92f445308d37c97
        .quad   0x125dbea81d5cc70a, 0x3d67ae3f38823471
        .quad   0x04409b381c334d0b, 0x94595dc865e2d8e7
        .quad   0x2f8745067444ebd0, 0x5099feddf60a449d
        .quad   0x3d49aa83a8ad6bc6, 0x351ca3b8d23eb010
        .quad   0x36e073b853bebc2e, 0x3a8418e72ac7b55f
        .quad   0xeec3a923a6a396d9, 0x6e2787f1b4628dd7
        .quad   0x5ee2688229eb2767, 0xc9cec169d3a4f939
        .quad   0x239ff38a8e056c02, 0xda7d8ca70146d34a
        .quad   0x6b78766e49faf1d9, 0x08824c4a159805fa
        .quad   0x5a0df0a28d552963, 0x901730d0d3a0137e
        .quad   0xeedbdb9de18b6153, 0x8d923ece9d8e766b
        .quad   0xbcfa5d9fbccdf74e, 0xa2441a8bc8d183ed
        .quad   0x2e24ca4dcd313e76, 0x2e7fd00c4658f2e4
        .quad   0x09ebeb9e8711e7db, 0xa12250d64810a088
        .quad   0x4f979cf9cd878ebf, 0xd77ba58bbf619c58
        .quad   0xb61db103f4efaed4, 0x4afd1e089a334916
        .quad   0xb7f3cb63633df487, 0x178b64413e63902e
        .quad   0xc93793d0cab7e319, 0x7e0e44b433336c90
        .quad   0x1111c71cca949658, 0xb88f6897d3c1fa62
        .quad   0xbe375d3a2806fd37, 0x67b96ec30c70fae4
        .quad   0x074df21c836af6ce, 0xd545ebc8a15fd703
        .quad   0xbe4b7a48c23da01f, 0x9e328800fa6ecca3
        .quad   0xc7c33858c47ca8ac, 0x70dfdf840e76582d
        .quad   0x297133c83368196d, 0x4cc5bf743dace0d7
        .quad   0x1d0edfc421ad447f, 0x1bf3f46336769f5b
        .quad   0xb42bc3ade3070aac, 0x735d41653ed7611c
        .quad   0xc973eb2b42f79889, 0x2e0e71bc93a54e44
// y planes of table 3
        .quad   0x28136fbe7a21c451, 0x9437fe89cb995839
        .quad   0x96cc95d1324eaa2e, 0x0770977e36d88729
        .quad   0xc9e4ef8b691d9950, 0xa70a2814b3a83d21
        .quad   0x061eb8b6a8cb9c2f, 0x090d97e82c5c006a
        .quad   0x6586b7ed9f5a3b47, 0xc6b78d1f7cf93ad3
        .quad   0xae74ef27dbeab76d, 0x5cd470e4fd5eeac3
        .quad   0x6de8fec7da171a02, 0x5a3fd1b8cf17f49b
        .quad   0xed78700b49393345, 0x06cf17c080a846be
        .quad   0xb5d950321fa0e55d, 0x984f4826795495fb
        .quad   0x12e51d2a9f21a718, 0x4f5de3d30e317e27
        .quad   0xc47e836449393ea7, 0xf1164beed6eb0b7e
        .quad   0xb5bb3f0318258ca9, 0x1e360f6e8b965c3d
        .quad   0x7f23f5fbb67067a1, 0x5a1d07ab6e20f53a
        .quad   0x50fa101cb4d4f4c2, 0x31173ecad268ecf0
        .quad   0x6512c812233ee66f, 0xc1118199438d9550
        .quad   0xce2799690adadacd, 0x33018975b6d4deb7
        .quad   0x4655e0ced4bb677d, 0x8493a75bb5cdb862
        .quad   0xeba0b91cb85f5ddc, 0x55bc7f12c39d64c6
        .quad   0xc9a24b38d834b319, 0x493de38e57eabf73
        .quad   0xf3673af8701883cd, 0x9b4c8b7d8f2a6363
        .quad   0x9398fbbdb990d31d, 0x284b7a8bb5d48580
        .quad   0x97c317f683888e35, 0xbddb1935b0ef5278
        .quad   0xd13725510818eb0b, 0x2a8c919fe35a92f1
        .quad   0xa2145ee8791a5e60, 0x499a2f95188ac050
        .quad   0xe153e212d36c98ba, 0x414dc8ec44c62ced
        .quad   0x6a2de5432b153d32, 0xe11a488793427f33
        .quad   0x7df14cbc4e453975, 0xa212c8e6b2927df9
        .quad   0xc4ce004483b48836, 0x83b7394c3f91ead5
        .quad   0x5a7fbe2af93cf8d2, 0x24b5487ce1c76023
        .quad   0x13823362ab257f53, 0xa29dbf6f77445589
        .quad   0x15a9d6ea0ec1ed54, 0xe69e7986fa1fabcf
        .quad   0xa1caa5fdba4d62b7, 0xb75688d738f9ca70
        .quad   0x7eb065fd97833bee, 0xf638cae5b4fba0ce
        .quad   0x894bf621718ec14f, 0x070354d3bc5a0db6
        .quad   0x407d4544d88875d6, 0xe539a492c6354e42
        .quad   0xf5e44949160155e2, 0x155f820c6efaf188
        .quad   0xa32d9047df396fd2, 0xc1616d4f1e01477a
        .quad   0x332c1a0957234f69, 0x33bfa93d1dcc0b04
        .quad   0x40af75bc97aba713, 0xd2032a8cd1484a2d
        .quad   0xc746d0c75d1fa1aa, 0x10d92ece7fc88ead
        .quad   0x6c571e95f95b8682, 0x45b3ba0e577e8176
        .quad   0x1d1c33eba6b53712, 0x0592c971e93a3ff3
        .quad   0xbf080d134460378d, 0x0461f549c151b90b
        .quad   0xc27ac0d5a9df1651, 0xeb43663e2ec717c3
        .quad   0x6d709cbaa5ed56af, 0x20fa2c8aaa300ae6
        .quad   0x210f7eb91db9576c, 0x9abb0427037632e3
        .quad   0xd2e3cdf137664266, 0x6a1eb32cd8f68308
        .quad   0x1e588cb7a00807b2, 0xc30bc45920673a59
        .quad   0xbda4adeab21d4384, 0xc4f8f7818cdcf211
        .quad   0x616d725c8b8f40e0, 0x8bd272134873e0a7
        .quad   0x952aa8a4e7903c81, 0x218ab626541dca11
        .quad   0x2cb6060708477f3b, 0xfa10bf8ac051eb59
        .quad   0x926159115b0596df, 0xf244dcf9156b5b18
        .quad   0xd6c8f7cc8beebb85, 0x87ed45d28da7b8e1
        .quad   0x5c3ca206c38b3e3d, 0x2312cb8becfa699b
        .quad   0xb59c315b9967788e, 0xe45570da9abbcd8d
        .quad   0x8f351c3f9d0265ae, 0xd90a62ba71b61597
        .quad   0x603b5c8027207e56, 0xd6f9e22fe6423a4d
        .quad   0x7c21bad1c57ea6cc, 0x10dda5285562fadd
        .quad   0x17f67984020bb53b, 0x4d97fc6164d689e0
        .quad   0x836f683da9cfc94a, 0x94e1ba450def07ec
        .quad   0xd2fbf6f1a014dad5, 0x2dcd8812374711f9
        .quad   0x3c7523d0aff82686, 0x198f161328094ce1
        .quad   0xd197ed60d87b9734, 0xfd86985f28ce4af4
        .quad   0x267db6ac72e94b23, 0x9cf7f7670ae41639
        .quad   0x3378c6c7e07c43c1, 0x644a2d12d2aa1e43
        .quad   0x6c62a84caa5c5bd4, 0x41b7755d77267e05
        .quad   0x13fe3e7be3e8ceba, 0x396b6a8b6602a35b
        .quad   0x67c815721e71f7f3, 0xc7b9c4fb4504145d
        .quad   0xd2e70bc7ebcee8bd, 0xcfbcbd3a92e2a7d7
        .quad   0x79adba9326556bb6, 0x5a64be7a4bd853db
        .quad   0x9856f3d850ae055b, 0x7c53b6f297e1b79e
        .quad   0x38ba993b51ca84e4, 0xded291f4e7aadd34
        .quad   0x7b0c5a42be12266f, 0x0e675b47d62db1df
        .quad   0x9c5faaeb8d9e6f5e, 0x75efd497ba6c25c5
        .quad   0x17cb674353d918c0, 0xba8a866a53ce563e
        .quad   0x9db587505ef1029c, 0xfdbf903fd661de84
        .quad   0x06f699b005ee62e4, 0x9e85fafb1302f593
        .quad   0x2a516948453953f5, 0x3ac515c5a20b515e
        .quad   0x4e7b59319236f06a, 0x69b13b0a3adeeae4
        .quad   0x85eac6bee8f158fa, 0xb11d65b06b9fc0b6
        .quad   0xc6145920bfde47f6, 0x4f975385a7e2c013
        .quad   0x2c0bf4823450db59, 0xdbc11930dd034ccf
        .quad   0x14bfaa51cd47f98e, 0x4befbef4a9614714
        .quad   0x83b7085785b234a0, 0xa877f552993e22b8
        .quad   0xef9803f93ef5f551, 0x8be9025f6b959670
        .quad   0xb968add07d9216ed, 0x1201cad5e1e0e253
        .quad   0x9edd88f15b2f40dc, 0x1e48c11902d9efbb
        .quad   0x634366ce5aac32ce, 0x8f4079c7395e3bc8
        .quad   0x019ed6cf91af4e41, 0x1b00e36e465ba192
        .quad   0x4c79024190146dd9, 0xa0b4a0e72bb62775
        .quad   0xa95d9d175aeb9fb4, 0xe0fee431e765c949
        .quad   0x64ddc6abe6958425, 0x4629a2e76e6af954
        .quad   0x3e8aaae799f8b449, 0x5c80cff3e280ce04
        .quad   0x77d6b17117cead0c, 0xe4328796fb4f253a
        .quad   0xb4683d5a282166a4, 0x3ea1abf54a420813
        .quad   0x2db936f81195755c, 0xf2c575ce76792159
        .quad   0x91a0506cb5b1bb40, 0xba77e40ce96dc7c5
        .quad   0xcd35022d38e5492f, 0x3a9f17879ae1effb
        .quad   0xbd347eabcc659b0a, 0x1fada6d8c27a2c92
        .quad   0x98a9f5bad94471e6, 0x7b04dbc5d5221bd9
        .quad   0xb8b52a6b17c506e7, 0xc9ab6129863aa5c4
        .quad   0x8a631427483cfae9, 0xbc9e958b8c381011
        .quad   0xa7e8d2d40db66346, 0x86ff547ad056b0f3
        .quad   0xcbabdb98c8a93a01, 0x812d3ea80c20144a
        .quad   0x8cf636156f49a72f, 0xa74208fdddad4000
        .quad   0x984f8ba3f699cdb9, 0x00d85017519f8906
        .quad   0x6c1a3f61316cc698, 0x2a8bf4d103571bf5
        .quad   0x1015992345bcc3e3, 0xc9c0364a69e2cc3c
        .quad   0x9a7d74dca0bf5d85, 0x3fe4e6d3055ccba5
        .quad   0xab00633e8f8cf7df, 0x702491fc548c80a4
        .quad   0x3302fc15de764e22, 0x9de9e7e1a3944ba9
        .quad   0xf55b6db99c8a2f41, 0x30fda7f4f4f67a8d
        .quad   0x2922afd5ab99a0c4, 0xe37ca8ce06f4c88f
        .quad   0xc257f3bc172f4628, 0xc3d5cee5029fba72
        .quad   0x71005d7b5e65c040, 0x1090220ba9b563b4
        .quad   0xc7e82e39818c4187, 0x43ea78dd0d514b4b
        .quad   0x2af6858d46246ebc, 0x295c94be548b66f1
        .quad   0x8a1ac7a660bf1b86, 0x7f9d92e9e1f9c757
        .quad   0x8103bdd4cc06d9e3, 0x5578b08d356a0700
        .quad   0x4d601655a9a84178, 0x7127c7fcff023aa8
        .quad   0x0d3229f48652edd7, 0x8554344153ca7031
        .quad   0x62bf387a7c13900d, 0xd31b021916a33f74
        .quad   0x911b272b16f60daf, 0x0a8085278ba3a642
        .quad   0x64009cbb2f3af349, 0xe6dbe53194849e86
        .quad   0x83bcfb038e57607d, 0x581bc8528fdcb2fc
        .quad   0x6ce99997e550b58f, 0x119bd6f18061f0fa
        .quad   0xd72d225e57c9648e, 0x7fafc1ab6d6a7534
        .quad   0x5b3849208ff38f76, 0xdfd0315872358fc3
        .quad   0x66167f58dec1ab9b, 0xa34eb6b58239312b
        .quad   0x6b261371b3861b32, 0xa83e7b134d1af8c1
        .quad   0x4d62c15401c1a859, 0xf33255a586805863
        .quad   0xb7b05956336635ef, 0x1a09f48ee30bdb1d
        .quad   0xcf9d66c4cea9ddfd, 0xbf70e8f0b0a3653a
        .quad   0x17d409882bfe2462, 0xf3ebc87a5be794b2
        .quad   0x8ba632039644f4b3, 0x480219a4b5368e60
        .quad   0x7fc85f98da20b6a4, 0x388d34fd18aaa7f4
        .quad   0x7c16a4b2962b0abb, 0x790c1f64f2c93823
        .quad   0xd84a3cff547bae78, 0x2836183b45b63f07
        .quad   0x47d4579f3ea0db08, 0x55dc59fa9fbd742c
        .quad   0x1f7e15a20c34b6e1, 0xd21ed5192d8f7b6d
        .quad   0x428a9574be380619, 0xd65ec48da073daa1
        .quad   0x5c284c7945b586b7, 0x48ca522306848def
        .quad   0x88c9033cbdec2cbf, 0x9e3cc97cdc8cfedf
        .quad   0xaea8030e89cf15ea, 0xd1a8cf49e57e0cc3
        .quad   0x11efd1eed7dd7ccd, 0x54e852093f620607
        .quad   0xeea64cb53110a52a, 0xd58886906c758c9d
        .quad   0xf88b3d7099b1076b, 0x2af8d4f253d4dfc7
        .quad   0x9b9c5af24044370f, 0xa40e48a1c738f14f
        .quad   0xa5b47f9c0f885969, 0x7ab9c93120147b98
        .quad   0x83cd7fe31fbf8579, 0x95fccb0319227cdd
        .quad   0x83e0088833c38842, 0x4b28b4adcbb19ff4
        .quad   0x38b05eeb3bf47822, 0x7eeeda0dd2f9a908
        .quad   0x30da92360945809c, 0x5acd54fee9dd4088
        .quad   0x3fa6a191467d8871, 0xfea1a3e5118bfb80
        .quad   0x1d9701aac6c341bc, 0xb12c5b86d2665923
        .quad   0xf7cb4adcdfe010f8, 0xa6e2de7941c3f1f6
        .quad   0x245cd71fb4e30e0a, 0x6102ca3c91e5535f
        .quad   0x8819501f750763d8, 0x012f8bf6669fdcfc
        .quad   0x63c75f5d93658a8a, 0xf0085b6507149b01
        .quad   0x071436126c34ff22, 0x734e252871e675ce
        .quad   0x1ec8650e30173164, 0x2e68dce0231c4075
        .quad   0xf893e1793d3d221e, 0x30c82446fad5d982
        .quad   0xa3d1361a272a4067, 0x5a45f4d8510975ae
        .quad   0x1bbdcb0cb5d5b771, 0x260667654efd0c98
        .quad   0x753ba8b6d6d1c3b4, 0x31ac2dccde7f3e66
        .quad   0x6fa778530314485d, 0xa6fdf062658cb9e7
        .quad   0xea04e3a6f8baf01c, 0x1986954b7802d743
        .quad   0xe59853c47fa0b6fa, 0x1cea9351efa341d1
        .quad   0x4cdac0292f128f31, 0x11a6a028986a9e72
        .quad   0x8d41c267731092c6, 0x0208f98aab5b58af
        .quad   0xaf942f36dfaea2cd, 0x5707c890e6b6732c
        .quad   0x290af4553d452a35, 0x9ec50c61f97f1ea5
        .quad   0x3fb67716a43a4e7d, 0x49b0ec08a9c29d27
        .quad   0x360e6e86657dbdb3, 0x6d26355ab5f2d68c
        .quad   0x5b471a6c19eda8aa, 0x2981a9b1096516f4
        .quad   0x3955fbd5aec4469b, 0xe4a3905578a51a88
        .quad   0x21f7d105db10d8ff, 0xc1db1bb0ac01e0a8
        .quad   0xdf9bf40c72a4c7c8, 0x1cf0023e2919b109
        .quad   0xccd25cddbfea4259, 0x301c63d0a0e0f194
        .quad   0x7e8d605e84775884, 0xd6a3600e3d274049
        .quad   0xb600250594c872db, 0xfd48698d05c9f335
        .quad   0x89c643abbd0db533, 0x8b472361de9c41cd
        .quad   0x676509bf997a46ed, 0x59bb22ee7cedf216
        .quad   0x5b0801a82a412e73, 0xc7558ea5f8d62b85
        .quad   0xe87f470ac904fd51, 0x1347e47230dc1968
        .quad   0x0764c733cc296187, 0xd5ae8f6e64e9fcc6
        .quad   0xf212408768556749, 0x94c7d812963b1270
        .quad   0xcbf9b583a2d57cec, 0x41d744b8da6b606d
        .quad   0x193dcaa19ab6426b, 0xf3b280c26333458d
        .quad   0xbc7acee65c387716, 0x66a23129e4be8f0e
        .quad   0x7f843609da6fcf02, 0xbcc581d820856f19
        .quad   0x864ff548256fa045, 0xf1a38484d85d9be3
        .quad   0x96ba89d0824f7aa5, 0x97d3e8a092bac6e6
        .quad   0x5fb0625e66e1ec2f, 0x444ebd0a58ff4725
        .quad   0x198c44fffa4dec46, 0x9645ea2c0d275928
        .quad   0x37781c7bc5586c62, 0x5899d08df7d02022
        .quad   0xb560fd1c1bd5bcaf, 0xfb10d3c4b469cf9c
        .quad   0xe36c35b5f7ecc40b, 0xa22b1b9e7edf91e2
        .quad   0x61bc2378f808b243, 0xdf917d2ca63da60c
        .quad   0x3cef6009473a2836, 0x863c041d7be28ee8
        .quad   0xbfa77db0f9905922, 0xdba0b9c3c20ca104
        .quad   0xe802b96c324adcd6, 0xfd8f1c57d8d02be5
        .quad   0x2fe6d2f7f98b33f0, 0x4b294a2f1edf3f3c
        .quad   0xf3dfbcc227a34c78, 0x56e5a5bf1369d29e
        .quad   0xd9550b7308f52aee, 0x25b4a0a870a34a88
        .quad   0x6781666915538eb4, 0xc38606a02559b6f1
        .quad   0x21c9b22e0eeb132d, 0xfdde87c057ffef0d
        .quad   0xc1155f156805e108, 0xadde015d79fcc9f3
        .quad   0xb42fffdad3254024, 0x9f0fb75949329d0d
        .quad   0xb02afb7e6f0593f0, 0xee5ffd7e411b8c17
        .quad   0x3c6d12f09b5fce40, 0x904673badb156db5
        .quad   0xaec52d8cf2b5a20d, 0x738667b4ce69b6d7
        .quad   0x3c65ffe31c1cacf0, 0x53b96aae6bf0b384
        .quad   0x215dfec332fdff02, 0xd1fb919aac81c62a
        .quad   0x1fdae4aa1f336eea, 0xb043e05277e3f8c5
        .quad   0xd56bf80d4f1545ec, 0x8fffe6ac86a2147f
        .quad   0xfe66aee5650b43f1, 0x06fea58f1c032178
        .quad   0xc7d56d06bd91049d, 0x6e819a1d06ab9109
        .quad   0x13c4d81203d8a2c9, 0x2ce87e193f37a055
        .quad   0x6c5c5995abf3caa5, 0x800c8cfa740eaff1
        .quad   0x950f9bcee9bcf4ea, 0x7b608396deb06017
        .quad   0x1ababe554be22349, 0xd25a8b6fa0ce7f69
        .quad   0xa33c336cb66699f4, 0xf3bfb6b8f2dc37bf
        .quad   0x67a1d08c6e77a7a8, 0xc86133fbbf9d96e7
        .quad   0xe8736cf57667e65e, 0xdf42ceacc048dfa6
        .quad   0x0909c470e169d6e8, 0x4417a45c7997df56
        .quad   0x792ffff0ffab547d, 0x8c314610cf36e46f
        .quad   0x80a024aa416cdb86, 0x2e3910317de36802
        .quad   0x960b83043d02826b, 0x1481925119d2f847
        .quad   0x18036de7e9a25741, 0x4f1ce7ad6a05f372
        .quad   0xbdff6e050782be91, 0x1fa5197aab1f395f
        .quad   0xd19085a63a1adb1f, 0x1160ab129eb85ad2
        .quad   0xe811d3620ccb752f, 0xbf440614b2e264f4
        .quad   0xab656f75f859bf37, 0xf1e85608f834c824
        .quad   0xe0bef1feb3e18dcb, 0x85ed78965f1152d8
        .quad   0x37fcd5082a00b440, 0x9889a980178f700d
        .quad   0x33f1514a5cc2e85b, 0xd462a15700c480ea
        .quad   0x76f8c12b18778b17, 0xee2aab6fb5943140
        .quad   0x1cd1c34bf0bef926, 0x4dad2a9260f597dc
        .quad   0x0f6451b82f3f9512, 0x8c927364036ce13e
        .quad   0xccafa43b1293ba32, 0xc4f14a33ae174d7e
        .quad   0x7ec8f45953fc71b8, 0xf0310a363cfb86cb
        .quad   0x8dbb52d2ccd0c692, 0x9f6c7281b518091c
        .quad   0xaeaad228fd2aab7c, 0x40ef674a12430789
        .quad   0xfd56752b3d83a920, 0x1e00f031f3c5b83d
        .quad   0xfe0a8051b1878f55, 0x2a00b9a765be584f
        .quad   0x9c9cbdbd712cb7cf, 0x685c2911dafac044
        .quad   0xaa5649cb4a76cc9e, 0x8890b1ceabe7ff8f
        .quad   0xf4a973bd5725ba1c, 0x45613a05b4e8a4c4
        .quad   0x6c2fc39c55488ef8, 0xc579bfb97737f32e
        .quad   0x13519a35d263c96b, 0x90349e697d1df0da
        .quad   0x6aaf63f1274b4b20, 0xd816dd80534ee0d7
        .quad   0xbecfad72a7cafc49, 0xd5b4faa110d6c409
        .quad   0xbb5fb547305304f5, 0x8756be9afdda3b58
        .quad   0xcc2232df31c29843, 0x59c7188ca49ece63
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
        .quad   0x0000000000000000, 0x00000000ffffffff
        .quad   0x0000000000000000, 0x0000000100000000
