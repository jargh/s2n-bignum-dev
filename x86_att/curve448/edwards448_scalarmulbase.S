// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Scalar multiplication for the edwards448 standard basepoint
// Input scalar[7]; output res[14]
//
// extern void edwards448_scalarmulbase
//   (uint64_t res[static 14],const uint64_t scalar[static 7]);
//
// Given a scalar n, returns the point (X,Y) = n * B where B = (...,...) is
// the standard basepoint for the edwards448 (Ed448) curve of RFC 8032. Any
// 448-bit scalar can be used. The output is in affine form, X and Y each
// reduced mod p_448 = 2^448 - 2^224 - 1 (7 little-endian words each).
//
// The method is a signed comb (after Mike Hamburg, "Fast and compact
// elliptic-curve cryptography", Section 3.3) with 4 blocks of 8 teeth of
// spacing 15, computed with the complete extended-coordinate formulas on
// edwards448 itself, so no case is exceptional. With e = 1 if k is even
// and e = 0 if k is odd, the recoded scalar u = (k + 2^480 - 1 + e *
// n_448) / 2 = 2^479 + (k + e * n_448) DIV 2 < 2^480 satisfies
// sum_{p < 480} (2 * u_p - 1) * 2^p = k + e * n_448, which is k modulo the
// order n_448 of B. Position p = 120 * m + 15 * t + i (t < 8, i < 15) is
// tooth t of block m in round i, and for i = 14 down to 0 the comb doubles
// the accumulator (except in the first round) and adds d(m,i) * B for
// m = 3, 2, 1, 0, where d(m,i) = sum_t (2 * u_{120m+15t+i} - 1) *
// 2^(120m+15t). Each d(m,i) * B is a precomputed affine point (the digit
// with its top tooth +1, indexed by the other teeth: 128 entries per
// block) or its negation.
//
// All 60 table entries are looked up at the start: the table of each
// block is stored as byte planes (byte j of 16 consecutive entries
// together), and one AVX2 pass of vpshufb selections over all its planes,
// followed by a byte transposition, gives the entries of all its rounds,
// one per byte lane. Every pass reads the whole table of its block, so the
// timing and memory access pattern do not depend on the scalar. The
// negations are applied in the mixed additions. The field multiplications,
// squarings and the final inversion are calls of local copies of
// bignum_mul_p448, bignum_sqr_p448 and bignum_inv_p448, and the additions,
// subtractions and negations are inlined copies of the code of
// bignum_add_p448, bignum_sub_p448 and bignum_optneg_p448.
//
// This version uses the BMI2 and ADX instruction set extensions (MULX,
// ADCX and ADOX), like bignum_mul_p448, and AVX2 for the table lookups.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar
// Microsoft x64 ABI:   RCX = res, RDX = scalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(edwards448_scalarmulbase)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(edwards448_scalarmulbase)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(edwards448_scalarmulbase)
        .text
        .balign 64

// The stack frame: the accumulator (X,Y,Z,T), a temporary for the final
// inverse, the result pointer, the index and negation bytes of the lookups
// (16 per block, byte i for round i), the buffer of the lookup passes and
// the looked-up entries (x,y,k), entry i of block m at SEL + 2688 * m +
// 168 * i. The offsets are written as numerals since the AWS-LC FIPS
// delocator rejects nested expressions.

#define ACC 0
#define ZI 224
#define RES 280
#define IDX 288
#define NEG 352
#define PB 416
#define SEL 928

#define NSPACE 11688

S2N_BN_SYMBOL(edwards448_scalarmulbase):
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
        CFI_CALL(Ledwards448_scalarmulbase_standard)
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

S2N_BN_SIZE_DIRECTIVE(edwards448_scalarmulbase)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_standard)

// The standard ABI code at 4 mod 64 as in the standard version (after its
// endbr64), so that the 64-byte alignment of its local routines, and hence
// all its code, are the same.

        .balign 64
        .byte   0x0f, 0x1f, 0x40, 0x00
Ledwards448_scalarmulbase_standard:
        CFI_START
#endif

// The standard ABI code: the pushes and the frame

        CFI_PUSH(%r15)
        CFI_PUSH(%r14)
        CFI_PUSH(%r13)
        CFI_PUSH(%r12)
        CFI_PUSH(%rbp)
        CFI_PUSH(%rbx)

        CFI_DEC_RSP(NSPACE)

// Preserve the "res" input argument

        movq    %rdi, RES(%rsp)

// Load the scalar k

        movq    (%rsi), %r8
        movq    8(%rsi), %r9
        movq    16(%rsi), %r10
        movq    24(%rsi), %r11
        movq    32(%rsi), %r12
        movq    40(%rsi), %r13
        movq    48(%rsi), %r14

// The recoded scalar u = 2^479 + (k + e * n_448) DIV 2 with e = 1 if k is
// even, else 0, in %r8..%r15 (words 0..7)

        movl    %r8d, %ecx
        andl    $1, %ecx
        xorl    $1, %ecx
        negq    %rcx
        movq    $0x2378c292ab5844f3, %rax
        andq    %rcx, %rax
        movq    $0x216cc2728dc58f55, %rdx
        andq    %rcx, %rdx
        movq    $0xc44edb49aed63690, %rsi
        andq    %rcx, %rsi
        movq    $0xffffffff7cca23e9, %rdi
        andq    %rcx, %rdi
        movq    %rcx, %rbx
        shrq    $2, %rbx
        xorl    %r15d, %r15d
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    %rsi, %r10
        adcq    %rdi, %r11
        adcq    %rcx, %r12
        adcq    %rcx, %r13
        adcq    %rbx, %r14
        adcq    $0, %r15
        shrdq   $1, %r9, %r8
        shrdq   $1, %r10, %r9
        shrdq   $1, %r11, %r10
        shrdq   $1, %r12, %r11
        shrdq   $1, %r13, %r12
        shrdq   $1, %r14, %r13
        shrdq   $1, %r15, %r14
        movl    $0x80000000, %r15d

// The digits: for each round i = 0, ..., 15 (in %rcx, with %rdi = IDX + i;
// round 15 is not used) and block m, the tooth bits 120 * m + 15 * t + i
// of u (bit 120 * m + 15 * t of u >> i, in %r8..%r15 shifted one bit right
// at the end of each iteration) give the index byte IDX[16 * m + i] and the
// negation byte NEG[16 * m + i] (0 or 0xff): the entry is negated if the
// top tooth is 0, and then the index is the complement of the other teeth.

        leaq    IDX(%rsp), %rdi
        xorl    %ecx, %ecx
Ledwards448_scalarmulbase_digitloop:
// Block 0: teeth at bits 0, 15, 30, 45, 60, 75, 90, 105 of u >> i
        xorl    %edx, %edx
        movq    %r9, %rax
        shrq    $41, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r9, %rax
        shrq    $26, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r9, %rax
        shrq    $11, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r8, %rax
        shrq    $60, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r8, %rax
        shrq    $45, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r8, %rax
        shrq    $30, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r8, %rax
        shrq    $15, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r8, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movl    %edx, %eax
        shrl    $7, %eax
        xorl    $1, %eax
        negl    %eax
        xorl    %eax, %edx
        andl    $127, %edx
        movb     %dl, (%rdi)
        movb     %al, 64(%rdi)
// Block 1: teeth at bits 120, 135, 150, 165, 180, 195, 210, 225 of u >> i
        xorl    %edx, %edx
        movq    %r11, %rax
        shrq    $33, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r11, %rax
        shrq    $18, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r11, %rax
        shrq    $3, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r10, %rax
        shrq    $52, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r10, %rax
        shrq    $37, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r10, %rax
        shrq    $22, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r10, %rax
        shrq    $7, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r9, %rax
        shrq    $56, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movl    %edx, %eax
        shrl    $7, %eax
        xorl    $1, %eax
        negl    %eax
        xorl    %eax, %edx
        andl    $127, %edx
        movb     %dl, 16(%rdi)
        movb     %al, 80(%rdi)
// Block 2: teeth at bits 240, 255, 270, 285, 300, 315, 330, 345 of u >> i
        xorl    %edx, %edx
        movq    %r13, %rax
        shrq    $25, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r13, %rax
        shrq    $10, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r12, %rax
        shrq    $59, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r12, %rax
        shrq    $44, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r12, %rax
        shrq    $29, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r12, %rax
        shrq    $14, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r11, %rax
        shrq    $63, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r11, %rax
        shrq    $48, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movl    %edx, %eax
        shrl    $7, %eax
        xorl    $1, %eax
        negl    %eax
        xorl    %eax, %edx
        andl    $127, %edx
        movb     %dl, 32(%rdi)
        movb     %al, 96(%rdi)
// Block 3: teeth at bits 360, 375, 390, 405, 420, 435, 450, 465 of u >> i
        xorl    %edx, %edx
        movq    %r15, %rax
        shrq    $17, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r15, %rax
        shrq    $2, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r14, %rax
        shrq    $51, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r14, %rax
        shrq    $36, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r14, %rax
        shrq    $21, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r14, %rax
        shrq    $6, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r13, %rax
        shrq    $55, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movq    %r13, %rax
        shrq    $40, %rax
        andl    $1, %eax
        leal    (%rax,%rdx,2), %edx
        movl    %edx, %eax
        shrl    $7, %eax
        xorl    $1, %eax
        negl    %eax
        xorl    %eax, %edx
        andl    $127, %edx
        movb     %dl, 48(%rdi)
        movb     %al, 112(%rdi)
        shrdq   $1, %r9, %r8
        shrdq   $1, %r10, %r9
        shrdq   $1, %r11, %r10
        shrdq   $1, %r12, %r11
        shrdq   $1, %r13, %r12
        shrdq   $1, %r14, %r13
        shrdq   $1, %r15, %r14
        shrq    $1, %r15
        addq    $1, %rdi
        addl    $1, %ecx
        cmpl    $16, %ecx
        jne     Ledwards448_scalarmulbase_digitloop

// Point at the table (the plane tables, then the constants of the passes)

        leaq    S2N_BN_SYMBOL(edwards448_scalarmulbase_table)(%rip), %r15

// The lookups: one pass over the table of each block for its 16 lanes

        leaq    (%r15), %rsi
        leaq    288(%rsp), %rdx
        leaq    928(%rsp), %rdi
        leaq    86016(%r15), %rax
        CFI_CALL(Ledwards448_scalarmulbase_pass)
        leaq    21504(%r15), %rsi
        leaq    304(%rsp), %rdx
        leaq    3616(%rsp), %rdi
        leaq    86016(%r15), %rax
        CFI_CALL(Ledwards448_scalarmulbase_pass)
        leaq    43008(%r15), %rsi
        leaq    320(%rsp), %rdx
        leaq    6304(%rsp), %rdi
        leaq    86016(%r15), %rax
        CFI_CALL(Ledwards448_scalarmulbase_pass)
        leaq    64512(%r15), %rsi
        leaq    336(%rsp), %rdx
        leaq    8992(%rsp), %rdi
        leaq    86016(%r15), %rax
        CFI_CALL(Ledwards448_scalarmulbase_pass)
        vzeroupper

// Round 14: the accumulator starts as the entry of block 3, made extended
// with Z = 1 and T = x * y, then the entries of blocks 2, 1 and 0 are added

// optneg_p448(0, [%rsp+414],11344)
        leaq    0(%rsp), %rdi
        movzbl 414(%rsp), %esi
        leaq    11344(%rsp), %rdx
        movq    (%rdx), %rax
        movq    0x8(%rdx), %rcx
        orq     %rcx, %rax
        movq    0x10(%rdx), %r8
        orq     %r8, %rax
        movq    0x18(%rdx), %r9
        orq     %r9, %rax
        movq    0x20(%rdx), %r10
        orq     %r10, %rax
        movq    0x28(%rdx), %r11
        orq     %r11, %rax
        orq     0x30(%rdx), %rax
        testq   %rsi, %rsi
        cmovzq  %rsi, %rax
        negq    %rax
        sbbq    %rax, %rax
        movq    (%rdx), %rsi
        movq    0x30(%rdx), %rdx
        xorq    %rax, %rsi
        movq    %rsi, (%rdi)
        xorq    %rax, %rcx
        movq    %rcx, 0x8(%rdi)
        xorq    %rax, %r8
        movq    %r8, 0x10(%rdi)
        movq    %rax, %rsi
        shlq    $32, %rsi
        xorq    %rax, %r9
        xorq    %rax, %r10
        xorq    %rax, %r11
        xorq    %rax, %rdx
        addq    %rsi, %r9
        movq    %r9, 0x18(%rdi)
        adcq    %rax, %r10
        movq    %r10, 0x20(%rdi)
        adcq    %rax, %r11
        movq    %r11, 0x28(%rdi)
        adcq    %rax, %rdx
        movq    %rdx, 0x30(%rdi)
        movq    11400(%rsp), %rax
        movq    %rax, 56(%rsp)
        movq    11408(%rsp), %rax
        movq    %rax, 64(%rsp)
        movq    11416(%rsp), %rax
        movq    %rax, 72(%rsp)
        movq    11424(%rsp), %rax
        movq    %rax, 80(%rsp)
        movq    11432(%rsp), %rax
        movq    %rax, 88(%rsp)
        movq    11440(%rsp), %rax
        movq    %rax, 96(%rsp)
        movq    11448(%rsp), %rax
        movq    %rax, 104(%rsp)
        movq    $1,  112(%rsp)
        xorl    %eax, %eax
        movq    %rax, 120(%rsp)
        movq    %rax, 128(%rsp)
        movq    %rax, 136(%rsp)
        movq    %rax, 144(%rsp)
        movq    %rax, 152(%rsp)
        movq    %rax, 160(%rsp)
// mul_p448(168,0,56)
        leaq    168(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    56(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
        leaq    8656(%rsp), %rbp
        movzbl 398(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    5968(%rsp), %rbp
        movzbl 382(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    3280(%rsp), %rbp
        movzbl 366(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd7)

// Rounds i = 13, ..., 0: double the accumulator, then add the entries of
// blocks 3, 2, 1 and 0

        CFI_CALL(Ledwards448_scalarmulbase_dbl)
        leaq    11176(%rsp), %rbp
        movzbl 413(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    8488(%rsp), %rbp
        movzbl 397(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    5800(%rsp), %rbp
        movzbl 381(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    3112(%rsp), %rbp
        movzbl 365(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd7)

        CFI_CALL(Ledwards448_scalarmulbase_dbl)
        leaq    11008(%rsp), %rbp
        movzbl 412(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    8320(%rsp), %rbp
        movzbl 396(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    5632(%rsp), %rbp
        movzbl 380(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    2944(%rsp), %rbp
        movzbl 364(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd7)

        CFI_CALL(Ledwards448_scalarmulbase_dbl)
        leaq    10840(%rsp), %rbp
        movzbl 411(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    8152(%rsp), %rbp
        movzbl 395(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    5464(%rsp), %rbp
        movzbl 379(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    2776(%rsp), %rbp
        movzbl 363(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd7)

        CFI_CALL(Ledwards448_scalarmulbase_dbl)
        leaq    10672(%rsp), %rbp
        movzbl 410(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    7984(%rsp), %rbp
        movzbl 394(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    5296(%rsp), %rbp
        movzbl 378(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    2608(%rsp), %rbp
        movzbl 362(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd7)

        CFI_CALL(Ledwards448_scalarmulbase_dbl)
        leaq    10504(%rsp), %rbp
        movzbl 409(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    7816(%rsp), %rbp
        movzbl 393(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    5128(%rsp), %rbp
        movzbl 377(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    2440(%rsp), %rbp
        movzbl 361(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd7)

        CFI_CALL(Ledwards448_scalarmulbase_dbl)
        leaq    10336(%rsp), %rbp
        movzbl 408(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    7648(%rsp), %rbp
        movzbl 392(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    4960(%rsp), %rbp
        movzbl 376(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    2272(%rsp), %rbp
        movzbl 360(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd7)

        CFI_CALL(Ledwards448_scalarmulbase_dbl)
        leaq    10168(%rsp), %rbp
        movzbl 407(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    7480(%rsp), %rbp
        movzbl 391(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    4792(%rsp), %rbp
        movzbl 375(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    2104(%rsp), %rbp
        movzbl 359(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd7)

        CFI_CALL(Ledwards448_scalarmulbase_dbl)
        leaq    10000(%rsp), %rbp
        movzbl 406(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    7312(%rsp), %rbp
        movzbl 390(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    4624(%rsp), %rbp
        movzbl 374(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    1936(%rsp), %rbp
        movzbl 358(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd7)

        CFI_CALL(Ledwards448_scalarmulbase_dbl)
        leaq    9832(%rsp), %rbp
        movzbl 405(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    7144(%rsp), %rbp
        movzbl 389(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    4456(%rsp), %rbp
        movzbl 373(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    1768(%rsp), %rbp
        movzbl 357(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd7)

        CFI_CALL(Ledwards448_scalarmulbase_dbl)
        leaq    9664(%rsp), %rbp
        movzbl 404(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    6976(%rsp), %rbp
        movzbl 388(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    4288(%rsp), %rbp
        movzbl 372(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    1600(%rsp), %rbp
        movzbl 356(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd7)

        CFI_CALL(Ledwards448_scalarmulbase_dbl)
        leaq    9496(%rsp), %rbp
        movzbl 403(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    6808(%rsp), %rbp
        movzbl 387(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    4120(%rsp), %rbp
        movzbl 371(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    1432(%rsp), %rbp
        movzbl 355(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd7)

        CFI_CALL(Ledwards448_scalarmulbase_dbl)
        leaq    9328(%rsp), %rbp
        movzbl 402(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    6640(%rsp), %rbp
        movzbl 386(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    3952(%rsp), %rbp
        movzbl 370(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    1264(%rsp), %rbp
        movzbl 354(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd7)

        CFI_CALL(Ledwards448_scalarmulbase_dbl)
        leaq    9160(%rsp), %rbp
        movzbl 401(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    6472(%rsp), %rbp
        movzbl 385(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    3784(%rsp), %rbp
        movzbl 369(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    1096(%rsp), %rbp
        movzbl 353(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd7)

        CFI_CALL(Ledwards448_scalarmulbase_dbl)
        leaq    8992(%rsp), %rbp
        movzbl 400(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    6304(%rsp), %rbp
        movzbl 384(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    3616(%rsp), %rbp
        movzbl 368(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd8)
        leaq    928(%rsp), %rbp
        movzbl 352(%rsp), %ebx
        CFI_CALL(Ledwards448_scalarmulbase_madd7)

// Now the accumulator is k * B. Convert it to affine form,
// x = X / Z and y = Y / Z, writing to the output

        leaq    ZI(%rsp), %rdi
        leaq    112(%rsp), %rsi
        CFI_CALL(Ledwards448_scalarmulbase_bignum_inv_p448)
        movq    RES(%rsp), %rdi
        leaq    (%rsp), %rsi
        leaq    ZI(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
        movq    RES(%rsp), %rdi
        addq    $56, %rdi
        leaq    56(%rsp), %rsi
        leaq    ZI(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)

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
S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_standard)
#else
S2N_BN_SIZE_DIRECTIVE(edwards448_scalarmulbase)
#endif

// ****************************************************************************
// Local mixed addition (X3,Y3,Z3,T3) = (X1,Y1,Z1,T1) + (x2,y2,k2), with
// the accumulator acc of the caller's frame and the entry (x2,y2,k2) at
// %rbp, negated (x2,k2 := -x2,-k2) if %rbx is nonzero, by the complete
// formulas edwards_exprojadd with a = 1 for the affine point (x2,y2,1,x2*y2)
// and k2 = d_448 * x2 * y2:
//
//   A = X1 * x2, B = Y1 * y2, C = T1 * k2, E = (X1+Y1)*(x2+y2) - (A+B),
//   F = Z1 - C, G = Z1 + C, H = B - A,
//   X3 = E * F, Y3 = G * H, Z3 = F * G, T3 = E * H.
// ****************************************************************************

        .balign 64
S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_madd8)

Ledwards448_scalarmulbase_madd8:
        CFI_START
        CFI_DEC_RSP(392)
// optneg_p448(280,%rbx,%rbp)
        leaq    280(%rsp), %rdi
        movq    %rbx, %rsi
        movq    %rbp, %rdx
        movq    (%rdx), %rax
        movq    0x8(%rdx), %rcx
        orq     %rcx, %rax
        movq    0x10(%rdx), %r8
        orq     %r8, %rax
        movq    0x18(%rdx), %r9
        orq     %r9, %rax
        movq    0x20(%rdx), %r10
        orq     %r10, %rax
        movq    0x28(%rdx), %r11
        orq     %r11, %rax
        orq     0x30(%rdx), %rax
        testq   %rsi, %rsi
        cmovzq  %rsi, %rax
        negq    %rax
        sbbq    %rax, %rax
        movq    (%rdx), %rsi
        movq    0x30(%rdx), %rdx
        xorq    %rax, %rsi
        movq    %rsi, (%rdi)
        xorq    %rax, %rcx
        movq    %rcx, 0x8(%rdi)
        xorq    %rax, %r8
        movq    %r8, 0x10(%rdi)
        movq    %rax, %rsi
        shlq    $32, %rsi
        xorq    %rax, %r9
        xorq    %rax, %r10
        xorq    %rax, %r11
        xorq    %rax, %rdx
        addq    %rsi, %r9
        movq    %r9, 0x18(%rdi)
        adcq    %rax, %r10
        movq    %r10, 0x20(%rdi)
        adcq    %rax, %r11
        movq    %r11, 0x28(%rdi)
        adcq    %rax, %rdx
        movq    %rdx, 0x30(%rdi)
// optneg_p448(336,%rbx,%rbp+112)
        leaq    336(%rsp), %rdi
        movq    %rbx, %rsi
        leaq    112(%rbp), %rdx
        movq    (%rdx), %rax
        movq    0x8(%rdx), %rcx
        orq     %rcx, %rax
        movq    0x10(%rdx), %r8
        orq     %r8, %rax
        movq    0x18(%rdx), %r9
        orq     %r9, %rax
        movq    0x20(%rdx), %r10
        orq     %r10, %rax
        movq    0x28(%rdx), %r11
        orq     %r11, %rax
        orq     0x30(%rdx), %rax
        testq   %rsi, %rsi
        cmovzq  %rsi, %rax
        negq    %rax
        sbbq    %rax, %rax
        movq    (%rdx), %rsi
        movq    0x30(%rdx), %rdx
        xorq    %rax, %rsi
        movq    %rsi, (%rdi)
        xorq    %rax, %rcx
        movq    %rcx, 0x8(%rdi)
        xorq    %rax, %r8
        movq    %r8, 0x10(%rdi)
        movq    %rax, %rsi
        shlq    $32, %rsi
        xorq    %rax, %r9
        xorq    %rax, %r10
        xorq    %rax, %r11
        xorq    %rax, %rdx
        addq    %rsi, %r9
        movq    %r9, 0x18(%rdi)
        adcq    %rax, %r10
        movq    %r10, 0x20(%rdi)
        adcq    %rax, %r11
        movq    %r11, 0x28(%rdi)
        adcq    %rax, %rdx
        movq    %rdx, 0x30(%rdi)
// add_p448(168,400,456)
        leaq    168(%rsp), %rdi
        leaq    400(%rsp), %rsi
        leaq    456(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// add_p448(224,280,%rbp+56)
        leaq    224(%rsp), %rdi
        leaq    280(%rsp), %rsi
        leaq    56(%rbp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// mul_p448(0,400,280)
        leaq    0(%rsp), %rdi
        leaq    400(%rsp), %rsi
        leaq    280(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
// mul_p448(56,456,%rbp+56)
        leaq    56(%rsp), %rdi
        leaq    456(%rsp), %rsi
        leaq    56(%rbp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
// mul_p448(112,568,336)
        leaq    112(%rsp), %rdi
        leaq    568(%rsp), %rsi
        leaq    336(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
// mul_p448(168,168,224)
        leaq    168(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    224(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
// sub_p448(224,56,0)
        leaq    224(%rsp), %rdi
        leaq    56(%rsp), %rsi
        leaq    0(%rsp), %rdx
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
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// add_p448(0,0,56)
        leaq    0(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    56(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// sub_p448(168,168,0)
        leaq    168(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    0(%rsp), %rdx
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
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// sub_p448(0,512,112)
        leaq    0(%rsp), %rdi
        leaq    512(%rsp), %rsi
        leaq    112(%rsp), %rdx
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
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// add_p448(56,512,112)
        leaq    56(%rsp), %rdi
        leaq    512(%rsp), %rsi
        leaq    112(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// mul_p448(400,168,0)
        leaq    400(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    0(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
// mul_p448(456,56,224)
        leaq    456(%rsp), %rdi
        leaq    56(%rsp), %rsi
        leaq    224(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
// mul_p448(512,0,56)
        leaq    512(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    56(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
// mul_p448(568,168,224)
        leaq    568(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    224(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
        CFI_INC_RSP(392)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_madd8)

// ****************************************************************************
// Local mixed addition (X3,Y3,Z3) = (X1,Y1,Z1,T1) + (x2,y2,k2) (T3 is not
// computed: the next operation is a doubling or the final conversion), with
// the accumulator acc of the caller's frame and the entry (x2,y2,k2) at
// %rbp, negated (x2,k2 := -x2,-k2) if %rbx is nonzero, by the complete
// formulas edwards_exprojadd with a = 1 for the affine point (x2,y2,1,x2*y2)
// and k2 = d_448 * x2 * y2:
//
//   A = X1 * x2, B = Y1 * y2, C = T1 * k2, E = (X1+Y1)*(x2+y2) - (A+B),
//   F = Z1 - C, G = Z1 + C, H = B - A,
//   X3 = E * F, Y3 = G * H, Z3 = F * G, T3 = E * H.
// ****************************************************************************

        .balign 64
S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_madd7)

Ledwards448_scalarmulbase_madd7:
        CFI_START
        CFI_DEC_RSP(392)
// optneg_p448(280,%rbx,%rbp)
        leaq    280(%rsp), %rdi
        movq    %rbx, %rsi
        movq    %rbp, %rdx
        movq    (%rdx), %rax
        movq    0x8(%rdx), %rcx
        orq     %rcx, %rax
        movq    0x10(%rdx), %r8
        orq     %r8, %rax
        movq    0x18(%rdx), %r9
        orq     %r9, %rax
        movq    0x20(%rdx), %r10
        orq     %r10, %rax
        movq    0x28(%rdx), %r11
        orq     %r11, %rax
        orq     0x30(%rdx), %rax
        testq   %rsi, %rsi
        cmovzq  %rsi, %rax
        negq    %rax
        sbbq    %rax, %rax
        movq    (%rdx), %rsi
        movq    0x30(%rdx), %rdx
        xorq    %rax, %rsi
        movq    %rsi, (%rdi)
        xorq    %rax, %rcx
        movq    %rcx, 0x8(%rdi)
        xorq    %rax, %r8
        movq    %r8, 0x10(%rdi)
        movq    %rax, %rsi
        shlq    $32, %rsi
        xorq    %rax, %r9
        xorq    %rax, %r10
        xorq    %rax, %r11
        xorq    %rax, %rdx
        addq    %rsi, %r9
        movq    %r9, 0x18(%rdi)
        adcq    %rax, %r10
        movq    %r10, 0x20(%rdi)
        adcq    %rax, %r11
        movq    %r11, 0x28(%rdi)
        adcq    %rax, %rdx
        movq    %rdx, 0x30(%rdi)
// optneg_p448(336,%rbx,%rbp+112)
        leaq    336(%rsp), %rdi
        movq    %rbx, %rsi
        leaq    112(%rbp), %rdx
        movq    (%rdx), %rax
        movq    0x8(%rdx), %rcx
        orq     %rcx, %rax
        movq    0x10(%rdx), %r8
        orq     %r8, %rax
        movq    0x18(%rdx), %r9
        orq     %r9, %rax
        movq    0x20(%rdx), %r10
        orq     %r10, %rax
        movq    0x28(%rdx), %r11
        orq     %r11, %rax
        orq     0x30(%rdx), %rax
        testq   %rsi, %rsi
        cmovzq  %rsi, %rax
        negq    %rax
        sbbq    %rax, %rax
        movq    (%rdx), %rsi
        movq    0x30(%rdx), %rdx
        xorq    %rax, %rsi
        movq    %rsi, (%rdi)
        xorq    %rax, %rcx
        movq    %rcx, 0x8(%rdi)
        xorq    %rax, %r8
        movq    %r8, 0x10(%rdi)
        movq    %rax, %rsi
        shlq    $32, %rsi
        xorq    %rax, %r9
        xorq    %rax, %r10
        xorq    %rax, %r11
        xorq    %rax, %rdx
        addq    %rsi, %r9
        movq    %r9, 0x18(%rdi)
        adcq    %rax, %r10
        movq    %r10, 0x20(%rdi)
        adcq    %rax, %r11
        movq    %r11, 0x28(%rdi)
        adcq    %rax, %rdx
        movq    %rdx, 0x30(%rdi)
// add_p448(168,400,456)
        leaq    168(%rsp), %rdi
        leaq    400(%rsp), %rsi
        leaq    456(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// add_p448(224,280,%rbp+56)
        leaq    224(%rsp), %rdi
        leaq    280(%rsp), %rsi
        leaq    56(%rbp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// mul_p448(0,400,280)
        leaq    0(%rsp), %rdi
        leaq    400(%rsp), %rsi
        leaq    280(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
// mul_p448(56,456,%rbp+56)
        leaq    56(%rsp), %rdi
        leaq    456(%rsp), %rsi
        leaq    56(%rbp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
// mul_p448(112,568,336)
        leaq    112(%rsp), %rdi
        leaq    568(%rsp), %rsi
        leaq    336(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
// mul_p448(168,168,224)
        leaq    168(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    224(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
// sub_p448(224,56,0)
        leaq    224(%rsp), %rdi
        leaq    56(%rsp), %rsi
        leaq    0(%rsp), %rdx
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
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// add_p448(0,0,56)
        leaq    0(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    56(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// sub_p448(168,168,0)
        leaq    168(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    0(%rsp), %rdx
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
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// sub_p448(0,512,112)
        leaq    0(%rsp), %rdi
        leaq    512(%rsp), %rsi
        leaq    112(%rsp), %rdx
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
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// add_p448(56,512,112)
        leaq    56(%rsp), %rdi
        leaq    512(%rsp), %rsi
        leaq    112(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// mul_p448(400,168,0)
        leaq    400(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    0(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
// mul_p448(456,56,224)
        leaq    456(%rsp), %rdi
        leaq    56(%rsp), %rsi
        leaq    224(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
// mul_p448(512,0,56)
        leaq    512(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    56(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
        CFI_INC_RSP(392)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_madd7)

// ****************************************************************************
// Local doubling (X3,Y3,Z3,T3) = 2 * (X1,Y1,Z1) of the accumulator acc of
// the caller's frame (T1 unused), by edwards_prexprojdouble with a = 1:
//
//   A = X1^2, B = Y1^2, G = A + B, H = B - A, E = (X1+Y1)^2 - G,
//   F = 2 * Z1^2 - G, X3 = E * F, Y3 = G * H, Z3 = G * F, T3 = E * H.
// ****************************************************************************

        .balign 64
S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_dbl)

Ledwards448_scalarmulbase_dbl:
        CFI_START
        CFI_DEC_RSP(280)
// add_p448(168,288,344)
        leaq    168(%rsp), %rdi
        leaq    288(%rsp), %rsi
        leaq    344(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// sqr_p448(0,288)
        leaq    0(%rsp), %rdi
        leaq    288(%rsp), %rsi
        CFI_CALL(Ledwards448_scalarmulbase_bignum_sqr_p448)
// sqr_p448(56,344)
        leaq    56(%rsp), %rdi
        leaq    344(%rsp), %rsi
        CFI_CALL(Ledwards448_scalarmulbase_bignum_sqr_p448)
// sqr_p448(112,400)
        leaq    112(%rsp), %rdi
        leaq    400(%rsp), %rsi
        CFI_CALL(Ledwards448_scalarmulbase_bignum_sqr_p448)
// sqr_p448(168,168)
        leaq    168(%rsp), %rdi
        leaq    168(%rsp), %rsi
        CFI_CALL(Ledwards448_scalarmulbase_bignum_sqr_p448)
// add_p448(224,0,56)
        leaq    224(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    56(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// sub_p448(0,56,0)
        leaq    0(%rsp), %rdi
        leaq    56(%rsp), %rsi
        leaq    0(%rsp), %rdx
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
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// sub_p448(168,168,224)
        leaq    168(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    224(%rsp), %rdx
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
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// add_p448(112,112,112)
        leaq    112(%rsp), %rdi
        leaq    112(%rsp), %rsi
        leaq    112(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// sub_p448(56,112,224)
        leaq    56(%rsp), %rdi
        leaq    112(%rsp), %rsi
        leaq    224(%rsp), %rdx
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
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// mul_p448(288,168,56)
        leaq    288(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    56(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
// mul_p448(344,224,0)
        leaq    344(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    0(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
// mul_p448(400,224,56)
        leaq    400(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    56(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
// mul_p448(456,168,0)
        leaq    456(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    0(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_bignum_mul_p448)
        CFI_INC_RSP(280)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_dbl)

// ****************************************************************************
// Byte-plane pass over the table of a block (128 entries) for 16 lookups:
// %rax = the constants, %rsi = the plane table, %rdx = the 16 index bytes,
// %rdi = the entry of lane 0 (lane c at %rdi + 168 * c). The plane buffer is
// in the caller's frame.
// ****************************************************************************

        .balign 64
S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_pass)

Ledwards448_scalarmulbase_pass:
        CFI_START
// The control vectors for the groups g of 16 entries: in lane c,
// (idx[c] XOR 16 * g) + 0x70, whose bit 7 is clear iff entry idx[c] is in
// group g, in %ymm8-ymm15 (both halves)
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
// Bytes 160..167 of the entries: planes 160..167 into rows 0..7 of the
// buffer (16 bytes each), rows 8..15 zero, then transposed: the low 8 of
// the 16 bytes of lane c are bytes 160..167 of its entry
        vpxor   %ymm7, %ymm7, %ymm7
        vmovdqu %xmm7, 552(%rsp)
        vmovdqu %xmm7, 568(%rsp)
        vmovdqu %xmm7, 584(%rsp)
        vmovdqu %xmm7, 600(%rsp)
        vmovdqu %xmm7, 616(%rsp)
        vmovdqu %xmm7, 632(%rsp)
        vmovdqu %xmm7, 648(%rsp)
        vmovdqu %xmm7, 664(%rsp)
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
        vmovdqu %xmm2, 424(%rsp)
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
        vmovdqu %xmm2, 440(%rsp)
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
        vmovdqu %xmm2, 456(%rsp)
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
        vmovdqu %xmm2, 472(%rsp)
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
        vpor    %xmm3, %xmm2, %xmm2
        vmovdqu %xmm2, 488(%rsp)
        vmovdqu 640(%rsi), %xmm0
        vpshufb %xmm8, %xmm0, %xmm0
        vmovdqa %xmm0, %xmm2
        vmovdqu 656(%rsi), %xmm1
        vpshufb %xmm9, %xmm1, %xmm1
        vmovdqa %xmm1, %xmm3
        vmovdqu 672(%rsi), %xmm0
        vpshufb %xmm10, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 688(%rsi), %xmm1
        vpshufb %xmm11, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 704(%rsi), %xmm0
        vpshufb %xmm12, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 720(%rsi), %xmm1
        vpshufb %xmm13, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 736(%rsi), %xmm0
        vpshufb %xmm14, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 752(%rsi), %xmm1
        vpshufb %xmm15, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vpor    %xmm3, %xmm2, %xmm2
        vmovdqu %xmm2, 504(%rsp)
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
        vpor    %xmm3, %xmm2, %xmm2
        vmovdqu %xmm2, 520(%rsp)
        vmovdqu 896(%rsi), %xmm0
        vpshufb %xmm8, %xmm0, %xmm0
        vmovdqa %xmm0, %xmm2
        vmovdqu 912(%rsi), %xmm1
        vpshufb %xmm9, %xmm1, %xmm1
        vmovdqa %xmm1, %xmm3
        vmovdqu 928(%rsi), %xmm0
        vpshufb %xmm10, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 944(%rsi), %xmm1
        vpshufb %xmm11, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 960(%rsi), %xmm0
        vpshufb %xmm12, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 976(%rsi), %xmm1
        vpshufb %xmm13, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vmovdqu 992(%rsi), %xmm0
        vpshufb %xmm14, %xmm0, %xmm0
        vpor    %xmm0, %xmm2, %xmm2
        vmovdqu 1008(%rsi), %xmm1
        vpshufb %xmm15, %xmm1, %xmm1
        vpor    %xmm1, %xmm3, %xmm3
        vpor    %xmm3, %xmm2, %xmm2
        vmovdqu %xmm2, 536(%rsp)
        vmovdqu 424(%rsp), %xmm0
        vmovdqu 440(%rsp), %xmm1
        vmovdqu 456(%rsp), %xmm2
        vmovdqu 472(%rsp), %xmm3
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
        vpshufb 288(%rax), %xmm0, %xmm0
        vmovdqu %xmm0, 424(%rsp)
        vpshufb 288(%rax), %xmm1, %xmm1
        vmovdqu %xmm1, 440(%rsp)
        vpshufb 288(%rax), %xmm2, %xmm2
        vmovdqu %xmm2, 456(%rsp)
        vpshufb 288(%rax), %xmm3, %xmm3
        vmovdqu %xmm3, 472(%rsp)
        vmovdqu 488(%rsp), %xmm0
        vmovdqu 504(%rsp), %xmm1
        vmovdqu 520(%rsp), %xmm2
        vmovdqu 536(%rsp), %xmm3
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
        vpshufb 288(%rax), %xmm0, %xmm0
        vmovdqu %xmm0, 488(%rsp)
        vpshufb 288(%rax), %xmm1, %xmm1
        vmovdqu %xmm1, 504(%rsp)
        vpshufb 288(%rax), %xmm2, %xmm2
        vmovdqu %xmm2, 520(%rsp)
        vpshufb 288(%rax), %xmm3, %xmm3
        vmovdqu %xmm3, 536(%rsp)
        vmovdqu 552(%rsp), %xmm0
        vmovdqu 568(%rsp), %xmm1
        vmovdqu 584(%rsp), %xmm2
        vmovdqu 600(%rsp), %xmm3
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
        vpshufb 288(%rax), %xmm0, %xmm0
        vmovdqu %xmm0, 552(%rsp)
        vpshufb 288(%rax), %xmm1, %xmm1
        vmovdqu %xmm1, 568(%rsp)
        vpshufb 288(%rax), %xmm2, %xmm2
        vmovdqu %xmm2, 584(%rsp)
        vpshufb 288(%rax), %xmm3, %xmm3
        vmovdqu %xmm3, 600(%rsp)
        vmovdqu 616(%rsp), %xmm0
        vmovdqu 632(%rsp), %xmm1
        vmovdqu 648(%rsp), %xmm2
        vmovdqu 664(%rsp), %xmm3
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
        vpshufb 288(%rax), %xmm0, %xmm0
        vmovdqu %xmm0, 616(%rsp)
        vpshufb 288(%rax), %xmm1, %xmm1
        vmovdqu %xmm1, 632(%rsp)
        vpshufb 288(%rax), %xmm2, %xmm2
        vmovdqu %xmm2, 648(%rsp)
        vpshufb 288(%rax), %xmm3, %xmm3
        vmovdqu %xmm3, 664(%rsp)
        vmovdqu 424(%rsp), %xmm0
        vmovdqu 488(%rsp), %xmm1
        vmovdqu 552(%rsp), %xmm2
        vmovdqu 616(%rsp), %xmm3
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
        vmovq   %xmm0, 160(%rdi)
        vmovq   %xmm1, 328(%rdi)
        vmovq   %xmm2, 496(%rdi)
        vmovq   %xmm3, 664(%rdi)
        vmovdqu 440(%rsp), %xmm0
        vmovdqu 504(%rsp), %xmm1
        vmovdqu 568(%rsp), %xmm2
        vmovdqu 632(%rsp), %xmm3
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
        vmovq   %xmm0, 832(%rdi)
        vmovq   %xmm1, 1000(%rdi)
        vmovq   %xmm2, 1168(%rdi)
        vmovq   %xmm3, 1336(%rdi)
        vmovdqu 456(%rsp), %xmm0
        vmovdqu 520(%rsp), %xmm1
        vmovdqu 584(%rsp), %xmm2
        vmovdqu 648(%rsp), %xmm3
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
        vmovq   %xmm0, 1504(%rdi)
        vmovq   %xmm1, 1672(%rdi)
        vmovq   %xmm2, 1840(%rdi)
        vmovq   %xmm3, 2008(%rdi)
        vmovdqu 472(%rsp), %xmm0
        vmovdqu 536(%rsp), %xmm1
        vmovdqu 600(%rsp), %xmm2
        vmovdqu 664(%rsp), %xmm3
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
        vmovq   %xmm0, 2176(%rdi)
        vmovq   %xmm1, 2344(%rdi)
        vmovq   %xmm2, 2512(%rdi)
        vmovq   %xmm3, 2680(%rdi)
// Bytes 0..159 in five blocks k of 16 byte-plane rows (%rdi advanced by 16
// per block): row r of the buffer = planes 16 * k + r | 80 + 16 * k + r,
// then transposed: lane c gets bytes 16 * k .. 16 * k + 15 and 80 + 16 * k
// .. 80 + 16 * k + 15 of its entry
        addq    $1024, %rsi
        xorl    %r11d, %r11d
Ledwards448_scalarmulbase_pass_block:
        leaq    424(%rsp), %r9
        movl    $16, %ecx
Ledwards448_scalarmulbase_pass_row:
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
        vmovdqu %ymm2, (%r9)
        addq    $256, %rsi
        addq    $32, %r9
        subl    $1, %ecx
        jnz     Ledwards448_scalarmulbase_pass_row
        vmovdqu 424(%rsp), %ymm0
        vmovdqu 456(%rsp), %ymm1
        vmovdqu 488(%rsp), %ymm2
        vmovdqu 520(%rsp), %ymm3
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
        vpshufb 288(%rax), %ymm0, %ymm0
        vmovdqu %ymm0, 424(%rsp)
        vpshufb 288(%rax), %ymm1, %ymm1
        vmovdqu %ymm1, 456(%rsp)
        vpshufb 288(%rax), %ymm2, %ymm2
        vmovdqu %ymm2, 488(%rsp)
        vpshufb 288(%rax), %ymm3, %ymm3
        vmovdqu %ymm3, 520(%rsp)
        vmovdqu 552(%rsp), %ymm0
        vmovdqu 584(%rsp), %ymm1
        vmovdqu 616(%rsp), %ymm2
        vmovdqu 648(%rsp), %ymm3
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
        vpshufb 288(%rax), %ymm0, %ymm0
        vmovdqu %ymm0, 552(%rsp)
        vpshufb 288(%rax), %ymm1, %ymm1
        vmovdqu %ymm1, 584(%rsp)
        vpshufb 288(%rax), %ymm2, %ymm2
        vmovdqu %ymm2, 616(%rsp)
        vpshufb 288(%rax), %ymm3, %ymm3
        vmovdqu %ymm3, 648(%rsp)
        vmovdqu 680(%rsp), %ymm0
        vmovdqu 712(%rsp), %ymm1
        vmovdqu 744(%rsp), %ymm2
        vmovdqu 776(%rsp), %ymm3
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
        vpshufb 288(%rax), %ymm0, %ymm0
        vmovdqu %ymm0, 680(%rsp)
        vpshufb 288(%rax), %ymm1, %ymm1
        vmovdqu %ymm1, 712(%rsp)
        vpshufb 288(%rax), %ymm2, %ymm2
        vmovdqu %ymm2, 744(%rsp)
        vpshufb 288(%rax), %ymm3, %ymm3
        vmovdqu %ymm3, 776(%rsp)
        vmovdqu 808(%rsp), %ymm0
        vmovdqu 840(%rsp), %ymm1
        vmovdqu 872(%rsp), %ymm2
        vmovdqu 904(%rsp), %ymm3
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
        vpshufb 288(%rax), %ymm0, %ymm0
        vmovdqu %ymm0, 808(%rsp)
        vpshufb 288(%rax), %ymm1, %ymm1
        vmovdqu %ymm1, 840(%rsp)
        vpshufb 288(%rax), %ymm2, %ymm2
        vmovdqu %ymm2, 872(%rsp)
        vpshufb 288(%rax), %ymm3, %ymm3
        vmovdqu %ymm3, 904(%rsp)
        vmovdqu 424(%rsp), %ymm0
        vmovdqu 552(%rsp), %ymm1
        vmovdqu 680(%rsp), %ymm2
        vmovdqu 808(%rsp), %ymm3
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
        vextracti128 $1, %ymm0, 80(%rdi)
        vmovdqu %xmm1, 168(%rdi)
        vextracti128 $1, %ymm1, 248(%rdi)
        vmovdqu %xmm2, 336(%rdi)
        vextracti128 $1, %ymm2, 416(%rdi)
        vmovdqu %xmm3, 504(%rdi)
        vextracti128 $1, %ymm3, 584(%rdi)
        vmovdqu 456(%rsp), %ymm0
        vmovdqu 584(%rsp), %ymm1
        vmovdqu 712(%rsp), %ymm2
        vmovdqu 840(%rsp), %ymm3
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
        vmovdqu %xmm0, 672(%rdi)
        vextracti128 $1, %ymm0, 752(%rdi)
        vmovdqu %xmm1, 840(%rdi)
        vextracti128 $1, %ymm1, 920(%rdi)
        vmovdqu %xmm2, 1008(%rdi)
        vextracti128 $1, %ymm2, 1088(%rdi)
        vmovdqu %xmm3, 1176(%rdi)
        vextracti128 $1, %ymm3, 1256(%rdi)
        vmovdqu 488(%rsp), %ymm0
        vmovdqu 616(%rsp), %ymm1
        vmovdqu 744(%rsp), %ymm2
        vmovdqu 872(%rsp), %ymm3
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
        vmovdqu %xmm0, 1344(%rdi)
        vextracti128 $1, %ymm0, 1424(%rdi)
        vmovdqu %xmm1, 1512(%rdi)
        vextracti128 $1, %ymm1, 1592(%rdi)
        vmovdqu %xmm2, 1680(%rdi)
        vextracti128 $1, %ymm2, 1760(%rdi)
        vmovdqu %xmm3, 1848(%rdi)
        vextracti128 $1, %ymm3, 1928(%rdi)
        vmovdqu 520(%rsp), %ymm0
        vmovdqu 648(%rsp), %ymm1
        vmovdqu 776(%rsp), %ymm2
        vmovdqu 904(%rsp), %ymm3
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
        vmovdqu %xmm0, 2016(%rdi)
        vextracti128 $1, %ymm0, 2096(%rdi)
        vmovdqu %xmm1, 2184(%rdi)
        vextracti128 $1, %ymm1, 2264(%rdi)
        vmovdqu %xmm2, 2352(%rdi)
        vextracti128 $1, %ymm2, 2432(%rdi)
        vmovdqu %xmm3, 2520(%rdi)
        vextracti128 $1, %ymm3, 2600(%rdi)
        addq    $16, %rdi
        addl    $16, %r11d
        cmpl    $80, %r11d
        jne     Ledwards448_scalarmulbase_pass_block
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_pass)

// ****************************************************************************
// Local copies of bignum_mul_p448, bignum_sqr_p448 and bignum_inv_p448
// ****************************************************************************

        .balign 64
S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_bignum_mul_p448)

Ledwards448_scalarmulbase_bignum_mul_p448:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(64)
        movq    %rdi, 0x38(%rsp)
        movq    %rdx, %rcx
        xorl    %ebp, %ebp
        movq    (%rcx), %rdx
        mulxq   (%rsi), %r8, %r9
        movq    %r8, (%rsp)
        mulxq   0x8(%rsi), %rbx, %r10
        addq    %rbx, %r9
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
        adcq    %rbp, %r15
        xorl    %ebp, %ebp
        movq    0x8(%rcx), %rdx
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
        mulxq   0x30(%rsi), %rax, %r8
        adcxq   %rax, %r15
        adoxq   %rbp, %r8
        adcq    %rbp, %r8
        xorl    %ebp, %ebp
        movq    0x10(%rcx), %rdx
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
        mulxq   0x30(%rsi), %rax, %r9
        adcxq   %rax, %r8
        adoxq   %rbp, %r9
        adcq    %rbp, %r9
        xorl    %ebp, %ebp
        movq    0x18(%rcx), %rdx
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
        mulxq   0x30(%rsi), %rax, %r10
        adcxq   %rax, %r9
        adoxq   %rbp, %r10
        adcq    %rbp, %r10
        xorl    %ebp, %ebp
        movq    0x20(%rcx), %rdx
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
        mulxq   0x30(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %rbp, %r11
        adcq    %rbp, %r11
        xorl    %ebp, %ebp
        movq    0x28(%rcx), %rdx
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
        mulxq   0x30(%rsi), %rax, %r12
        adcxq   %rax, %r11
        adoxq   %rbp, %r12
        adcq    %rbp, %r12
        xorl    %ebp, %ebp
        movq    0x30(%rcx), %rdx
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
        mulxq   0x30(%rsi), %rax, %r13
        adcxq   %rax, %r12
        adoxq   %rbp, %r13
        adcq    %rbp, %r13
        movq    %r10, %r14
        shrdq   $32, %r11, %r14
        movq    %r11, %rax
        shrdq   $32, %r12, %rax
        movq    %r12, %rbx
        shrdq   $32, %r13, %rbx
        movq    %r13, %rcx
        shrdq   $32, %r15, %rcx
        movq    %r15, %rdx
        shrdq   $32, %r8, %rdx
        movq    %r8, %rsi
        shrdq   $32, %r9, %rsi
        movq    %r9, %rdi
        shrdq   $32, %r10, %rdi
        movq    $0xffffffff00000000, %rbp
        andq    %r10, %rbp
        addq    %rbp, %r10
        movl    $0, %ebp
        adcq    %r11, %r11
        adcq    %r12, %r12
        adcq    %r13, %r13
        adcq    %rbp, %rbp
        addq    (%rsp), %r15
        adcq    0x8(%rsp), %r8
        adcq    0x10(%rsp), %r9
        adcq    0x18(%rsp), %r10
        adcq    0x20(%rsp), %r11
        adcq    0x28(%rsp), %r12
        adcq    0x30(%rsp), %r13
        adcq    $0, %rbp
        addq    %r14, %r15
        adcq    %rax, %r8
        adcq    %rbx, %r9
        adcq    %rcx, %r10
        adcq    %rdx, %r11
        adcq    %rsi, %r12
        adcq    %rdi, %r13
        adcq    $0, %rbp
        leaq    0x1(%rbp), %r14
        movq    %r14, %rax
        shlq    $32, %rax
        addq    %r14, %r15
        adcq    $0, %r8
        adcq    $0, %r9
        adcq    %rax, %r10
        adcq    $0, %r11
        adcq    $0, %r12
        adcq    $0, %r13
        sbbq    %r14, %r14
        addq    $1, %r14
        movq    %r14, %rax
        shlq    $32, %rax
        subq    %r14, %r15
        sbbq    $0, %r8
        sbbq    $0, %r9
        sbbq    %rax, %r10
        sbbq    $0, %r11
        sbbq    $0, %r12
        sbbq    $0, %r13
        movq    0x38(%rsp), %rdi
        movq    %r15, (%rdi)
        movq    %r8, 0x8(%rdi)
        movq    %r9, 0x10(%rdi)
        movq    %r10, 0x18(%rdi)
        movq    %r11, 0x20(%rdi)
        movq    %r12, 0x28(%rdi)
        movq    %r13, 0x30(%rdi)
        CFI_INC_RSP(64)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_bignum_mul_p448)

        .balign 64
S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_bignum_sqr_p448)

Ledwards448_scalarmulbase_bignum_sqr_p448:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(64)
        movq    %rdi, 0x38(%rsp)
        xorl    %ebp, %ebp
        movq    (%rsi), %rdx
        mulxq   0x8(%rsi), %r9, %rax
        mulxq   0x10(%rsi), %r10, %rbx
        adcxq   %rax, %r10
        mulxq   0x18(%rsi), %r11, %rax
        adcxq   %rbx, %r11
        mulxq   0x20(%rsi), %r12, %rbx
        adcxq   %rax, %r12
        mulxq   0x28(%rsi), %r13, %rax
        adcxq   %rbx, %r13
        mulxq   0x30(%rsi), %r14, %rbx
        adcxq   %rax, %r14
        movq    0x18(%rsi), %rdx
        mulxq   0x20(%rsi), %r15, %r8
        adcxq   %rbx, %r15
        adcxq   %rbp, %r8
        movq    %r9, 0x8(%rsp)
        movq    %r10, 0x10(%rsp)
        xorl    %ebp, %ebp
        movq    0x8(%rsi), %rdx
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    %r11, 0x18(%rsp)
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    %r12, 0x20(%rsp)
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   0x28(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        mulxq   0x30(%rsi), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        movq    0x28(%rsi), %rdx
        mulxq   0x18(%rsi), %rax, %r9
        adcxq   %rax, %r8
        adoxq   %rbp, %r9
        mulxq   0x20(%rsi), %rax, %r10
        adcxq   %rax, %r9
        adoxq   %rbp, %r10
        adcxq   %rbp, %r10
        xorl    %ebp, %ebp
        movq    0x10(%rsi), %rdx
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        movq    %r13, 0x28(%rsp)
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        movq    %r14, 0x30(%rsp)
        mulxq   0x28(%rsi), %rax, %rbx
        adcxq   %rax, %r15
        adoxq   %rbx, %r8
        mulxq   0x30(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        movq    0x30(%rsi), %rdx
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0x20(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %rbp, %r11
        mulxq   0x28(%rsi), %rax, %r12
        adcxq   %rax, %r11
        adoxq   %rbp, %r12
        adcxq   %rbp, %r12
        xorl    %ebp, %ebp
        movq    (%rsi), %rdx
        mulxq   %rdx, %rax, %rcx
        movq    %rax, (%rsp)
        movq    0x8(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rcx, %rax
        movq    %rax, 0x8(%rsp)
        movq    0x8(%rsi), %rdx
        mulxq   %rdx, %rdx, %rcx
        movq    0x10(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rdx, %rax
        movq    %rax, 0x10(%rsp)
        movq    0x18(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rcx, %rax
        movq    %rax, 0x18(%rsp)
        movq    0x10(%rsi), %rdx
        mulxq   %rdx, %rdx, %rcx
        movq    0x20(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rdx, %rax
        movq    %rax, 0x20(%rsp)
        movq    0x28(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rcx, %rax
        movq    %rax, 0x28(%rsp)
        movq    0x18(%rsi), %rdx
        mulxq   %rdx, %rdx, %rcx
        movq    0x30(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rdx, %rax
        movq    %rax, 0x30(%rsp)
        adcxq   %r15, %r15
        adoxq   %rcx, %r15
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
        mulxq   %rdx, %rdx, %r13
        adcxq   %r12, %r12
        adoxq   %rdx, %r12
        adcxq   %rbp, %r13
        adoxq   %rbp, %r13
        movq    %r10, %r14
        shrdq   $32, %r11, %r14
        movq    %r11, %rax
        shrdq   $32, %r12, %rax
        movq    %r12, %rbx
        shrdq   $32, %r13, %rbx
        movq    %r13, %rcx
        shrdq   $32, %r15, %rcx
        movq    %r15, %rdx
        shrdq   $32, %r8, %rdx
        movq    %r8, %rsi
        shrdq   $32, %r9, %rsi
        movq    %r9, %rdi
        shrdq   $32, %r10, %rdi
        movq    $0xffffffff00000000, %rbp
        andq    %r10, %rbp
        addq    %rbp, %r10
        movl    $0, %ebp
        adcq    %r11, %r11
        adcq    %r12, %r12
        adcq    %r13, %r13
        adcq    %rbp, %rbp
        addq    (%rsp), %r15
        adcq    0x8(%rsp), %r8
        adcq    0x10(%rsp), %r9
        adcq    0x18(%rsp), %r10
        adcq    0x20(%rsp), %r11
        adcq    0x28(%rsp), %r12
        adcq    0x30(%rsp), %r13
        adcq    $0, %rbp
        addq    %r14, %r15
        adcq    %rax, %r8
        adcq    %rbx, %r9
        adcq    %rcx, %r10
        adcq    %rdx, %r11
        adcq    %rsi, %r12
        adcq    %rdi, %r13
        adcq    $0, %rbp
        leaq    0x1(%rbp), %r14
        movq    %r14, %rax
        shlq    $32, %rax
        addq    %r14, %r15
        adcq    $0, %r8
        adcq    $0, %r9
        adcq    %rax, %r10
        adcq    $0, %r11
        adcq    $0, %r12
        adcq    $0, %r13
        sbbq    %r14, %r14
        addq    $1, %r14
        movq    %r14, %rax
        shlq    $32, %rax
        subq    %r14, %r15
        sbbq    $0, %r8
        sbbq    $0, %r9
        sbbq    %rax, %r10
        sbbq    $0, %r11
        sbbq    $0, %r12
        sbbq    $0, %r13
        movq    0x38(%rsp), %rdi
        movq    %r15, (%rdi)
        movq    %r8, 0x8(%rdi)
        movq    %r9, 0x10(%rdi)
        movq    %r10, 0x18(%rdi)
        movq    %r11, 0x20(%rdi)
        movq    %r12, 0x28(%rdi)
        movq    %r13, 0x30(%rdi)
        CFI_INC_RSP(64)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_bignum_sqr_p448)

        .balign 64
S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_bignum_inv_p448)

Ledwards448_scalarmulbase_bignum_inv_p448:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(336)
        movq    %rdi,  0x140(%rsp)
        xorl    %ebp, %ebp
        leaq    -1(%rbp), %rax
        movq    %rax, (%rsp)
        movq    %rax, 0x8(%rsp)
        movq    %rax, 0x10(%rsp)
        movq    $0xfffffffeffffffff, %rbx
        movq    %rbx, 0x18(%rsp)
        movq    %rax, 0x20(%rsp)
        movq    %rax, 0x28(%rsp)
        movq    %rax, 0x30(%rsp)
        movq    %rbp, 0x38(%rsp)
        movq    (%rsi), %r8
        subq    %rax, %r8
        movq    0x8(%rsi), %r9
        sbbq    %rax, %r9
        movq    0x10(%rsi), %r10
        sbbq    %rax, %r10
        movq    0x18(%rsi), %r11
        sbbq    %rbx, %r11
        movq    0x20(%rsi), %r12
        sbbq    %rax, %r12
        movq    0x28(%rsi), %r13
        sbbq    %rax, %r13
        movq    0x30(%rsi), %r14
        sbbq    %rax, %r14
        cmovcq  (%rsi), %r8
        cmovcq  0x8(%rsi), %r9
        cmovcq  0x10(%rsi), %r10
        cmovcq  0x18(%rsi), %r11
        cmovcq  0x20(%rsi), %r12
        cmovcq  0x28(%rsi), %r13
        cmovcq  0x30(%rsi), %r14
        movq    %r8, 0x40(%rsp)
        movq    %r9, 0x48(%rsp)
        movq    %r10, 0x50(%rsp)
        movq    %r11, 0x58(%rsp)
        movq    %r12, 0x60(%rsp)
        movq    %r13, 0x68(%rsp)
        movq    %r14, 0x70(%rsp)
        movq    %rbp, 0x78(%rsp)
        xorl    %eax, %eax
        movq    %rax, 0x80(%rsp)
        movq    %rax, 0x88(%rsp)
        movq    %rax, 0x90(%rsp)
        movq    %rax, 0x98(%rsp)
        movq    %rax, 0xa0(%rsp)
        movq    %rax, 0xa8(%rsp)
        movq    %rax, 0xb0(%rsp)
        movl    $0x4000000, %ecx
        movq    %rax, 0xc0(%rsp)
        movq    %rcx, 0xc8(%rsp)
        movq    %rax, 0xd0(%rsp)
        movq    %rax, 0xd8(%rsp)
        movq    %rax, 0xe0(%rsp)
        movq    %rax, 0xe8(%rsp)
        movq    %rax, 0xf0(%rsp)
        movq    $18,  0x110(%rsp)
        movq    $1,  0x118(%rsp)
        jmp     Ledwards448_scalarmulbase_inv_midloop
        Ledwards448_scalarmulbase_inv_loop:
        movq    %r8, %r9
        sarq    $63, %r9
        xorq    %r9, %r8
        subq    %r9, %r8
        movq    %r10, %r11
        sarq    $63, %r11
        xorq    %r11, %r10
        subq    %r11, %r10
        movq    %r12, %r13
        sarq    $63, %r13
        xorq    %r13, %r12
        subq    %r13, %r12
        movq    %r14, %r15
        sarq    $63, %r15
        xorq    %r15, %r14
        subq    %r15, %r14
        movq    %r8, %rax
        andq    %r9, %rax
        movq    %r10, %rdi
        andq    %r11, %rdi
        addq    %rax, %rdi
        movq    %rdi,  0x100(%rsp)
        movq    %r12, %rax
        andq    %r13, %rax
        movq    %r14, %rsi
        andq    %r15, %rsi
        addq    %rax, %rsi
        movq    %rsi,  0x108(%rsp)
        xorl    %ebx, %ebx
        movq    (%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    0x40(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    (%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x40(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        xorl    %ecx, %ecx
        movq    0x8(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x48(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        shrdq   $59, %rbx, %rdi
        movq    %rdi, (%rsp)
        xorl    %edi, %edi
        movq    0x8(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        movq    0x48(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        shrdq   $59, %rbp, %rsi
        movq    %rsi, 0x40(%rsp)
        xorl    %esi, %esi
        movq    0x10(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        movq    0x50(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        shrdq   $59, %rcx, %rbx
        movq    %rbx, 0x8(%rsp)
        xorl    %ebx, %ebx
        movq    0x10(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    0x50(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        shrdq   $59, %rdi, %rbp
        movq    %rbp, 0x48(%rsp)
        xorl    %ebp, %ebp
        movq    0x18(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x58(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        shrdq   $59, %rsi, %rcx
        movq    %rcx, 0x10(%rsp)
        xorl    %ecx, %ecx
        movq    0x18(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x58(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        shrdq   $59, %rbx, %rdi
        movq    %rdi, 0x50(%rsp)
        xorl    %edi, %edi
        movq    0x20(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        movq    0x60(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        shrdq   $59, %rbp, %rsi
        movq    %rsi, 0x18(%rsp)
        xorl    %esi, %esi
        movq    0x20(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        movq    0x60(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        shrdq   $59, %rcx, %rbx
        movq    %rbx, 0x58(%rsp)
        xorl    %ebx, %ebx
        movq    0x28(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    0x68(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        shrdq   $59, %rdi, %rbp
        movq    %rbp, 0x20(%rsp)
        xorl    %ebp, %ebp
        movq    0x28(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x68(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        shrdq   $59, %rsi, %rcx
        movq    %rcx, 0x60(%rsp)
        movq    0x30(%rsp), %rax
        xorq    %r9, %rax
        movq    0x38(%rsp), %rcx
        xorq    %r9, %rcx
        andq    %r8, %rcx
        negq    %rcx
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x70(%rsp), %rax
        xorq    %r11, %rax
        movq    0x78(%rsp), %rdx
        xorq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rcx
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        shrdq   $59, %rbx, %rdi
        movq    %rdi, 0x28(%rsp)
        shrdq   $59, %rcx, %rbx
        sarq    $59, %rcx
        movq    0x30(%rsp), %rax
        movq    %rbx, 0x30(%rsp)
        movq    0x38(%rsp), %rbx
        movq    %rcx, 0x38(%rsp)
        xorq    %r13, %rax
        xorq    %r13, %rbx
        andq    %r12, %rbx
        negq    %rbx
        mulq    %r12
        addq    %rax, %rbp
        adcq    %rdx, %rbx
        movq    0x70(%rsp), %rax
        xorq    %r15, %rax
        movq    0x78(%rsp), %rdx
        xorq    %r15, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rbx
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rbx
        shrdq   $59, %rbp, %rsi
        movq    %rsi, 0x68(%rsp)
        shrdq   $59, %rbx, %rbp
        movq    %rbp, 0x70(%rsp)
        sarq    $59, %rbx
        movq    %rbx, 0x78(%rsp)
        movq     0x100(%rsp), %rbx
        movq     0x108(%rsp), %rbp
        xorl    %ecx, %ecx
        movq    0x80(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xc0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        xorl    %esi, %esi
        movq    0x80(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, 0x80(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    0xc0(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0xc0(%rsp)
        xorl    %ebx, %ebx
        movq    0x88(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0xc8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    0x88(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rcx, 0x88(%rsp)
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0xc8(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, 0xc8(%rsp)
        xorl    %ecx, %ecx
        movq    0x90(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xd0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        xorl    %esi, %esi
        movq    0x90(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, 0x90(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    0xd0(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0xd0(%rsp)
        xorl    %ebx, %ebx
        movq    0x98(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0xd8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    0x98(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rcx, 0x98(%rsp)
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0xd8(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, 0xd8(%rsp)
        xorl    %ecx, %ecx
        movq    0xa0(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xe0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        xorl    %esi, %esi
        movq    0xa0(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, 0xa0(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    0xe0(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0xe0(%rsp)
        xorl    %ebx, %ebx
        movq    0xa8(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0xe8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    0xa8(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rcx, 0xa8(%rsp)
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0xe8(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, 0xe8(%rsp)
        movq    0xb0(%rsp), %rax
        xorq    %r9, %rax
        movq    %r9, %rcx
        andq    %r8, %rcx
        negq    %rcx
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xf0(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rcx
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rcx, %rdx
        movq    0xb0(%rsp), %rax
        movq    %rbx, 0xb0(%rsp)
        movq    %rdx, 0xb8(%rsp)
        xorq    %r13, %rax
        movq    %r13, %rbx
        andq    %r12, %rbx
        negq    %rbx
        mulq    %r12
        addq    %rax, %rbp
        adcq    %rdx, %rbx
        movq    0xf0(%rsp), %rax
        xorq    %r15, %rax
        movq    %r15, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rbx
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rbx, %rdx
        movq    %rbp, 0xf0(%rsp)
        movq    %rdx, 0xf8(%rsp)
        movq    0x88(%rsp), %r8
        movq    0x90(%rsp), %r9
        movq    0x98(%rsp), %r10
        movq    0xa0(%rsp), %r11
        movq    0xa8(%rsp), %r12
        movq    0xb0(%rsp), %r13
        movq    0xb8(%rsp), %r14
        movq    %r14, %rcx
        sarq    $63, %rcx
        movq    0x80(%rsp), %rbx
        movq    %rbx, %rax
        shlq    $32, %rax
        movq    %rbx, %rdx
        shrq    $32, %rdx
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    $0, %r12
        sbbq    $0, %r13
        sbbq    $0, %r14
        sbbq    $0, %rcx
        addq    %rbx, %r14
        adcq    $0, %rcx
        movq    %rcx, %rdx
        sarq    $63, %rdx
        movq    %rcx, %rax
        shlq    $32, %rax
        addq    %rdx, %rax
        addq    %rcx, %r8
        movq    %r8, 0x80(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x88(%rsp)
        adcq    %rdx, %r10
        movq    %r10, 0x90(%rsp)
        adcq    %rax, %r11
        movq    %r11, 0x98(%rsp)
        adcq    %rdx, %r12
        movq    %r12, 0xa0(%rsp)
        adcq    %rdx, %r13
        movq    %r13, 0xa8(%rsp)
        adcq    %rdx, %r14
        movq    %r14, 0xb0(%rsp)
        movq    0xc8(%rsp), %r8
        movq    0xd0(%rsp), %r9
        movq    0xd8(%rsp), %r10
        movq    0xe0(%rsp), %r11
        movq    0xe8(%rsp), %r12
        movq    0xf0(%rsp), %r13
        movq    0xf8(%rsp), %r14
        movq    %r14, %rcx
        sarq    $63, %rcx
        movq    0xc0(%rsp), %rbx
        movq    %rbx, %rax
        shlq    $32, %rax
        movq    %rbx, %rdx
        shrq    $32, %rdx
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    $0, %r12
        sbbq    $0, %r13
        sbbq    $0, %r14
        sbbq    $0, %rcx
        addq    %rbx, %r14
        adcq    $0, %rcx
        movq    %rcx, %rdx
        sarq    $63, %rdx
        movq    %rcx, %rax
        shlq    $32, %rax
        addq    %rdx, %rax
        addq    %rcx, %r8
        movq    %r8, 0xc0(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0xc8(%rsp)
        adcq    %rdx, %r10
        movq    %r10, 0xd0(%rsp)
        adcq    %rax, %r11
        movq    %r11, 0xd8(%rsp)
        adcq    %rdx, %r12
        movq    %r12, 0xe0(%rsp)
        adcq    %rdx, %r13
        movq    %r13, 0xe8(%rsp)
        adcq    %rdx, %r14
        movq    %r14, 0xf0(%rsp)
        Ledwards448_scalarmulbase_inv_midloop:
        movq     0x118(%rsp), %rsi
        movq     (%rsp), %r12
        movq     0x40(%rsp), %r13
        sarq    $1, %rsi
        movq    %r12, %r8
        andq    $0x1ffff, %r8
        shlq    $6, %r8
        movabsq $0x40000000000, %rax
        addq    %rax, %r8
        movq    %r13, %r9
        andq    $0x1ffff, %r9
        shlq    $7, %r9
        movabsq $0x4000000000000000, %rax
        addq    %rax, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movabsq $0x80000000000, %rbx
        addq    %r8, %rbx
        sarq    $44, %rbx
        movabsq $0x100000000000, %r9
        addq    %r10, %r9
        sarq    $45, %r9
        movl    $0x1000000, %eax
        addq    %r8, %rax
        shlq    $20, %rax
        sarq    $45, %rax
        movl    $0x2000000, %ebp
        addq    %r10, %rbp
        shlq    $19, %rbp
        sarq    $45, %rbp
        movq    %r12, %rcx
        imulq   %rax, %rcx
        movq    %r13, %rdx
        imulq   %rbx, %rdx
        addq    %rdx, %rcx
        imulq   %rbp, %r12
        imulq   %r9, %r13
        addq    %r12, %r13
        sarq    $17, %r13
        movq    %rcx, %r12
        sarq    $17, %r12
        negq    %rax
        negq    %rbx
        negq    %rbp
        negq    %r9
        movq    %rax,  0x120(%rsp)
        movq    %rbx,  0x128(%rsp)
        movq    %rbp,  0x130(%rsp)
        movq    %r9,  0x138(%rsp)
        movq    %r12, %r8
        andq    $0x1ffff, %r8
        shlq    $6, %r8
        movabsq $0x40000000000, %rax
        addq    %rax, %r8
        movq    %r13, %r10
        andq    $0x1ffff, %r10
        shlq    $7, %r10
        movabsq $0x4000000000000000, %rax
        addq    %rax, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movabsq $0x80000000000, %rbx
        addq    %r8, %rbx
        sarq    $44, %rbx
        movabsq $0x100000000000, %r10
        addq    %r9, %r10
        sarq    $45, %r10
        movl    $0x1000000, %eax
        addq    %r8, %rax
        shlq    $20, %rax
        sarq    $45, %rax
        movl    $0x2000000, %ebp
        addq    %r9, %rbp
        shlq    $19, %rbp
        sarq    $45, %rbp
        movq    %r12, %rcx
        imulq   %rax, %rcx
        movq    %r13, %rdx
        imulq   %rbx, %rdx
        addq    %rdx, %rcx
        imulq   %rbp, %r12
        imulq   %r10, %r13
        addq    %r12, %r13
        sarq    $17, %r13
        movq    %rcx, %r12
        sarq    $17, %r12
        movq     0x120(%rsp), %rcx
        imulq   %rax, %rcx
        movq     0x130(%rsp), %rdx
        imulq   %rbx, %rdx
        addq    %rdx, %rcx
        imulq    0x128(%rsp), %rax
        imulq    0x138(%rsp), %rbx
        addq    %rbx, %rax
        movq     0x120(%rsp), %rbx
        imulq   %rbp, %rbx
        movq     0x130(%rsp), %rdx
        imulq   %r10, %rdx
        addq    %rdx, %rbx
        imulq    0x128(%rsp), %rbp
        imulq    0x138(%rsp), %r10
        addq    %r10, %rbp
        movq    %rcx,  0x120(%rsp)
        movq    %rax,  0x128(%rsp)
        movq    %rbx,  0x130(%rsp)
        movq    %rbp,  0x138(%rsp)
        movq    %r12, %r8
        andq    $0x1ffff, %r8
        shlq    $6, %r8
        movabsq $0x40000000000, %rax
        addq    %rax, %r8
        movq    %r13, %r9
        andq    $0x1ffff, %r9
        shlq    $7, %r9
        movabsq $0x4000000000000000, %rax
        addq    %rax, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movabsq $0x80000000000, %rbx
        addq    %r8, %rbx
        sarq    $44, %rbx
        movabsq $0x100000000000, %r9
        addq    %r10, %r9
        sarq    $45, %r9
        movl    $0x1000000, %eax
        addq    %r8, %rax
        shlq    $20, %rax
        sarq    $45, %rax
        movl    $0x2000000, %ebp
        addq    %r10, %rbp
        shlq    $19, %rbp
        sarq    $45, %rbp
        movq    %r12, %rcx
        imulq   %rax, %rcx
        movq    %r13, %rdx
        imulq   %rbx, %rdx
        addq    %rdx, %rcx
        imulq   %rbp, %r12
        imulq   %r9, %r13
        addq    %r12, %r13
        sarq    $17, %r13
        movq    %rcx, %r12
        sarq    $17, %r12
        movq     0x120(%rsp), %rcx
        imulq   %rax, %rcx
        movq     0x130(%rsp), %rdx
        imulq   %rbx, %rdx
        addq    %rdx, %rcx
        imulq    0x128(%rsp), %rax
        imulq    0x138(%rsp), %rbx
        addq    %rbx, %rax
        movq     0x120(%rsp), %rbx
        imulq   %rbp, %rbx
        movq     0x130(%rsp), %rdx
        imulq   %r9, %rdx
        addq    %rdx, %rbx
        imulq    0x128(%rsp), %rbp
        imulq    0x138(%rsp), %r9
        addq    %r9, %rbp
        movq    %rcx,  0x120(%rsp)
        movq    %rax,  0x128(%rsp)
        movq    %rbx,  0x130(%rsp)
        movq    %rbp,  0x138(%rsp)
        movq    %r12, %r8
        andq    $0xff, %r8
        shlq    $6, %r8
        movl    $0x1000000, %eax
        addq    %rax, %r8
        movq    %r13, %r10
        andq    $0xff, %r10
        shlq    $7, %r10
        movabsq $0x800000000, %rax
        addq    %rax, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    0x1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    0x1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movl    $0x2000000, %ebx
        addq    %r8, %rbx
        sarq    $26, %rbx
        movl    $0x4000000, %r9d
        addq    %r10, %r9
        sarq    $27, %r9
        movl    $0x8000, %eax
        addq    %r8, %rax
        shlq    $38, %rax
        sarq    $54, %rax
        movl    $0x10000, %ebp
        addq    %r10, %rbp
        shlq    $37, %rbp
        sarq    $54, %rbp
        movq     0x120(%rsp), %rcx
        imulq   %rax, %rcx
        movq     0x130(%rsp), %rdx
        imulq   %rbx, %rdx
        addq    %rdx, %rcx
        imulq    0x128(%rsp), %rax
        imulq    0x138(%rsp), %rbx
        addq    %rbx, %rax
        movq     0x120(%rsp), %rbx
        imulq   %rbp, %rbx
        movq     0x130(%rsp), %rdx
        imulq   %r9, %rdx
        addq    %rdx, %rbx
        imulq    0x128(%rsp), %rbp
        imulq    0x138(%rsp), %r9
        addq    %r9, %rbp
        leaq    1(%r11,%r11,1), %rsi
        movq    %rcx, %r8
        movq    %rax, %r10
        movq    %rbx, %r12
        movq    %rbp, %r14
        movq    %rsi,  0x118(%rsp)
        decq     0x110(%rsp)
        jnz     Ledwards448_scalarmulbase_inv_loop
        movq    (%rsp), %rax
        movq    0x40(%rsp), %rcx
        imulq   %r8, %rax
        imulq   %r10, %rcx
        addq    %rcx, %rax
        sarq    $63, %rax
        movq    %r8, %r9
        sarq    $63, %r9
        xorq    %r9, %r8
        subq    %r9, %r8
        xorq    %rax, %r9
        movq    %r10, %r11
        sarq    $63, %r11
        xorq    %r11, %r10
        subq    %r11, %r10
        xorq    %rax, %r11
        movq    %r12, %r13
        sarq    $63, %r13
        xorq    %r13, %r12
        subq    %r13, %r12
        xorq    %rax, %r13
        movq    %r14, %r15
        sarq    $63, %r15
        xorq    %r15, %r14
        subq    %r15, %r14
        xorq    %rax, %r15
        movq    %r8, %rax
        andq    %r9, %rax
        movq    %r10, %r12
        andq    %r11, %r12
        addq    %rax, %r12
        xorl    %r13d, %r13d
        movq    0x80(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0xc0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r12
        movq    %r12, 0x80(%rsp)
        adcq    %rdx, %r13
        xorl    %r14d, %r14d
        movq    0x88(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r13
        adcq    %rdx, %r14
        movq    0xc8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r13
        movq    %r13, 0x88(%rsp)
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    0x90(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r14
        adcq    %rdx, %r15
        movq    0xd0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r14
        movq    %r14, 0x90(%rsp)
        adcq    %rdx, %r15
        xorl    %r14d, %r14d
        movq    0x98(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r15
        adcq    %rdx, %r14
        movq    0xd8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r15
        movq    %r15, 0x98(%rsp)
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    0xa0(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r14
        adcq    %rdx, %r15
        movq    0xe0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r14
        movq    %r14, 0xa0(%rsp)
        adcq    %rdx, %r15
        xorl    %r14d, %r14d
        movq    0xa8(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r15
        adcq    %rdx, %r14
        movq    0xe8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r15
        movq    %r15, 0xa8(%rsp)
        adcq    %rdx, %r14
        movq    0xb0(%rsp), %rax
        xorq    %r9, %rax
        andq    %r8, %r9
        negq    %r9
        mulq    %r8
        addq    %rax, %r14
        adcq    %rdx, %r9
        movq    0xf0(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %r9
        mulq    %r10
        addq    %rax, %r14
        movq    %r14, 0xb0(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0xb8(%rsp)
        movq    0x88(%rsp), %r8
        movq    0x90(%rsp), %r9
        movq    0x98(%rsp), %r10
        movq    0xa0(%rsp), %r11
        movq    0xa8(%rsp), %r12
        movq    0xb0(%rsp), %r13
        movq    0xb8(%rsp), %r14
        movq    %r14, %rcx
        sarq    $63, %rcx
        movq    0x80(%rsp), %rbx
        movq    %rbx, %rax
        shlq    $32, %rax
        movq    %rbx, %rdx
        shrq    $32, %rdx
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    $0, %r12
        sbbq    $0, %r13
        sbbq    $0, %r14
        sbbq    $0, %rcx
        addq    %rbx, %r14
        adcq    $0, %rcx
        movq    %rcx, %rdx
        sarq    $63, %rdx
        movq    %rcx, %rax
        shlq    $32, %rax
        addq    %rdx, %rax
        addq    %rcx, %r8
        movq    %r8, 0x80(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x88(%rsp)
        adcq    %rdx, %r10
        movq    %r10, 0x90(%rsp)
        adcq    %rax, %r11
        movq    %r11, 0x98(%rsp)
        adcq    %rdx, %r12
        movq    %r12, 0xa0(%rsp)
        adcq    %rdx, %r13
        movq    %r13, 0xa8(%rsp)
        adcq    %rdx, %r14
        movq    %r14, 0xb0(%rsp)
        xorl    %ebp, %ebp
        leaq    -1(%rbp), %rax
        movq    $0xfffffffeffffffff, %rbx
        movq    0x80(%rsp), %r8
        subq    %rax, %r8
        movq    0x88(%rsp), %r9
        sbbq    %rax, %r9
        movq    0x90(%rsp), %r10
        sbbq    %rax, %r10
        movq    0x98(%rsp), %r11
        sbbq    %rbx, %r11
        movq    0xa0(%rsp), %r12
        sbbq    %rax, %r12
        movq    0xa8(%rsp), %r13
        sbbq    %rax, %r13
        movq    0xb0(%rsp), %r14
        sbbq    %rax, %r14
        cmovcq  0x80(%rsp), %r8
        cmovcq  0x88(%rsp), %r9
        cmovcq  0x90(%rsp), %r10
        cmovcq  0x98(%rsp), %r11
        cmovcq  0xa0(%rsp), %r12
        cmovcq  0xa8(%rsp), %r13
        cmovcq  0xb0(%rsp), %r14
        movq     0x140(%rsp), %rdi
        movq    %r8, (%rdi)
        movq    %r9, 0x8(%rdi)
        movq    %r10, 0x10(%rdi)
        movq    %r11, 0x18(%rdi)
        movq    %r12, 0x20(%rdi)
        movq    %r13, 0x28(%rdi)
        movq    %r14, 0x30(%rdi)
        CFI_INC_RSP(336)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_bignum_inv_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The precomputed table (read-only), 86336 bytes. For each block m = 0, 1, 2, 3
// the 128 entries 2^(120 * m) * c * B, entry j having c = 2^105 +
// sum_{t < 7} (2 * bit t of j - 1) * 2^(15 * t), as 168 bytes (x,y,k) with
// k = d_448 * x * y mod p_448 (7 little-endian words each), are stored as
// byte planes in 21504 bytes at 21504 * m: first, for bytes b = 160..167
// and groups g = 0..7, the 16 bytes b of entries 16 * g .. 16 * g + 15 at
// 128 * (b - 160) + 16 * g; then, for b = 0..79 and g = 0..7, the 32 bytes
// [bytes b | bytes 80 + b] of those entries at 1024 + 256 * b + 32 * g.
// Then the constants of the lookup passes at 86016: 16 * g in every byte for
// g = 0..7 (32 bytes each), 0x70 in every byte (32 bytes) and the byte
// shuffle of the transposition (twice, 32 bytes).
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(edwards448_scalarmulbase_table), %object
.size S2N_BN_SYMBOL(edwards448_scalarmulbase_table), 86336
#elif defined(__APPLE__)
.const_data
#endif

        .balign 64
S2N_BN_SYMBOL(edwards448_scalarmulbase_table):

// Block 0
        .quad   0x6fcb309efaa190cd, 0x7a954ad112f89794, 0x3ea6bb69ca3a1762, 0x119980c5e4ed7ee4
        .quad   0xc1d6312115104552, 0x041f6d297d7740b6, 0x44dd2b54e943b82c, 0x75a1492da096a939
        .quad   0xabaff3d11ad991ac, 0xc367d258b9333b11, 0xd827f4ce381e76ae, 0xe5167ec33dc11893
        .quad   0xae5e06bae8d178e7, 0x519e5c4c1d50e646, 0xe55d2f175a3c872f, 0xd881f74d6ee0a4b9
        .quad   0xff2430e1f9e7162b, 0x3b233756135c1746, 0x3bd83d480635e6e7, 0x17e2f47d0d68f38a
        .quad   0xe59b65de3790c8e5, 0x4b75f481e01958ce, 0x5045368d50566fdb, 0x688484ac8a241d93
        .quad   0xd0317357c755978e, 0x5901eb1d7ab21eda, 0x1d9f68072408f318, 0x4c29a3964f22ae68
        .quad   0xc3e13a8ea8ef4613, 0x70726b8f718692fe, 0xe87210b7821b28be, 0x21d482d9f558b8e0
        .quad   0x785d0dedd4eaa3d0, 0x2ab764301702c7f5, 0xfcf02ce50f837838, 0x005065dc3d27e2ec
        .quad   0xc4766c1122709eb8, 0xe24852ff90c7215a, 0x6b5e6d64bbe46e0d, 0xcbb55637dd977cfa
        .quad   0x1d4884471ed1a399, 0xd91c6c48ed2ec918, 0xcda932753e233721, 0x0faa15e6dd696b6f
        .quad   0x65819060c1b744cf, 0x925de2d83356c031, 0xa7fc37c14715528d, 0xf204d5c4a4796a9a
        .quad   0x8f773eadc2a093ce, 0xc3e54523a1084896, 0xa184b796f87a1c0d, 0x6f61e810fb278c92
        .quad   0x78a741355ec65bfc, 0x79bdedbeba816373, 0x254693860b577dc0, 0x1716a9069bfc506a
        .quad   0x6dc761d11c196c89, 0x5d446f7d966dccbb, 0x08f80a251105a8d0, 0x87b28e0819418310
        .quad   0x5efd6ba718816917, 0xc9f9c39fd3a032bf, 0x53f94dde863d3770, 0x116b22a02e6ef0d8
        .quad   0x0b7a4ea37dcdf081, 0x3498820ae46e0a52, 0x2448d425bb137f72, 0x52713fdb5f33b1b4
        .quad   0xe530737eac8b99fa, 0x47b1a9deef3de2f7, 0xbec905545762588e, 0x8d9670d725a515b3
        .quad   0x6f7ba354918aee73, 0xb003ff58be12da25, 0x2388d4b28d259de3, 0x092b12c123ed9edb
        .quad   0x5226f3730adbf633, 0xd056e69eb48d1aa7, 0xd058361625dc3bac, 0xc0583c907535da19
        .quad   0xb8f8fc2d7f7aa0ce, 0x5d02cd2eef1a38a3, 0xb11bee44fc855676, 0x1712a6e67071873e
        .quad   0xef2f5a6b1705d958, 0xc4a6d030f34b94c6, 0xb59c46a156dcb4d3, 0x373aab789fcb256d
        .quad   0xc4be49f3b08d6abb, 0xfa99d309cd542df5, 0xfdad100c44638a68, 0xf9704de623ef088c
        .quad   0xf667acfde513f6c1, 0xb883546fc76aac3a, 0xbc37ef03949d49c8, 0xb054d4a1629313a5
        .quad   0xba7a7b5810685a1b, 0x0e650107ed451725, 0x4fb35ea0cf19523c, 0x77ae2f39bf1c6cf1
        .quad   0xbc8368d80c2431ed, 0xc84e8177f91ae3fb, 0xe2a8bea3947dc405, 0x6019a8658087358c
        .quad   0xe3940921526ff710, 0xe7f75e01fe7605ce, 0x604f066e4855da32, 0x370f5723659bc6d2
        .quad   0xbe479b9cfbdd4bd5, 0xe5076ff3715ce833, 0xa9413cd2173c5fd2, 0x1af334846e661996
        .quad   0xa8408abb69d8182b, 0x9dc2dd955e85ae14, 0x0b909990c208563b, 0x142f5bba0300703d
        .quad   0x8957cf2680c75876, 0xbbe55b493877e097, 0xe7d8adae58557756, 0x6433e4efb3826471
        .quad   0xca3fc71f894637c1, 0xa87a50b7cc248190, 0x16ac933020022dfd, 0x9d944c31ccaaeab7
        .quad   0x00b2e14d91e39d6e, 0xd726185123bdf216, 0x974313e527e6c422, 0x8b08f22520e815ba
        .quad   0x319d359fbed0a4f5, 0x97e5a4bce7ae89f5, 0x97cf869b90697cc4, 0x802455d450ab5579
        .quad   0x854874647a8da3fd, 0x4001d4caf3c1a504, 0x9c236c4beff3c9e8, 0x426e8eaeaad04cbf
        .quad   0x3c4c5ec6c8a063af, 0x1a8941c413186b85, 0x3a27266416c4ea25, 0xc569bd1cd8de5c4d
        .quad   0xbe5ac9e53ae8a530, 0x019a1e6faa368d45, 0x1b4440ca231ba72a, 0x0819979185d87d94
        .quad   0x805d21e409b49c8b, 0xf601267758a3f276, 0x886de91316bad60b, 0x0634bdfaa7674bf2
        .quad   0xb8bb6851c3a540fe, 0x40a9485a11d1559e, 0xd7650488689e394e, 0x044dc4f92472ed85
        .quad   0xf7cb1a5b80ec2093, 0xb02da349e928aede, 0xd63eeab560bbb861, 0xee3e2f88bcd94b00
        .quad   0xf9167352eb8f2bd3, 0xca52eeb8faeae468, 0x56a1d4f678add7b9, 0xe393b3a2508308d8
        .quad   0x12db927c9f6eea14, 0xace383672a16a4fd, 0x0f293129d4feeb35, 0xca0bdf4a2db1074c
        .quad   0x59225b5e8c20e3ff, 0xe234ef14b21adc33, 0x77d801fb0c3864ad, 0x085087a02894eb26
        .quad   0x96ef1faea81b7b1f, 0xa3b47e85002664bb, 0x5188c6ed1e1e0f68, 0xb2b2a896e431fa09
        .quad   0x3d0a8506153c7aed, 0x7bfa19f6f01f8a5b, 0x1da959b0daeeee0e, 0x3be77563a700a574
        .quad   0xe4bbae266b9c5afe, 0x0bb92d2f09dd0334, 0x9a11a330b68ef44f, 0x468f66b62417108e
        .quad   0xd3eea3c44be60e54, 0xec13cf01ead8ffb8, 0xb8ac4de1c0ee9435, 0x98ad1088a30c5799
        .quad   0xe075be02b1e914ba, 0x79e5945194a9f1af, 0x6e70eb7b2aef29c8, 0x67f50deebb15c1b3
        .quad   0x3070f1dbdadcb706, 0x980b44523e6a7ab1, 0x538fed037bfc4d29, 0x7aa7dfe840b45aa8
        .quad   0xa39f74659381ba0a, 0x03df917f17f199b4, 0x32d96c6ff86dbcd3, 0x061f743757d757e1
        .quad   0xb1c1e410a730b2f8, 0x953f1b2ad0f78f45, 0x89e34f3c3dab0795, 0xd31b03c3a0cf4e4e
        .quad   0xb051be5e6964aa57, 0x91f2de291a708f25, 0x3ec4e2a00a9353fe, 0xea29de0b1c4cae21
        .quad   0x94ee99f13f7fd61d, 0xf68a31c63fb687c3, 0x3c9dd0c6b12c7ce3, 0x756a87bc20df8788
        .quad   0x8c69ca63a003fa4c, 0xd8e5699658f2f00e, 0x60a5941b98326b10, 0x74ed68e3498191a3
        .quad   0xf06fd49f3d91e25c, 0x61ffc5a19a98090b, 0xde97854cfcf018fa, 0xb2012503b06a4220
        .quad   0x6b406e85fb5cc245, 0xfbaaa859457ce935, 0x51cb36e45682f197, 0x3430a50fa5bbc690
        .quad   0x40796152eb118f34, 0x7d3e4a87f2d76d72, 0x47fb5e08359c6158, 0x2921bcaf74217564
        .quad   0x4578994b285750c9, 0x5aff7aa36feed4ca, 0x7e0d5e14a196139d, 0x0f86105b9bddb719
        .quad   0xfe73d4783c16e332, 0x676c0c195acd33dc, 0xb29eba6c27c49eca, 0x40389f4149c0cb7e
        .quad   0xcadecf3887996603, 0x794cedec984a15e0, 0x5d1f107f3786bed9, 0x03f991433de51475
        .quad   0x0786950673309afc, 0xb731dd49a699744f, 0x11c580edc7af4390, 0x8c5f0c8e75a4d7ef
        .quad   0xc1a82b7b3baf4a8f, 0xe3107b3d8420d0b7, 0x2aabddac95df7014, 0xbf7fc317747a0156
        .quad   0x1afecd2276064b44, 0x4f59ab0f41e0aec1, 0xe34da20ae8b1af3d, 0xe8146040af690457
        .quad   0x505d5efb4e5692a2, 0x5740482f8e290388, 0x6cae6d1e4c5092ad, 0xf4ab395685137aa2
        .quad   0xb6b81de7f3b9e2cd, 0xf7910a7f57d68695, 0xeab62812d20de22f, 0xde3319cfe2e91be2
        .quad   0x1c6ac2eb40ec5980, 0xf5dbb3e7a2e04bfd, 0x01c1f6fc06c6577a, 0x8e14d799fc2b430b
        .quad   0xc360b5564a436d27, 0xd0eeb09c034c7f7a, 0x8e4349fb92441324, 0x48c25f89cd3d26c4
        .quad   0x96fbc9c68c64077e, 0x2eec50c41ece962c, 0x0a4495b3e05feaba, 0x27cec9210637ce9c
        .quad   0x4a90af90b567e937, 0x106e760a0262ee48, 0xf78032d4b8b8d8c3, 0x4e4bc17183a3756a
        .quad   0x148d928f406380a7, 0x731fef8714e3a74b, 0x10270214110fac73, 0xf4abbd708fb949a2
        .quad   0x2921198255a5c627, 0x1141e5b86896e7ac, 0xc2f340ed5b5b8d71, 0x17b99b94ac692441
        .quad   0x0141543ff32cf38b, 0x33770e8038b8ee47, 0x7fedfe8472c37d08, 0x64698eac1d0e1eba
        .quad   0xc8f68cab8f2ae59e, 0xcab2fb825d60abc1, 0x8e80a807ff445698, 0xd16b0e4c2b2b3137
        .quad   0x491b498852ea11f5, 0xb8035a286c482f23, 0xfd5d45aaa5094eed, 0xa9ae28ab883a4217
        .quad   0x24b4315e62657e0b, 0xfaadbb28fdeaa70c, 0x9e4da1ae261fb851, 0x61fa64699d6f065d
        .quad   0x1f9dd3f37b78cbb0, 0xf5e55047ff8f4d0a, 0xffc8c2edd6ccfaeb, 0x406bcbfe759e9ed9
        .quad   0x5ba782ecdb537091, 0x2113eee067c5c367, 0x75dad6321d69625a, 0x3982d43a8d56fe9b
        .quad   0xca4995612dfaf710, 0xc3372a5a97705737, 0x8832691456da7faa, 0x00e759ac6fb995f2
        .quad   0x4b31d66b5049e48c, 0x7f10e814966b32f1, 0xac01b9429680c403, 0x98fda5d0c28d4825
        .quad   0x13d0c3251bcf8390, 0x948775b8e47bbf6a, 0x8493827b91e8e84b, 0x7ffa6a59e230a9f4
        .quad   0xb3fef92b6dde09a9, 0x01c55e5762d4c1cb, 0x1d74abc7da55098e, 0x043f269b1f55cef7
        .quad   0xe2e5b7c986d70626, 0xec2cabef4f629f2d, 0x6d2724646a4cdf06, 0xb14d249c7fd19ddc
        .quad   0xfc766d71fd96933b, 0x6a1142af10ea1305, 0x36e9235e28ae5fdd, 0x50eeae1b8c668764
        .quad   0xc519b12f14c85b55, 0xb0d0d8021b9c762b, 0x54c058749b1da7ad, 0x7d379ef170816ab4
        .quad   0x0c0c4de638217d86, 0x2dcc9047d6b18986, 0xf96e17b5036731f5, 0xe51e8b72a02625f2
        .quad   0xb0af63511ae97a06, 0x3502f09f81dc4f29, 0xd808590b2c4f9edf, 0x0e1d99114b72bae8
        .quad   0x1e30283297d332e1, 0x2b804875af1945d7, 0x79c38ec227ce7780, 0x24b15429540780c9
        .quad   0xf62030e50f3b1ce7, 0x78692b17771208dc, 0xaf83bbb98be2d8d4, 0xa4fab88828ec4fff
        .quad   0x243b5c7328a7cf4e, 0x76b1f4566d8c9d5a, 0x5062a1b74677d381, 0x06affae41f705ed9
        .quad   0x5868a5c478327807, 0xca2ba66b2c322416, 0xc604b1abf5eb368c, 0xa4504c092cabef46
        .quad   0x6ee44c3eeb7cf5af, 0x8fff8239cb37dcb4, 0xc6dab9f47fe45d06, 0x5cd81a2761fd177c
        .quad   0x7f2205afd27bbb26, 0xb20d59497d3dfe93, 0x8fdd6a55d349930d, 0x89a7743ab5f2a979
        .quad   0xbad40b3bc769c4d7, 0x23328cef6b27f212, 0x28e7d28258c1b5d4, 0x051debab008f9e53
        .quad   0x5b5749e01ba90163, 0x162a0c5b450b820d, 0x9fa50d00a3f3f48b, 0x31ad461a7ed60fd4
        .quad   0x615b097ce570b349, 0x89bd5b5e12b250fc, 0x6002ad5881516ae5, 0xbc180b4f4f2b50d1
        .quad   0x1ac19d93b4bcdf4a, 0xebb0f9c1676627c9, 0xc67b3bf52f55d613, 0xd2517840ee9e36ba
        .quad   0x7f88f18334ec8b3b, 0x58e4e1eabcbd934a, 0x04481946f831f026, 0x3c87752c8fae1971
        .quad   0xd0d415bc1cc1ca93, 0xac8eb39fedfdb479, 0x0ca225430d5159e6, 0x180c165434bcebb0
        .quad   0x95e312f72bd59790, 0x3afc4cc241b61969, 0x7c7e496fff9b0bd6, 0xc360aba43597249a
        .quad   0x1ad79a760d8ec274, 0xc3351b7009495a0e, 0xe3e547fb64ac6ed8, 0x30c6b4a71fa07500
        .quad   0x484971de5aabcc7b, 0xfa49c4c0d49882ce, 0x43b73b9bb5f01e99, 0x727f107f24ceca34
        .quad   0x3acc1c892aa29420, 0xbf13638be4a59de6, 0xc9ddc73d669a767f, 0xf9ef378c5c0feba0
        .quad   0x3b0d0200cd2f1b0f, 0xa5edecc0f4e82a02, 0x154ba70920a7bd82, 0x635d727acf7aa92c
        .quad   0x8245864f112f0be5, 0xf69943b477e64ed4, 0x1309f4867d5f6869, 0x53035aa781cc080c
        .quad   0x950e12118a553388, 0xd0f395859a52e27b, 0x1ff7c76da2e020ed, 0x9ab1be9923d9c4e5
        .quad   0xb8eba208e02574e6, 0x49557293efb7f079, 0x90c180438fb7aa02, 0x10c5839aceb64b35
        .quad   0x763ec15482a1312f, 0x3a995345f3df740b, 0xf9354c13146ce838, 0x511b4206102d42c3
        .quad   0x396db93a3743a998, 0x71ef07e51f812430, 0xd665fae664f9ad88, 0x784ebac4ba654637
        .quad   0xdb8cf3f70ee18977, 0xabd2e0c66992d875, 0x45d321f4d4a2c69b, 0xeeb9ff094d564b90
        .quad   0xeede1e9c34e7498f, 0x60f27b6195427913, 0x0f4afad6b9d913af, 0xefe78b045b9445ef
        .quad   0xd004d83ca208f740, 0x26c99f1c053f6d35, 0x93489d9092e2a9ee, 0xe58039a90b3b6cd8
        .quad   0x50a8d1e04e97030f, 0x8270d9f518ece775, 0x5abf26d1ad8e9834, 0x076504d1447f1613
        .quad   0xed6d8db9bca639a2, 0xd4ab985f5ec02686, 0x2cec602c9c5e5987, 0x18e04bd2c02af2c1
        .quad   0xe8ddc2d82dbf27c1, 0xe847edef30fcf9a3, 0x668778ed5dbce7bf, 0x96f370fcd699c6ce
        .quad   0xdda5cd549a611c73, 0x48a4a50af4835603, 0x9770878008c95905, 0xff78b21ae14a6a55
        .quad   0x1f2232ee9d89d02c, 0xb81bbd2c5d0072e1, 0x24761341a07f6405, 0xb0f60eeb9b93f4c2
        .quad   0x5b5fab7581734fe2, 0x232791c86ce9d813, 0xa5cc14ed5736292e, 0x313f5064b46cf1a8
        .quad   0x983380b854249a74, 0xa46fc39478daf4d1, 0x11a7cdaf0bf4b2ee, 0x39f9e20c687c70aa
        .quad   0xa27b67c69c380bc5, 0x92da36bcd6193d85, 0xd127b0e638a49987, 0x17abf53af405e6de
        .quad   0xb8908fc36d069ef3, 0x137e3d667494c0ca, 0xb01636c8357a5093, 0x9f9543ff5cc5c3a0
        .quad   0x18aa584868c70e39, 0x5af2099b51256c7b, 0xd54cf7f4041ed8f6, 0xf0e0dcc5446dc1bb
        .quad   0xcea00742e613d0a5, 0x96b355f5e2b95302, 0x9223d8169fa85d06, 0x64c30cbe83724b35
        .quad   0x64e91a7adba862a0, 0x9cb6d0fde1cb92ae, 0x327dc573a790e8be, 0x063003ac17d6204f
        .quad   0xdd54253de51f55fb, 0xefd5d3979c1235a2, 0xeecafaadb339cfa8, 0x01aee587f55a4cda
        .quad   0x79f40689c477404b, 0xf2edb5667239695b, 0xa06814cc0627b3d3, 0x329003306bef24d5
        .quad   0x469e8ae436ac8f7c, 0x8d9f3860606c9f02, 0xaa3f52342ba68c9c, 0xca90ad70889d2508
        .quad   0x858eb8fe43f67930, 0x99d469a04cef159e, 0x079f6ae48b81c06e, 0x1a1b0c63d3b15bff
        .quad   0xad380d1ac6d1cb59, 0xf811d5df8b9fbfc8, 0xac9b52883a637593, 0xda0b43107ba0ef45
        .quad   0x8f42197a347685ab, 0xa53afd6684fc9feb, 0xc9e31994296bffa0, 0x0dd8173eab84abab
        .quad   0x900a9626373ee7e2, 0x369e1c348a96aa23, 0x4f373d459207193b, 0x0f1843464087eb81
        .quad   0x52268c99e8b1440f, 0xf13ebf191cc89139, 0xb87a94538c0df1de, 0x38bfaed29eee75fc
        .quad   0xe3e366f515f2734e, 0x82b8188dc73a252d, 0xa6821405c513e4a9, 0x5ddbbb30552282e2
        .quad   0x272e9c1fa0b03191, 0xe99f76ff927fc917, 0xac2de20f9bdc9fee, 0xd39f29e9e576fd9a
        .quad   0xae86165d04328d3b, 0xeee2d001fe499437, 0x82341c47004550ca, 0x6a39c245d7f72f01
        .quad   0x8c74f848f5821433, 0x851626cf5e77c208, 0xb5352a6e4b0fe7f8, 0x9ef5f8a53f14ce4a
        .quad   0x4cc899d420bfcd37, 0x0bb5818d594adcf9, 0xe8fed7b5ddc39df0, 0x57a64704453b1546
        .quad   0xe29936c6908ad86b, 0xbd002ff21535301b, 0x0e719b6e51526b84, 0xd52e57f1a791cb45
        .quad   0xf1d3a5dab37e8f68, 0x623e1eb0957bc64a, 0xfd303a8c43900e32, 0xe7689f243ddaee22
        .quad   0x49a36d3134360fed, 0xe4c725a13f3ff142, 0x80ecf59fe5448493, 0x93fb4d6ff6367c7a
        .quad   0xfd8e9888ba9ac52d, 0x63f2f925bb85b2f2, 0x7a6e226afbe61376, 0xc653e5557c8a7905
        .quad   0x0b9b6093817da873, 0x5b496eaef832946a, 0x1c46cc1de4f7fab8, 0xf80072d27d742386
        .quad   0x99a497a144f8fd50, 0x4fdcc710c5e4fca5, 0xc7c1242d620cc7e8, 0xe9778a3d9539df68
        .quad   0xb93217b784566534, 0x39e5708f952bb199, 0x1dced309fbcf2aa6, 0xfae074f6735aab68
        .quad   0x384775ff341dde85, 0xbd883bdfb9a33bda, 0xe8a3c2945228d46c, 0x71130ae9cbf70dcf
        .quad   0xce6de4c118c2a416, 0x9906a69458556b17, 0xa14f818f76962ef7, 0x7dd6c7c3f0cd033b
        .quad   0x6501d65d6bbe7858, 0x0cebc110042f8eac, 0x8d952e5a52f63cf5, 0x7fbe74519ee6646b
        .quad   0x2c207f362e9476c0, 0xba6bd54953d19174, 0xef09220eb7ad0b33, 0xe178b5361aed5179
        .quad   0x3b40fcd93fe33755, 0x0ae6b2407ff81666, 0x20480f60aa2a9e43, 0xcfdfb326e2a0d873
        .quad   0x0be67766be8e14b7, 0x34adbc60b3655942, 0x16bbaa8f0d364bbf, 0xf4b4cf77c4e9fc0f
        .quad   0x4ac8e9f0a671901f, 0xa5476cf85528cf15, 0x93dbda2e11e2e154, 0xc7fa580a2ef2c243
        .quad   0xfc0ad09dc067b468, 0x402b7cfe7640a576, 0x21042f9a0e1cd792, 0x09618cd3b0680658
        .quad   0xbd60e91a291fb0aa, 0x2b29d1f01cf7ba2c, 0x6e988da4a33728d8, 0xae440496ad312bfe
        .quad   0x1b79b69510d2fc36, 0xf08dd35ab4131d67, 0xd2da8c3a9a4766fe, 0xc399c85b74fa4647
        .quad   0xe4a5c845f75d97ce, 0x91bb9d577af37ad6, 0xfe2e78b0b8f12abf, 0xcf6cfadb930c427d
        .quad   0xe098a200e1383ee3, 0x80bdb9dcbd14ce7e, 0xb30c7ad66b3f449e, 0x13030b2b11a9993d
        .quad   0xbb61d674032cd264, 0xefff8467ae760239, 0x20c2ecd20f5e6216, 0x44361bd09f11e952
        .quad   0x59e12661b62ca207, 0xc14ae6f9cd54e583, 0xe6c4b5cf4b6a2f1b, 0x4627a04cfc18c01c
        .quad   0x4d5f03af6da6a283, 0xdac03c37c904cf4e, 0x89efec09efa8c960, 0xb9ff4d6e9a111f0b
        .quad   0xed9d5c7c42015ec1, 0x7cf8c5d1f50d031a, 0x939a6c0bdba10f4f, 0x44e8bee9ea4eb910
        .quad   0xd3180ba7cca36d01, 0x8611d11e5781f124, 0xcb5079e8acf2aec2, 0x16d21a1b5c189e83
        .quad   0xf84565b06716a62d, 0x59d1f638736e06ab, 0x0a97b184e18c0f90, 0xbd23acf18e7826a1
        .quad   0x6b2e7f9490f7c66f, 0xdce0dff16128de57, 0x06a181302d6f8be5, 0xbc251deae2e7b1ee
        .quad   0x5c5b206e209b247d, 0xb5458bb3b689c5a5, 0x3683c822321c14a6, 0xb668bb407c7dded0
        .quad   0xef5655e7ba19a6af, 0xc88bc834ee508aff, 0xc89ccba75b06470e, 0xa01fbadae86aa84f
        .quad   0x7af9f55b2f227f14, 0x8e54bca3357dbb4b, 0xec941cbf6cd4f5fb, 0xe4e1895001289eae
        .quad   0x949960450d4e28a9, 0x9e083e5d2a234610, 0x1788fe98a301fa44, 0xc09ce1f3202afd48
        .quad   0xd79c855cb6b00731, 0x33e0fcbdaa3287cf, 0x4e892237526b5043, 0xbc0bb9755f44c3a1
        .quad   0x51ccb1dbe2dc3935, 0xab7e93a20a0104b6, 0x5df3c3a05a450cb2, 0xbdf2445738ec1715
        .quad   0xe06ca9026ac3a917, 0x193198ca621f7bc8, 0x276acec535b866b7, 0x4f685024f1e8a332
        .quad   0xa2b7a8c2c2fbd641, 0xb8b2aa96139b62f0, 0x258cc63a885219e9, 0x318437002721b905
        .quad   0x22f2d22b4b6027ab, 0x62006b9654abecd2, 0xcc70ba4699f62681, 0xb81c5fd354b256d0
        .quad   0xd863243f2ed74c2d, 0xf3c3fc849befb70d, 0x6d9bf53e9f8e4e45, 0x2b74c5c45ee6eda8
        .quad   0xfb813f30209f4968, 0x95d8cabff925bb9b, 0x4396206f68e3d359, 0xfbe5aecd4c2628e9
        .quad   0xf931bfbc983031a2, 0x6e143ef4bc57f044, 0x9d05256368d17d70, 0x61d16768523a0e83
        .quad   0xd95413f69f402e50, 0xdf80489dc5d494b1, 0xe8105bd249c50886, 0x0fe29c685f2c4429
        .quad   0xd012241f99dcd59e, 0x95130035e4bca3ff, 0x8a80ab9e486975e3, 0x7e82cbb37b7caeee
        .quad   0x6709576232dfb33c, 0xc4ba75dd70121a89, 0xc151ae6f84329102, 0x404704573b604bcd
        .quad   0x204a5721d468c3c5, 0xdb3a375336eae425, 0x5bcaf48b76cd51ed, 0x084bff8d50304332
        .quad   0x66d8836b96a62c30, 0x3a3cdc7849bebdcf, 0x388344a532d359e4, 0x46d432c8f2b889ca
        .quad   0x62f5f78a2febca93, 0x64519391fb6ede74, 0x1dce60620bd80fe6, 0x750eb3f79b4277b9
        .quad   0x7c9ef869b51045a5, 0xdd11ec77b44b053a, 0x514f233c22fb1a5c, 0xfe2806ce12e434d5
        .quad   0x77d133d2804babfc, 0x8e8feb3271fb33a8, 0x6ca2c76315eb5372, 0x5c4a6b4564f35c39
        .quad   0x4951cfa99465e174, 0x0550b19adb1c262b, 0x61e490e6562d5981, 0x61242ea893bbfbda
        .quad   0x19d5eca7699f8f90, 0xe7c41fca7c340ecf, 0x50bcb9ff0f8de7ca, 0x05016642f54c4bf2
        .quad   0x48b6780329cf9479, 0x15c6cc877468f7f8, 0x5ee440581aa2c206, 0xdbcc097446753f4d
        .quad   0x2049c8f968a4234a, 0x0b18c90706836e50, 0xa86c086f4fb52678, 0xce3be0735f2bb8b0
        .quad   0xf08125417d863b4f, 0xfc0df47e47e7ee5d, 0xfd6ecec83571c220, 0xe9899c1c4566a9e5
        .quad   0xd6702fab91cb1466, 0x1d007a218dfa1ed6, 0x59cda2d3a960a523, 0x2758721121ff783c
        .quad   0x59974d21c638aec4, 0x4733b04f26b0eef1, 0x9ce3e9fe08ecd288, 0x4c30dd88d8ac088b
        .quad   0x257e9a72ec3ca2d5, 0xff022a4dba338ecf, 0x0378bd62ccae6fe1, 0xe2e46231662c56f4
        .quad   0x9a869bcc3ae6178e, 0x1a60285c9adcb6b9, 0xfb5eaf4a803918ae, 0x589e0905b8679034
        .quad   0xbc263e66dfd22cb7, 0x2a3ce2f4b93999c4, 0x32957b45c3bf4cbb, 0x4abef8f4866606e6
        .quad   0x0101ef4294fdac71, 0xc955af13beaae3c2, 0x2fecbb8dfafc16fc, 0x3d6c0228f14603fc
        .quad   0x5fafcb62ce3ad6ac, 0x07e509d9f9db6352, 0x99edaca0c9cdea9f, 0xa1222ea6dc96f3dc
        .quad   0x23176620050064c8, 0xa3d7345cae1af1df, 0xcf189c25cc388c67, 0x13b5a065e5a29e36
        .quad   0xb943ceda942bcbe2, 0x78d7ad88a3a1355a, 0x44e2f1c7b7413758, 0x5862fba8a5c688ad
        .quad   0xee636f15cbb07f9c, 0x0df51274de04a890, 0xbe30e92c5853e1a5, 0x3aed3092a6b1f1e1
        .quad   0x99b0771fbab62294, 0x725404403c14d1a3, 0x9bb71db7be0d9884, 0xbb9c432f02d6de3f
        .quad   0x759ba12c99ee33f5, 0x03ef61f95f9cf664, 0x9e172ce629b6e55d, 0x2fe0bb89e15b591b
        .quad   0x7eb21a50f707dace, 0xa83f4462b3e92a74, 0x2cb0dbce6038bc64, 0x440b8a59a1a6d8ed
        .quad   0xd21ffc38d03e3137, 0x21341035ab143519, 0xf824204d8f9d75a5, 0x554f73624b4c53f3
        .quad   0xb2570694d5802805, 0xde9aa36117406e31, 0xecc7fed530833100, 0x84549fce3adf91cc
        .quad   0xb525eaa5ee4fe49c, 0x0cd48bb2c7c6795c, 0xcb8a76a2bd0eaa1f, 0x1682f18ceb57e565
        .quad   0x9d5f3bf8ff304363, 0x2f9c181230fdc28e, 0xabc8185abbad249d, 0xe8d25da058af0a9c
        .quad   0x3ce60a5bc769bc41, 0x0a52d0c9bcb785b3, 0x8ade7b25981de263, 0xdcb57a15d5c82508
        .quad   0x4dca43a05a2bc299, 0x5f860bffd10acc92, 0xdf0c836c07bf50cf, 0x9393bcf86453825b
        .quad   0xbdd06985a771a659, 0x7d6eb7030a5eab9b, 0x5453fb0d22f1995c, 0x5cafd7671e828abd
        .quad   0x82d923bbc7f1be89, 0x761830032f672cb5, 0x5da34373957544b5, 0xf407c44ce1bbf424
        .quad   0x02afebcd3c54f46c, 0xe3096019a99996dc, 0xc7d347f8a14c67f4, 0x3a922c640549e184
        .quad   0xcd7adea3882f9e69, 0x786b1c1ddac201c3, 0x239fbe0294b44b79, 0xf874285395e4ef38
        .quad   0xc03a0772e87fc50e, 0x3e185e8002d2c123, 0x83b9a62c6a0e03d5, 0xe78dc7455d28150f
        .quad   0xf83022387d4490de, 0x4a8da58e375397e4, 0xcd48e16cd4c0a22e, 0xfabe8c67336a8c1f
        .quad   0xd1143ea1cd593eff, 0xf4992505fb0c7323, 0xf5a3de38b4d1ee5c, 0xd91eafebaff0e50a
        .quad   0x78f7cf35a7fe29eb, 0xf8c50868ca1b5022, 0xdf22a3abb3e36ac0, 0x733fdc39cdb088a2
        .quad   0x7439ffecbea4aaab, 0xd6c02ae5b809dc7f, 0x047d6bae0273ade4, 0xc820bbc03981bdb2
        .quad   0x07db76ceafad8b32, 0xa3b1e7fd18e33df6, 0x1753a161b3ab7c24, 0x40838e0e2b2abfff
        .quad   0x75c8553d11ce1c45, 0xbad90dc6dd7c25dc, 0xeb7900ed88531a85, 0x5e6e5716458234ca
        .quad   0xbbb3a25ff7cf8bf7, 0xd7f7185809e7391f, 0xbce6201f4aca80cb, 0xdee09e70ac13125e
        .quad   0xada0b2949b769b87, 0x47c6d5ce16a4bfe8, 0x086536fcd22dec50, 0x5b7a6ccccb08e64d
        .quad   0x8dcd81a214863aa0, 0x88223c7ffa0ef851, 0x3c566b809732a781, 0x0d372c854757ac67
        .quad   0x75f51276ca0e877f, 0x5eb77a5120c360c6, 0xb29ef3aae5bd44bf, 0x179bcc269b1b3f8c
        .quad   0x5e7342793f20d443, 0xe82578035c9ddd74, 0x176c17c2215676af, 0xbd8c3a31fa0620d5
        .quad   0xbc73ecf82b2c3de8, 0xf7f211e889903e54, 0x20dc520cac9d2acd, 0x7b35e343792b79d2
        .quad   0x831372706345255e, 0x99f1a34ee15e0cc2, 0x98a2deba0bbd07fb, 0x440e2bc385f97d08
        .quad   0x4afda5862b5dea5d, 0xed427806ce54ff7b, 0xc74ce677f8bf0956, 0x2a701f20939a2977
        .quad   0x099aca799b8e6e6e, 0x317c7ff5cdea79ae, 0x6053cb3be07ea7d0, 0xea53b2d5b49dcad0
        .quad   0x6298cec3aa4ae9ee, 0x2492ea47c525c156, 0x7a45a1840b0703f7, 0x4d90e42f1f4fc694
        .quad   0x7d2d30a97597e7f7, 0x37d772a70a3a554b, 0xd14b01b3872f182d, 0xb0d0396ee51f3b77
        .quad   0x0aced8cbafe009d3, 0xfdff438bcce595ff, 0x7caee9f3f9dd8f2e, 0xd64d8784cead19d5
        .quad   0x41d7c3f3bfdb3f05, 0xa4f36c4635092bf4, 0xbf06c767e081c1cc, 0xed53bae1e82eee1a
        .quad   0xa04b4dd2e8a351f5, 0x3adf782451077e94, 0x33d6993ca738189b, 0x29a1c88d598990b4
        .quad   0xe3758748b812648e, 0xeed1784f9df9ceab, 0xe3bec305da6f8854, 0xf48457d006b7bc6a
        .quad   0xc5bcce8b97879469, 0xb2d69e4e50149b45, 0x594d1408f0808e62, 0x861861130e1c09f3
        .quad   0x7dcd88caa3602b19, 0x1161111bd3a087b3, 0x9f6f9226e83c60ae, 0xa9859ebeb8affaaa
        .quad   0x592b3884ea1efce4, 0xc1769079b88080e9, 0xf595ae8003ab51dd, 0x3919e628241a89d2
        .quad   0x282cc57535ca9260, 0x9a43390d81c92256, 0x77639be1cb14abe6, 0xccefc23fe45d3224
        .quad   0x7f6ca04d6f3a48d4, 0xb31a31001c149eec, 0xc41c7ac04d3fa98c, 0x956c7583f9c3ed4e
        .quad   0x7a3408e899679160, 0x69025ff798544a42, 0x87997446db6d95be, 0x0de34048bf7e4b10
        .quad   0xda3270c006585f85, 0xb80caf7edb75e005, 0x5117c4bbb6658c80, 0x94123ee59f2a0062
        .quad   0x2e93b56b11755162, 0x600d75a84b724cdf, 0x7423d8130796cf08, 0xbe9ff1e28c84a7c0
        .quad   0xea1f6db4f69b55f0, 0xac1e34bde2cff2ec, 0x99d16cfe61f80606, 0x1f6186e71124bf58
        .quad   0xcfc89d27596068e3, 0x75bf1f3c797d1b8c, 0xf8b8f1290ac7bd99, 0xa1b3ad7cfab01ac0
        .quad   0xff47507c9bd3336f, 0x9ae0989eced73fbb, 0x259d8a6bd7e8f6ce, 0xf5625e60e57a7116
        .quad   0x32b9291bcc89b9da, 0xaea4864fa63869b6, 0xe289466162ff21e2, 0x7a00ce16999347d2
        .quad   0xa65b18eabec513a0, 0xbbc267788aad1028, 0xfc56067566201b6b, 0xd57be5f1bea74e3f
        .quad   0xb8ab4f080af6d1ac, 0xb3b6c2f4af305ae7, 0x122362c4b74b5999, 0x86215dd92e990324
        .quad   0x91fe4a805cb5a660, 0xcfa03a10519227af, 0xb14d3d39a59ef8a5, 0x9fa317d05efd0af7
        .quad   0xc754db0100bd5810, 0x9c5bb32f6091ce67, 0xde420d319ff8266a, 0x3239096c3ac1b7e6
        .quad   0x8c16e63cad919f87, 0xfeafd6b7227e56bc, 0x6136e67e5184ca4d, 0x2daf28f541063298
        .quad   0xcb11bab8d5961276, 0xcb0b545e76c04310, 0x0c7258aac47851e6, 0x63ae9b64a612fd12
        .quad   0x4716c591a099796f, 0xe690d271386dcf00, 0x87b11469df8eda57, 0xb99434b4cb9c97e7
        .quad   0xa286b94121a8194c, 0x7bcc562aeb9cef0d, 0x84c0c821efd5dd8b, 0xf858d2abe39bd4a9
        .quad   0xb058e4c0a7086ac4, 0x6b51cd685a0b7b8b, 0x3e8f14c0b8a27a1f, 0xeeb311fad95c32df
        .quad   0xb668271f3aaa6c84, 0x84879f3651a51105, 0xc5464730b86e5980, 0x0b58bdd6abfc0f99
        .quad   0xbc5d02ca17c52166, 0x58d3d6bf701215cb, 0x250d00c23f0a32e2, 0x63c89de8f1d86bf0
        .quad   0x3071922d383b8361, 0x94f78525222acaa3, 0x426684c411456db2, 0xcac895e571e68832
        .quad   0xf3df64db8805a8a6, 0x171629241d116d03, 0xc8d2df187c2ce46d, 0xf7a0ebc7ba79553d
        .quad   0x1ab46c5f1c77fe89, 0xe08b3163cc84e6e1, 0xb4079ae289d245c9, 0x86c70ef8923381df
        .quad   0xa84cb5d587df4040, 0xd36e8c0e538f9df9, 0xf511651daf53089a, 0x1e45fe4a70b23530
        .quad   0x4cf5c4d9b2147a10, 0x859e4a495b38df70, 0x03db2d64c0271228, 0x29dce68ace80b2d5
        .quad   0xd4b5812e8adcf87b, 0xdf7f5e43511c1bd0, 0x618dfa95f2c78076, 0xcbbf71dee7df788e
        .quad   0xd040a7128969330a, 0xe5ee8d514e5c01db, 0x75d3a47089d5e956, 0xf077c995d1f81c26
        .quad   0xd18f3e112c38e094, 0xe0f984998f9b9d84, 0x1d4ad472eaee6a98, 0x8df078c376af0ddb
        .quad   0x254247c901f5102e, 0x109a3902b5bbf85b, 0x7ad5265f200cb654, 0x3d01a70b5625fc16
        .quad   0x576c84c5e2db6f24, 0x81e6391ac016be72, 0x12419f425f29c562, 0xaedd27b0b99ac2ba
        .quad   0xf662b49923e6433d, 0x1f774fe2832cecf0, 0x77d6f4ddfbd28b3f, 0x6e475de6e8dc250a
        .quad   0x630a6ecfad16b4d7, 0xee5e86cc453d5922, 0xf80b557222bc7801, 0x8af97f166bef52f7
        .quad   0xf9298d586abab80a, 0x80f58469cfcfb9dd, 0x1692beb82e09f115, 0xd47bc6876d4ca92e
        .quad   0x110845c2845438d2, 0x4cbe9eb873ccc6e4, 0xd6faf1e311b10489, 0x9829f2e2b9c7f2b6
        .quad   0xf6a2338551f92745, 0xba64f3747f62231a, 0x0a2261fcf48322a8, 0xb37918dd4b6f45e2
        .quad   0xdd09220a0a577779, 0x54bd35b81d1b79c6, 0xde9e2c1f6234a839, 0x5704aee7bdfef7de
        .quad   0xfcd6525553a7458f, 0x0783556abed604fa, 0x63755c89b0765cfa, 0xd7f97c52831ecbf0
        .quad   0x04d72c00abebe135, 0x0b00f4393d32baba, 0x95da942e96271329, 0x9829248d65fcce35
        .quad   0x05515880860c4ee4, 0xf9b29a4bd9f2b586, 0x51dd1448d57d0c7a, 0xcff0df65e599c99f
        .quad   0x265e3f9e7d720f99, 0x0534d40513bc5b4e, 0xfba6a5547ad0fa6e, 0x0e0e5d54a3b8dbf7
        .quad   0x21f42c0655ea95ff, 0x8c0ae50f7b5e11a8, 0xb735da851796c628, 0xb4e8ec7e239812c9
        .quad   0xfd0ae1f70fe17167, 0xbd4c184433a32a13, 0x712701f33faa1175, 0x1cdc38f1cfb4135e
        .quad   0x794b005050199568, 0x116b0fb6fc8a3ab8, 0x0b1b6a64aaf6b8c1, 0x8f137be05ecec5dc
        .quad   0x7b1a080f8f2b0c89, 0xbd185acf139c8a42, 0x4bf4addbdd07dbcf, 0x80a1f345e3de6b96
        .quad   0x92d35c44aef5339a, 0x2d8d99850796e7cc, 0xc112071bb2df3ce6, 0x054df8316e7c6441
        .quad   0x7caaad985ad53612, 0x754b9b7f41df4bf5, 0xbdc749ad938c0e0a, 0x128b6d36a46ec8fc
        .quad   0x483e8576aa518694, 0x7ffb6be552a3fe65, 0x2020bb2ea48a0ee7, 0x720368f2def92b42
        .quad   0x77872efc2c52133f, 0x6ba7c4032f1111b4, 0x7db8e58ad31d5e22, 0x820a9e172d5a2c82
        .quad   0xccfd562aa170d4b4, 0x4eaec880f40a4b41, 0xad5962af5119b8be, 0x28bf6a04721bef0c
        .quad   0xf64f8e6f778cdae5, 0x309ff1963b977d53, 0xf0d22f25933a21c8, 0x966548d7a5a3d2cf
        .quad   0x732b60eee47229b3, 0xc007e3ed8715e413, 0x7a7d7c0c47d71c10, 0xb44e013b76542673
        .quad   0x1ec3a385954ef9c4, 0x1576cc47d9bf2475, 0x6e80a2574b7b556f, 0xd8917a07d8eaa77d
        .quad   0x7552c226b31f1c7d, 0x417310238fca5506, 0x803b398afbe22c75, 0x1f22f050be47870f
        .quad   0x556ef21366c35fd9, 0x4a095a478cd84101, 0x78e89afbb22446a3, 0x1c0779bac0a42a42
        .quad   0x4bbd9be90e09c8b8, 0xc5f51f67c7c734f1, 0x95721fc19c8bf48f, 0x5baf0e1fabe4d43f
        .quad   0x9acc48f7f2e0514e, 0x7eef70cadd67f922, 0xaafca66402b4b820, 0x72d16f427ebdf413
        .quad   0xa266cddcfdcf9c9a, 0xd78c8c4a984851e3, 0xda83df3d73ffc40e, 0x9272b821ff13ddb5
        .quad   0x844184d8f1c47831, 0x8b85e2744b0ccdaf, 0xa55e598aa7e3ae60, 0x6b7669c5cbb21434
        .quad   0x27b1f7bbf4dfdda7, 0xb9264c5aa36b4bc0, 0x42873d1a828c73a9, 0xfbcf718574547da2
        .quad   0x294848a92daabb99, 0xafec199dea295fe3, 0xe93e9034a1b9fa5d, 0xc8b68745a9f4c5ef
        .quad   0xbf38669051d445f5, 0xf1fddabf59360ea0, 0x29a57abdb54c86a9, 0x5446682e53ce4315
        .quad   0x211035b976f7f037, 0x85ed3af578e74543, 0xe5ea5539f3381a94, 0x2f649a151d13e531
        .quad   0xc7ee1856bef86c61, 0x0ca427154fe05de3, 0x91edd9be83ee4f04, 0x5389b4dc950e7761
        .quad   0x576e837c90c2cd61, 0x6bb879ee4bc7f579, 0xbedb0b75f8fdae47, 0xcc7d4ad65d0b5350
        .quad   0x88e8b1a3d077d5c2, 0x92370ee5e8f79017, 0x850d2fd1d3a2bf32, 0x892e76b27e0b60f8
        .quad   0x6dbfe64817a8b174, 0x572e88647db85698, 0x70c4bb429035ac0f, 0xcc40f9bc2fc20d83
        .quad   0x45867e85b71e4be4, 0xa1b37a8e36542f3d, 0x55cc830392ea6623, 0x4a8d6f411cc067da
        .quad   0x0bb2d26b7d889e7e, 0xba6ac96f3911fcc0, 0x2a63d6d9e31352be, 0x72a2b4a095af2ee9
        .quad   0x8a24b0f546810050, 0xb74fcc9589dd5077, 0xb17ec00cad0927e5, 0xa6193f289c708df9
        .quad   0x6b28d8dc6eb29697, 0x75497e8bc227c82f, 0x388140815b82a7d3, 0x0098200f879baa0e
        .quad   0xcba813131cc2f4bb, 0xcf6dda3ed769aa5b, 0x2c7660db28929eea, 0x07ea31401285d216
        .quad   0x041b384697eff295, 0x4ab5f146ff021e27, 0xe74d8626da222fd6, 0x8503eb3d04ba05cc
        .quad   0x69d3436dd1415736, 0x9b038e135b1a8248, 0x7a3e7188d008592b, 0x7df356b6fc898386
        .quad   0x95fd50cab4f305b2, 0xc8868157e914317c, 0x5638bbee87ce339a, 0x5705b6475213f331
        .quad   0x2b36c64728b3fdca, 0x14b039e4a998b761, 0x4c9a660199609800, 0xec711a3d568128e1
        .quad   0xbb9315027dbf02e7, 0x00dc364bf546929e, 0x98b627c5d4b51229, 0xefddf42453295582
        .quad   0xe626ac9c67132ed2, 0x0825a82967ee2214, 0x2df08ba7086136ff, 0xcd15c48e011c9e9e
        .quad   0x78694217845480ba, 0x134bb7eaa289ba63, 0x4d701d1c5b14169e, 0x0f6a9093c2404c6c
        .quad   0xc7e0f836b85a18ec, 0x8f2fb4cf84772a9a, 0x64507cc02a0583d2, 0x05ffa2d45bbfe189
        .quad   0xe14cf8a78eca3f0a, 0x05915d9803fbc00b, 0x4580b477e722ee94, 0x44c0b8a1609231c7
        .quad   0x0f1ce62a026524cc, 0x1a633a3c56bfdae2, 0x8d87f6dc1dd1c507, 0xf8b505a7e1cce77c
        .quad   0xb9eb6f3dc7ee49a6, 0x3f66b2f688128270, 0x95250c93236bab4a, 0xfba395efab35f6c7
        .quad   0x28c50612213d6ab3, 0xd223efb7a993420e, 0x1a947532da1f3285, 0xa9616dc82e3044dd
        .quad   0xcac252045cc18905, 0xb1f21700b577a540, 0x8c3ef243e48bec14, 0x2dbe5b86c799cd29
        .quad   0x928a18c27c500048, 0xaddcd0224768b4c3, 0x4a006c03d30f2bb0, 0x04e4f34a4fb151e6
        .quad   0x2a1ee726b26b4d0b, 0x7919590e9edc3773, 0x29400c80567565ea, 0xf38622ea2211dcf6
        .quad   0xb04987c8cb3698a6, 0xfcaadf207f746b63, 0xf4891dfb9cad7d31, 0x0e9981cab5653e07
        .quad   0x7e949b9c2f5c508d, 0xf2a246b86f2011ca, 0xa59f3d4d7c66f2c5, 0x9ec8375d9eed52b0
        .quad   0xbd144b2807b5a2ff, 0xdb3860a8c8d3057b, 0xf6af1dec23a64e49, 0xf644bb78b7c0c962
        .quad   0xf255b67c67c29f6c, 0xbf0c76ce95cb017e, 0x3637834ec2091235, 0x68d91dc740f374ff
        .quad   0x5b9b1b64323495e0, 0x977c7f87536401f7, 0xdcddc575bf589aeb, 0x082b49b034e80e1b
        .quad   0xa0061ec36be70998, 0x59e80e35005d27bb, 0x99c43e6af7a14480, 0x5b2aaeff9508eb3e
        .quad   0x63db9f95cab806bb, 0xf5af25f71b35a68d, 0x4e811368b6877a1f, 0xec6e9f8946009f23
        .quad   0x07e9331ff39eacbc, 0xebc59cf361d2d341, 0x1f58bcc0b13fc490, 0x07c325e0daa195b2
        .quad   0xa378b0c6675de982, 0xb173ecfa05216f6e, 0x2b59d4928802a432, 0xd1a6c6f11a5fb19f
        .quad   0x73a3a990c75895fb, 0xd022f7b73ebfeb0c, 0x12c3867158a164c0, 0x92df6cc5675daa3f
        .quad   0xe27a8a3567e1644d, 0xfe9093517bdacf6d, 0xf7856bb62af9415e, 0x15996b5018431257
        .quad   0x21fbcf3e785e8eea, 0x56ea5107c602f3d0, 0x31f0960338bc467d, 0x5c368e47c33bda69
        .quad   0x8be0b59a24c355f0, 0x19d298310062dc32, 0xc4eda63dc83a7627, 0xf9bf0ef152a778bd
        .quad   0xbb4b117085802b3f, 0xf09b06ad76dfc1b2, 0x7ea003df2b52221f, 0xe262f3a4d1c78813
        .quad   0x69594e71bed3dfe7, 0x9ca6ec51b2113bb8, 0x4798026e377a72eb, 0x4e2ca9bf7a5dae84
        .quad   0x66ef57563a543928, 0xa0b2337813aa7f8a, 0x58ab5e8540509196, 0xb410fc33b8a5a73e
        .quad   0xe455ca0e7f0b5ad7, 0x46a6ac432dba97b7, 0xbe3165f0c9dd6c89, 0xaa1385d34e8e121e
        .quad   0x04ec9a82e7fd1010, 0x734dbc460de0434b, 0x8c3005615550a328, 0x48813d7ac3c33742
        .quad   0x476e7a3c60d770b9, 0x6e780eca717b39c6, 0x0049a23a0274d953, 0x8c81e0b25881442f
        .quad   0xf013a7ce8ccd96d4, 0x0272764d24990371, 0xe70cd24141911d86, 0xb703e0b4e360c6ab
        .quad   0x751146eaaf8160f9, 0xfb7e2aed426452ed, 0x129cfc87132e5f2e, 0x2c561c51814d9915
        .quad   0x312c307615600d95, 0xbad9cdafb46fea07, 0x18658af5c0a759ea, 0x0e23d165e469a68c
        .quad   0x1532058686e9fce1, 0x4a9dc6f26a0489a6, 0xe82bd320e8c5f373, 0xd2bdf457e64f8dab
        .quad   0x12f6f511609f2736, 0x3b05eae882d5583a, 0x341eb150629d4767, 0x2fe0cf948db2fe3c
        .quad   0x072af2cb3cdab186, 0xfd15316f138ccd44, 0x8f96ec1a2575bd59, 0xb2b5bf10d8cc79c1
        .quad   0x9152836c4bc72a37, 0x6b5355c2679cb1ef, 0x4e5ca02d4b275e63, 0x886bd2158d8f6068
        .quad   0x389c9a6accac4099, 0xee94f952103c3fbb, 0x176a0d96a2b0c7fa, 0x2923b1f5b4b2b816
        .quad   0x3976df06deff1e7b, 0x8e73562f1aac6399, 0x44ece50693978568, 0x2f13bac3a0bdd8cc
        .quad   0x8588d47990fffef1, 0x19a342402bb7659b, 0x5860941a2f645fad, 0xe8b1a244ff148071
        .quad   0xc4fec9d2754cb406, 0x54914f4e260dc3a0, 0x2aa66587823c203c, 0xd7b4ce10d60068c2
        .quad   0x5db6bcb905030d0b, 0x1bfa2d0ee02cd24a, 0xc8c60fcdd68f5069, 0xf85b3b3f1855685c
        .quad   0x4668f7b7584bf8ff, 0xe7b61b0b97aea26f, 0xca2948cb92b7bdef, 0xb4e0780455676f12
        .quad   0x54c3fc857a5939d3, 0x12eabfbc95ce714a, 0x93e1c2533284e6b2, 0xe28e12c9ff0d362b
        .quad   0x4b3ddf16930f4b75, 0x63534d02664f4396, 0xe0c7d2a13528d6c8, 0xd92acf9f52d568aa
        .quad   0x5d9fffb9200f9f9a, 0xe4ca6985a636ae58, 0xd157145466a7be4a, 0x65ae7966317182ec
        .quad   0xaa5b59ccbafa8bdb, 0xf16805b992bd36c3, 0x4a0be8692041ee50, 0x727b81a435d65698
        .quad   0xeb63cd7e633f7a0c, 0x1c265a13bd9afcae, 0xe082aca79d1e8959, 0x2c40f04e507b6381
        .quad   0x1dca5c4f7f71a606, 0xca417e24962a23cc, 0xde8f390434fb1020, 0x89afd7f4e9c44077
        .quad   0x43d42ebf0ea03aac, 0xd3596295e7d304e5, 0x126b231eba219c3d, 0x692f014e3ed5fb7b
        .quad   0xdff8afa478d46e59, 0x6bf00116cc1aa767, 0x26eae3d96ac4e734, 0x06b824129ac85328
        .quad   0x8731017d582d042e, 0x67d3c5e9eceb07bf, 0x9707882211b3eca1, 0x84d6c1b190c3e738
        .quad   0x9fffce0e0a03cc76, 0xe1d0d0e3f45457b3, 0x42fef44d439ed235, 0x71634422d241b359
        .quad   0x57c3c5ffa8c7574e, 0xfd3c30228ab73ba8, 0x711dda6089ca378c, 0x0928b61ae42606b4
        .quad   0x637621eb8bf6355c, 0x919b98c9900c9aff, 0xaea45e75f158fe3f, 0x1bfdc421a4e01c9b
        .quad   0x91acd3dfec5544a2, 0x46144c22f2f1396d, 0x0bc42fb225310766, 0x955a57ab31fa639f
        .quad   0x469cf9c30c279b84, 0xc6b5fe4d7c8b1360, 0x7e4e3fd2e300db55, 0x90e8c07ac390445c
        .quad   0x6a34bb1f7ec06c7d, 0x323673d26e07213f, 0x947a849e804a80a8, 0x14d31c112ce9dec5
        .quad   0x85470edb9680e589, 0x02e951b64e2f9d15, 0x1d3d01d77ca52d30, 0xb07cb7edb3382f1d
        .quad   0x92fec1eafcecd186, 0x9bb49462ab1e1deb, 0x4d2e425d62754db7, 0xefcb2859f8f1075d
        .quad   0xd8a559501b5b9408, 0x179d13d816e6c786, 0xc00b2f3c6bfdf7f6, 0x9fba6503bd324fe6
        .quad   0x70f2bc3e833bf7bd, 0x5b54aa5dcfe7ffeb, 0x2763732c60f4b269, 0x1193c7e0c8087d8e
        .quad   0xd14752a1c16ceabd, 0x3d5d19e55e5c6e71, 0x3c7128609d34d77d, 0x8120f974fcb1ad7e
        .quad   0x77043f874628712f, 0xf7e1dba5bab1ba60, 0x08e443bcf97412a5, 0xe99a18b97be77352
        .quad   0x3945288c7da287fb, 0x304d4cdf811eb604, 0x91447c50de0d5831, 0x1720ba62991b8f7a
        .quad   0xbf05be3ae2256347, 0x89c9fa7bcaf247bf, 0x150040329de4e3c1, 0x94a2ad67d5d27572
        .quad   0xdd69dd626b1e20a4, 0xa75dd7dd70bc0f29, 0x69796339ceab89b8, 0x6122b31ea38df806
        .quad   0xd23f434eb72b1652, 0x41ccc84e88c714bc, 0xa35a80ac53280713, 0x4f75cc36efeca116
        .quad   0x16f566cb9edeb78c, 0x0a221dc187962613, 0x21521352331a63b0, 0x4b99298b563e983c
        .quad   0x5d90e61ceb74df09, 0x3b5cb8dae9ebb89b, 0x6e6a55678ad39a3f, 0x0e733cab7855577d
        .quad   0xf1e36a40fcf1c144, 0x5f7f16b447e5f4b0, 0x61109e0c99cfb468, 0x7a1c460eac481a70
        .quad   0xceece8c97f20b352, 0xf1c860e7b1a4b7b2, 0xf8bb2b58ce81954e, 0xbaa121515ab11034
        .quad   0x45f6ea3aaa808c90, 0x1fd4121f7ce05a2c, 0x76694380ac35ca36, 0xba7a5cf490c2b67f
        .quad   0x843b2ee56cc3a0cf, 0xe56a3ee689f1785a, 0x887f4f9dbe4a15e1, 0xe14bebe4768724ec
        .quad   0x9494b2ee44ba50b0, 0x8ae260641daeeda5, 0xc9055acd4db8c3d7, 0x45574af8e1850322
        .quad   0xe65338c490957a5a, 0x8e6301b80499e226, 0x7dd1a30443673af2, 0x4051750eaa2036e3
        .quad   0xa9916f1bbcc2b3e0, 0xae13437b818dc633, 0xdcb97cc0fb666598, 0x1d33402e3fd86b91
        .quad   0xeb38c4188a777e47, 0x7b465e7cbd78a9d5, 0xbca71d6282c7aa21, 0x53d2632597cd1810
        .quad   0x9de474abf1f41f1f, 0xea0856d46e2eff78, 0xbf6a91ea5e4a0d3d, 0x37e26cf2cc3d7787
        .quad   0x73146ec49f885ac2, 0x49b4bd5653814ad7, 0xb39585ecee938feb, 0xc83298531d26be06
        .quad   0x44dca2b5e14505fc, 0xe653bc4586219a0d, 0x04054a442b4519b7, 0xf001978ccafc5031
        .quad   0xa8f9d8a5190b7ac2, 0xc3f7cf0cd0d21732, 0xd30503d16922adea, 0xf1a7ea556b99e888
        .quad   0x60bd72c777cc5ad6, 0x52766e67b223d4a4, 0x4ea590b16de7c13b, 0xd297b403d016aab8
        .quad   0xfc3d2a7cea08cc8a, 0x3d2762166db83474, 0x7d7b56ce6c7c9615, 0x5fa16d28b537fab0
        .quad   0x055aba00b17dcbac, 0x5bedd5562b3a3906, 0x2aeaa03f5b3b36b3, 0xb9b296679a3e9041
        .quad   0x069749e7739718ee, 0xeb9e4bf4c5af7b17, 0xc0c5a76782b52b87, 0x52f8cfb017ec8f99
        .quad   0x91ab38abe3feccfb, 0xff25fd5fb8775853, 0xbc47096240b1bc3d, 0x75ca3e97ecf19fd3
        .quad   0x457b0b059363bb7b, 0x5f3081d902123588, 0x2ca5c6c77b665b1a, 0x21db18f88440e93e
        .quad   0x7f9acd0c2d124908, 0x0448728cb772ec9e, 0x2700983bdb785529, 0x6883dff16cfe07eb
        .quad   0x60611f382fc95a79, 0xe388a4762f4f8775, 0x2cd717d533f2b319, 0xdf58109a1a06d2d7
        .quad   0xfd6667c6e71867fe, 0xc03a3081db978163, 0x8cc05425fbd3a996, 0x9570f7b1e6936339
        .quad   0x6d36f5ce2f781511, 0x52b832ac041ee837, 0x66934aefaa475bf3, 0x4cbe97ab74d62f96
        .quad   0xcb9f8cd9edcf0eea, 0xec8961af35dd8758, 0xd786a85987b6ff63, 0xe0da49badd4f1c9e
        .quad   0xd051c5026e5eeb05, 0x09f1a120e057b5b2, 0x3d4522aca2743675, 0x39e1bca98121ec38
        .quad   0x01acdbd7294b0576, 0x848e3f088a3dbff5, 0x869201e5a31c5c7c, 0x5b71c8e4e98d998e
        .quad   0xc11566704b7405bf, 0x669cf17d9d9ed8a1, 0xf972cd2c1587a024, 0x59d7ea98e4a83fce
        .quad   0x0cf30c2edd305172, 0x2b5a2527868cc5ba, 0xa0108040aad8f49f, 0x9311c0daa2c408c9
        .quad   0xc2ee4d42b56a0dca, 0xeeb65ab0b760f256, 0xc91ecf55548c24ba, 0xc50c379e3566f664
        .quad   0xd3993b16b95dc20c, 0x7f021943df4ddbeb, 0xc1d9cf8227cfbd51, 0xb3cede699469ecd4
        .quad   0x48b3e159afb657ff, 0x22890f1ee9518e19, 0x0f661d573c55d3c4, 0x4c7fb038f6a4aef2
        .quad   0xc328202edbf45795, 0x4cc4ce6b32bd064d, 0xfa76a767f3b3b381, 0xd0372b832f348f9e
        .quad   0xeb75027bac338b91, 0xf7b6cd2d922aa081, 0xe4fb6d7c59774d4a, 0x98ae4289c4be4607
        .quad   0xe8bfddd6d7b27363, 0x375802d5b9bfb6b8, 0xdefd16a20d8324e7, 0xf2d7a0937d83b7bb
        .quad   0x016172ceae8c921e, 0x4f5074a59a82c6bb, 0x5ec20047bd33023d, 0x044b60423720df54
        .quad   0xac3b20be601c4a49, 0x9305497611270229, 0x77e2afbd208a7d4e, 0x21e745e587f64fb7
        .quad   0xfbfece5e5c636e6b, 0x2d3b03b5b549e9c6, 0xd0f8335bb448ab30, 0x1f8ea2db6ec9bf5f
        .quad   0xdaf7a20cb40c3193, 0x702dd048f2e0f6af, 0x1846716e613527f5, 0x03488fb951912573
        .quad   0x11928f0598e69fbc, 0xfbe48d203132af40, 0xaf84e2aba9b05deb, 0x3c663f09ef72a7e7
        .quad   0xec6c3aaca343af4b, 0x9040979e4b9454be, 0x1c4a66ebef334a7a, 0x3f5a44ac9126da07
        .quad   0x7b4a19ccae3cb84c, 0x1f8618504aadc6cb, 0xb7d5a9daea66810f, 0xfb4ed6c5ca646094
        .quad   0x6cf408ddd008474b, 0x21d3991db5649c73, 0x5ae59621ad800e10, 0xa35451c2336bbf49
        .quad   0x10e158bf1af7ba65, 0x558c579bfbb6a26b, 0x807ba7b39f3c9547, 0x9ca7df3ef0618f1a
        .quad   0x84c65896034f81c2, 0xc372a75ea3445494, 0xb725a1b64db4f43c, 0x4641a8617d91d400
        .quad   0x7e3ccedbafc8fe5c, 0x5016e54eb3edabb0, 0x6f60743ce67d79a6, 0xb6888dab34ddc1e0
        .quad   0xe0f9a99e972b1f82, 0x20fe0c40cddc3935, 0x454c1cf93eb4f76e, 0x44bc7580e4aa9e16
        .quad   0x5f5f75c648811114, 0xc8dc1579cef4a36b, 0xfb3ff5f9c4437bad, 0x10531b2b8f46b23a
        .quad   0xc5676dae9cc2e292, 0x655fd947fef8d436, 0x62cf533fe3d10bcc, 0x8f2d6da4afe0b157
        .quad   0x162fdb9e463b6972, 0x0c3b0e39dbe1348e, 0x58354b3362fdf5bc, 0x7d6a6f1605fe3595
        .quad   0x27e5d973ce7f5846, 0x8c8c4caf74187a35, 0xbe26ee1e96cd2174, 0x8254ff3b600443a2
        .quad   0xe464e536e77bc72d, 0x958855e2b50542b3, 0x9a467c51fabd3f91, 0x5854876fe6d12a77
        .quad   0x0aba0bb73833adb1, 0x9cde873719006dfe, 0x85797c65e8e78d17, 0x34a5543d5fc3cf60
        .quad   0xd0aadcab04109dc7, 0xfb0ad101c151e02d, 0xe70d435c4d0fe9e1, 0x8ffe7985b4453baa
        .quad   0x9e09b613c46cfd55, 0xa3590440d4291a3a, 0x8a4b6f2dd96b40e2, 0x0eba3ca2c4715c55
        .quad   0x84f586a331b81c17, 0xdbdc5734bc544925, 0x8bf37bf4ff31a858, 0xc1117df9434fb44b
        .quad   0x5b1f927e8234147a, 0x5c61cbcf98ac8a2f, 0xf00db871a82781e7, 0x3c84ccbcb3cc998c
        .quad   0xef6924b6c7ada50d, 0x5cc1fd1b44efbc74, 0x4b2bfabcec65f23b, 0xfcb2023cdfc4d38f
        .quad   0xdbce1353297307d3, 0x3899d2a8de8e5324, 0xb4931d349945c77a, 0xc932a679566d3e57
        .quad   0xd1eaf5e53009d4e7, 0x4b5ed9928b17f55b, 0xf3dd2684487022fa, 0x68f5601ddc53a274
        .quad   0x040bba05d56fa537, 0x532f76c22cd488a9, 0x2ddd24323a23bffa, 0x82053f3d339afef6
        .quad   0xcddcc24f6454527b, 0x648019779da4528c, 0x0dd4da9db4086809, 0x7b3ec3b33bd797f8
        .quad   0xbce24883e934e6ce, 0x982dd3039a83f25c, 0x5e298d0f5eed739a, 0x8909399861a1890a
        .quad   0x88c7c3217f08bc9e, 0x66fb6bbcd89b20b1, 0x0807b5622a4fa320, 0x85c3f5a30187d40c
        .quad   0x55069cd0b4239a71, 0xb58c9a42f771bea2, 0x0a14772b862aba27, 0x0897386e09ca6601
        .quad   0x946b8c6383667d36, 0x926ddabd5c6f1d05, 0x7f61a1fb07d0b8c2, 0xc91dbbd78621986a
        .quad   0x83dcdce6e7005bdb, 0xe7ebb41bc41f3bb0, 0xc315a75aa625b142, 0x26c18e128e17e2b2
        .quad   0x9330355cbace1d68, 0xf34b869230ce8e68, 0x6391f9f81889fb31, 0xa4260c3693529df3
        .quad   0xc387fe8a58fd01e9, 0x04ce583045db424f, 0x028ebd66c02df35f, 0x3db89360d81b3c65
        .quad   0xb33d83207b25f04f, 0x37f6e411460884c7, 0x3cf4e4c5b44f8506, 0x08116d79201013c3
        .quad   0xf53b3009c75d5390, 0xb640dfb38795ec52, 0x4d529036805941c7, 0xd933df74489fa882
        .quad   0x996a850990919f91, 0x6022b92c7ad277a7, 0xc1fc25ce9c7d1ced, 0xd76c0ca960b9e0d5
        .quad   0xd326daf1220285e0, 0x6806aa4191c4df75, 0xa02de53ef6b3c6a7, 0x308dd24bc7c607c6
        .quad   0x4545001390c99da1, 0xd3acad70c509cc24, 0xedd6a22c5f51b956, 0x06bdde6c556b7775
        .quad   0xac1e1f9bfa659b67, 0x788c19adccd1dfab, 0x7f01a578345f0e5e, 0xecb17d43a4f8896b
        .quad   0x66a5f1aad92aaddb, 0xaab7bfc3e6fde26e, 0x5a407f84a5e0fff3, 0x9fc2896e47c764ed
        .quad   0x6c015448b00b2bea, 0x1c231bab5f995b2f, 0x16f370a5d167c638, 0xff20bb19e8120aa0
        .quad   0x496d32a25bd4d0ad, 0xf698c8c2930d78cc, 0x6fbde7b832233037, 0xa103b0a58940c221
        .quad   0x9f6ebb8da395963d, 0xeb5ea5bc14c9184b, 0xa7545f67263494a9, 0xcc60d179d1f76c64
        .quad   0x22a00447abaa47c7, 0xe95ef416df199d5d, 0x03cff6ec976f23fe, 0x59e330b27ee9dd11
        .quad   0x0943b1d75182685f, 0x1651ff2034e189cb, 0x0203e0711702c925, 0xe83723f34b8009fa
        .quad   0x05f1e64618cda2c7, 0x396ea614be1ddb8f, 0x9cc7891d742e5d49, 0x686f78a0bbcec105
        .quad   0x79506b5426368080, 0x0d6e8ddd9ca5bab3, 0x6e54380b192ff947, 0xce16d4291af5fe65
        .quad   0xc4e62e8e5b5e72b0, 0x0d72745f9412f0f4, 0x76bb23fad9c797f8, 0xff96efe0ff642528
        .quad   0x325ce8abf270cef6, 0x5c90e76c2307049d, 0xe9dcd51ae2d3303e, 0xa8776c22b5407325
        .quad   0x711db329a82cb3cc, 0xff598df401ede7a5, 0xee69d432f537d903, 0xf9fe66194d2d4aa1
        .quad   0x7849f24e84dcdd47, 0x2415123471242a4f, 0xda2bd74b843c2fe3, 0x89642b9d62195da1
        .quad   0x0448aad2949bcf4a, 0xb88a181e8ee362fa, 0xbb5f26ddce9db9f3, 0x17a83915cf4adef7
        .quad   0x50632bc4d7d45ccf, 0x26df75d8d83c3315, 0x9ba415c407066b5e, 0xa079668e418b53ae
        .quad   0x049b91047d29e1ef, 0x32dbe84cced4c7e7, 0x182e5727fa29a2b1, 0x0dc8806a2f4238fb
        .quad   0x9be2ad850e42e1f6, 0x74cf8d0d6e3ac933, 0x0236ae9f42a8b0a6, 0xe071ccc8c31d9e52
        .quad   0x47cca555ecf599e3, 0x62059b9fe5584e31, 0x2bd05b2b3eeb401d, 0x33c4d2967f9b7cbc
        .quad   0x648b9d8af5d2e0c2, 0x0efef999c3ef7f6a, 0x14d7b1965fed677e, 0x4c6c146827c28256
        .quad   0x84f108c974534871, 0x0b2e3acd968045ee, 0x244227ed0cde40a9, 0x7c52d3b879973a7b
        .quad   0x7b84cd187d9cd698, 0xb16cf034fae37b01, 0xe59e8ae6e9485485, 0x7b571c475f4e8dd2
        .quad   0x530a32e0f1fb4a2c, 0x23ede181eb264e53, 0x86908cdb98df89a0, 0x069c1048859acc4d
        .quad   0x3bbf3e2f9986a635, 0xc22189d0ee26eff8, 0x353242b063849a2a, 0xfd86a822f3e37ab7
        .quad   0x4db46a8f1673d8eb, 0xf8bace65391b0880, 0xef978cc4056870c8, 0x0e7e509269974775
        .quad   0xcd2019bae934a267, 0xbb361326a2e8edac, 0x763c10e921acbe44, 0x18deaf72e4c4583a
        .quad   0x6470c95221fdd4fc, 0xb1bc750c43238f2c, 0x90557b4f4d74d123, 0x56bd8e6442068c3f
        .quad   0x654f2d886df0dbc0, 0xa29887612ebbf554, 0x9c9d379a1358b7bb, 0x4ce6cdddd974b4b0
        .quad   0x73fedc2feafc7e17, 0xba6f1e64105d4fc9, 0x49d3f10dfe57aa6f, 0x1a23b1fb2adb5360
        .quad   0xf99b7efc699a603f, 0xcea5c59e56f5a379, 0x0320fa7fee408b8a, 0x31ce0858b7af07e4
        .quad   0xf53240c1ceadf8f5, 0xeba67828e0c85c6b, 0xea8b572e772e2089, 0x8b64c7efb52bb52d
        .quad   0xe20ae2ec7e07f4a0, 0x9ae6f01b87efed3c, 0x4ee5ca652e550425, 0xb8e5934cb240278c
        .quad   0x6de5783a032acafe, 0x096ed36056964a24, 0x54f61e9b11f1660e, 0x1eca7871ad6f1e1f
        .quad   0x0e47f0e4acf26fc7, 0x2fa5babb6d37e1a1, 0x0b2a2eefe85abfc1, 0x931eaebf278c55e2
        .quad   0x2da4f61ed01891b5, 0x8410cc46487d439c, 0x02bdd520381c1639, 0x0aecc19481e922e1
        .quad   0x88a45cc009fe3e50, 0xf59dc9e31630c7fb, 0xeae247ca95cf37a0, 0x3808aa4dbac8622a
        .quad   0x324a609dd0ae2e27, 0xc89e0b00af1f47ba, 0xc24d3e30f6eaba39, 0x8b7a912819058c8e
        .quad   0xe03d1d4fb7e473a5, 0x873a022404fc2af6, 0x76a84415b034fd32, 0xed8abd8f766ac33a
        .quad   0x2a84d177e7d21d64, 0x00c5957d40efcf64, 0x035a93b08f240817, 0xf7342682b33ec59a
        .quad   0x09f5fef10d62f78a, 0xc36f6bbb0f31edc1, 0x42f4854d5eca47b7, 0xf6dddbde30d69158
        .quad   0x1fbe5a4d2598ed7c, 0xc6ba9e8a8e317672, 0x9a1524c17ffcb3dc, 0xb3544cb0b726e718
        .quad   0x562cf94bccbb6451, 0x76f89a125046e9f5, 0x8ea0e490bec1fea3, 0x30814d17135a0ba6
        .quad   0x1a47ead1869b8356, 0x79c36140a555cf5a, 0xda290dd3d25d6477, 0xf44aaccaebe2a4dd
        .quad   0xd5ca2b2b7adb01d0, 0x596bf241b580af7a, 0x9f1734e034b318f0, 0x743af3ed338e5c46
        .quad   0x98a3aa3887df23b2, 0xf9f75718dbab230d, 0x234ecbe69efb416b, 0x40d20866cb34e635
        .quad   0x2156d82eb40cb316, 0x012f5c6e6d3a4ce1, 0x9a1c527cf91a55d4, 0x0e6382214bd118d2
        .quad   0x234eeeb246d19850, 0xb4a7fc45c019cdc8, 0x1da718a484a453bf, 0x5a072f7bb239168c
        .quad   0x0bd50745f965156d, 0xccc2a9eaa69c4b6b, 0x08483a1808b4aef4, 0xb245989e80272f9f
        .quad   0x0f26509d433de23e, 0xcef53f65e3b7ada4, 0x59c149afc7547595, 0xf3c7ba595c5d2ddc
        .quad   0x5619db75260948a9, 0x40b9fcfb07e162bb, 0x1e1efe229d7821d4, 0x8ba2d57309e8c42f
        .quad   0x065847e7af390d82, 0x8a6ac421a15eed05, 0x0b828ef58770aa96, 0xa7ce2bfe27772b8b
        .quad   0x555821f2aab2674e, 0x27e92f4ec5ba1473, 0xea4e57ece0e3a4ef, 0xac9db51216a7ea84
        .quad   0x16856584c0e8d91f, 0xacd80cf6d9eefd3f, 0x73551531ee25095c, 0xa28314b03780a904
        .quad   0x3dfdb4fdda8d1f49, 0x9a61bcd5e601b280, 0x335f281c2bc65ee7, 0x2b4c59b38270aa51
        .quad   0xa63833f11da8e2bf, 0xf9c4ff32a6855d40, 0xf5efab3d6e5f9f66, 0x098b786f5e8c5e7c
        .quad   0x00a6dc8e7404e3ed, 0xb1edae6277157fab, 0xa709b8914e26b97e, 0xecea904ef1b8d0ef
        .quad   0x291fbc5d1cedc5a5, 0x02bceb3634b78126, 0x513b7a208812083f, 0xb23494e0bf19aac5
        .quad   0x2fb54bc105bc6db6, 0x10883ee35874906b, 0xe0ce77d438205813, 0x4dd8e88fd04ea8a4
        .quad   0x8334e1ebb99984ee, 0x86cb8ce4d904744d, 0x25ec6ccb3473cf28, 0x4fcb1b7137ce14cf
        .quad   0x7c3c930fef632bd2, 0x51a7001ebc2bbfef, 0xe65c1674129a7d06, 0xe7a452abed5709bc
        .quad   0x21fd1d0e75045b87, 0x1b48b9cdd278a74c, 0x4a8c0fd69a3e7f75, 0x913942448ff4fdee
        .quad   0xb25608020a4493b9, 0x66e67531201aebe2, 0xb03e90233fc561ae, 0xba95dc26a41cdabc
        .quad   0xac8ba6c85cc4e28f, 0xa6efe352f092a6bf, 0x7fa73a2859297169, 0xe244f777c1468872
        .quad   0x1d32af9fd792a36d, 0xa405314bf34ea682, 0x9601c965cf6af6dc, 0x08383feb7e2f603d
        .quad   0x30eeb31c21b86cba, 0xd68651b5eec4d6b8, 0xac93b97344c2e174, 0x1a6809f31d1331e9
        .quad   0x72e7663cc0a821ce, 0x2ea70d98b76d3b69, 0x13bed000b086cb99, 0x8db94c42f3c3ee69
        .quad   0x95590ec4838b05cc, 0xc9cf8809be3e7fdc, 0x461e18977e5cbda5, 0xb2e9eb204dca5994
        .quad   0xbe8cfe1a194a3a86, 0x05390b9712d3d16b, 0x482a7c0267b67cfd, 0xca8f652f74840762
        .quad   0x141c3801dad58f36, 0xe5169e50f18a9585, 0xe9fd60b50ad3bc03, 0x74913f66026842d0
        .quad   0x6c6dd81060ae1a86, 0xe62ba9a9c48491b9, 0xe2ee282b4decb049, 0xe0d0a8fa115297af
        .quad   0x4a425c55bad7936f, 0x3a1c16c86338c9b8, 0x7017fa5999de04a0, 0xa7b9857318a75aa2
        .quad   0xcf4f89e9b7f31282, 0x03860c37225d8cef, 0x07788c9836c2f5ed, 0x88b00f1bc748ab03
        .quad   0xda92c1fac4c1f93d, 0x4ab8d68c236da93a, 0x894098d83b8a8ba9, 0x3045f2f724b0a0b7
        .quad   0xc02e5653a3cfb5d5, 0xfe62a0ba6b30a4f0, 0x782ff9bea083a76a, 0x71946ee10ce4b330
        .quad   0x7c81446dd7fb41d5, 0x5009de4bce9170dd, 0x7f3be759c57188df, 0x7937dedc9d1a1c00
        .quad   0x9406e09fa6465fb3, 0x5b0d0b3c6e3aa4e8, 0xce12aa63409cc24c, 0x68b823a740c4a46b
        .quad   0xb928f6c442e8a853, 0xd10e219062c70bde, 0xde21017c5922fd45, 0xfc2c1bf055874239
        .quad   0xcb92e71642327b6f, 0x03c64cd111041984, 0xdd67efa2ddad6254, 0x9ce154cbb8de13b0
        .quad   0xc58773992eb4a522, 0xb2ae0d9eb5d16e3d, 0x4db2b0fd22f8de60, 0x06f8d31f3e6287f3
        .quad   0x338c476b2e2670fc, 0xc7d67ce622873bae, 0xf487e977a6b072e4, 0x135a2b2d0ba4baf0
        .quad   0x1efa727fac0dcda4, 0x3179bf65c936c9c4, 0xe7b9ffa2aaa13262, 0xff7eae8c327487dd
        .quad   0xcd22acbd4773da30, 0x146cbd7f160701c0, 0x37b29aba3daa3b65, 0xc15aefef592c128c
        .quad   0x7effc79927ebb300, 0x7676a52c938fd4ea, 0x69c7b8700d26b8ca, 0xc4e79d2806045eda
        .quad   0xd5f29b47c1c75a1e, 0xe26ba6af47977dae, 0x26b13b25b5fb66c7, 0xa4933c7612a5b69a
        .quad   0xefec5c437ada527d, 0x3d7128c88cbc81ef, 0xb0e2a58a4f65fc91, 0x56e8a1069d3f6234
        .quad   0x66048e0d518504a2, 0xad06feb6b6f0f287, 0xa2c6b5e3f60c7e92, 0xb23cae13797667d2
        .quad   0x515b5debb0b0bdf7, 0xda09d21a51255310, 0x7f1001884e6ce048, 0x76fe3c71ffd5bdb4
        .quad   0x946697e6ddcb40e4, 0x0ee67dfa0ef3b9e2, 0x3497d882c492cb86, 0xb437d87a06d3435d
        .quad   0x1fa8139a3eab0c7e, 0xb076b525b18fb170, 0xfa88b91c9b51e9a9, 0xcadac69e2eac3ba7
        .quad   0x92f22aa708d59fa6, 0xb8d3b53e200fa465, 0xf103c8975f34cead, 0x37425ac226180411
        .quad   0x882d7f38058a553e, 0x320088fa000107f3, 0x94b26e1fd6a87f87, 0x3e529255f9f1310b
        .quad   0xf94c90193d4a4111, 0x9396db05d0c40780, 0x21134817409d670d, 0x21c8811b8d854102
        .quad   0xf8d97d42c44bb9f9, 0x48dab01a78c027d2, 0x4d40dfc46f3cab6f, 0xf42203d3e1839f26
        .quad   0x6bba359d51ca1a51, 0x8a3f1b041bc2f146, 0x15ad2c7a723f4762, 0x68f4c7163b1e7c39
        .quad   0x91f74528311a1ad0, 0x99ccd15c731f7f08, 0xc9ddf744e7f0d840, 0xb05d72ff6a11e53a
        .quad   0x17b39285e329d4c1, 0x5203f8fb856a9088, 0x282c5557779245f2, 0xdfe9e51a0090a0c4
        .quad   0x41da817ddbb0f5a8, 0xfe82ee505c1f500b, 0xc912048d2a16fc47, 0xef90ba0e5dec8937
        .quad   0xaaeb73d5616a032f, 0x84fd7d04897eca33, 0x1ea3a7e1f6d4cbcf, 0xb33996889aae7a45
        .quad   0xa6c665c86e23961f, 0xe5e122ee8575fae0, 0x0c7bc9446ff1063a, 0xd1f10e95d7843d71
        .quad   0xd1ce1be1521c1467, 0x635ce9248f49f9ab, 0xb8976230428869e6, 0x2c1e8ddffefd8c9a
        .quad   0xe840470a50d9574b, 0x17782fb899f6e9ef, 0x4b8bc03f9862f3de, 0xa71a73315b5d33c7
        .quad   0x823515bdd8a5db2e, 0x3c8087de896811f1, 0xa169a067573d2a23, 0xb6ffd3ca0db5b0d7
        .quad   0x83ccc94e4c8b00b7, 0x68f7debce6260cc8, 0x06adc9296c4fc93f, 0xb0f51fcf3f9e499d
        .quad   0x66294867e100d96d, 0xd0afd9c267862464, 0x4ef2f18eb4a138e7, 0xcb45c57b33f4c181
        .quad   0xedeeb66b1093da0e, 0x2a3f05da3996eccf, 0xa82798fc4917bb86, 0xd46a3cdcb561c757
        .quad   0x20ddf00504edc43b, 0xd6103d728e86be00, 0x208e891406f55983, 0x3f67f4c0f7dc9b00
        .quad   0x03b32143c1e5a2d6, 0x8e6ab3a0f1fc34c7, 0x9532912c52c2451b, 0x872508cdbdb0d269
        .quad   0xdcebc2973d6e3ad3, 0x5d5c027b189d45d3, 0x9556c7cdba5a1780, 0x86b0d01e0711e521
        .quad   0xf69198ba40f29ef9, 0x134076a4b9368ff9, 0x087ee909f0f3ce93, 0x297a5e8b9a4df628
        .quad   0xf6fb7532534f8dd8, 0x2e65742fd583565f, 0xef5aabda5b3565a1, 0x0da08e6176706fbe
        .quad   0x53d338e261ba6b9c, 0x03aa29007c538a73, 0x506df523be1f1138, 0xe2aa96b0a51a6174
        .quad   0xcf4e9d033644a817, 0xe7b0affbdd35f81a, 0xf35deeed38b5a81c, 0x59866e828d53d8b2
        .quad   0x4c35ecb5801201e7, 0x4f522d72836b62ea, 0x0b1b34f031e9eebc, 0xa6897502f46941a5
        .quad   0xb73ccfb940bf888c, 0x0f2c7e687589fdef, 0x1a635962b53e3147, 0x16f6d102521ece92
        .quad   0x73b67656dca1da59, 0x297a9ac7674f32a6, 0xc9817be5ae410b88, 0x17fdaa1ec04e37de
        .quad   0x8136a487b5401597, 0x91010f2b18980218, 0x0a22708076c59c44, 0xfbf2818006c62e43
        .quad   0x5ff6803a1736c27f, 0x7fb6f108ae74d0fb, 0xbd4fee64f32f78e8, 0xb83f43e3a1e264d9
        .quad   0x3d376fcbd4e0fd61, 0x761cd344374f298e, 0x86f0e6468742eaf3, 0x65e90111003e5acc
        .quad   0x136ec562bac35e3b, 0x0f5be41a33700289, 0x85ea76c17293ee75, 0xf3c03680a2428205
        .quad   0xac1a39c15b9b4217, 0x9c840e5aba5568dd, 0x471073988a237d66, 0xa357467fff4c39a6
        .quad   0x941b8d1cf8c63962, 0x4dd1d9965de58ffc, 0xa2cdcbce46571d8c, 0x3092a9868f7c7dfe
        .quad   0x409258c216b2865f, 0xae2eefd31c43e064, 0xeb89cc147fb6df6d, 0x18f4a06e39fe8c44
        .quad   0x4a6fcfe8055a953b, 0x62e06373e3719807, 0x2a3ced0156d02e51, 0xb2e5a6c20abbcd60
        .quad   0x0768869c1eaebed7, 0x361ac8109d630a49, 0x7040ebcf0c3768a1, 0x04bfb231967c6a5c
        .quad   0x7e191d59c8c8054a, 0x104437290a9e3b8c, 0x64a0f461796233b7, 0xbbc79b82668d6c9b
        .quad   0x787bb996db109159, 0x8db102935561dadf, 0x496e403594bf9985, 0xca5e539df86dd07c
        .quad   0x8ac3935290230484, 0xc35b3621f25bc589, 0x43dd2a4e413054f9, 0x5963611c16d943a1
        .quad   0xd639e1aa5d82753b, 0xbb1a57b44ddf7bb1, 0xcc99ae5f29d0bb87, 0x904955b75370a448
        .quad   0xbfa9face54557c1f, 0x872dd89597491d1b, 0xb1f989fd85b31cea, 0x7cca3c9965552879
        .quad   0x1b3a736dca909cff, 0x97b04b339bf262d4, 0xccbc15caca0f1e5e, 0x472f0e0997eb822d
        .quad   0x05ba3bb51b47eb94, 0x3176d37a73d81359, 0x25f13df35d438836, 0xc4ac688f53895736
        .quad   0x5c6f2186dea57914, 0x222408434c4ace9e, 0xe7a361d0ed4582b8, 0x120566d5350b53eb
        .quad   0xd3bf5de007cf565b, 0x7ec8d731a4d1b44b, 0xba28db0a0bd27da3, 0x9b71677e4caddcaa
        .quad   0xd4bcfd84f42892cd, 0xcbc5567ff5605885, 0xc74ae2ea53886748, 0xb25c08e42d84f196
        .quad   0x20944f1e8519aec4, 0xdde1c2018c4c48d1, 0x226071da403d2210, 0x64dd18c8c88e7542
        .quad   0x39b04c4ae7701d10, 0xcde5bab01c808f5a, 0xed982bd46cb2b013, 0x01666cee45cf832e
        .quad   0xa142f16578a7a573, 0x5ca5710328158a76, 0x4c88cb50414de8c7, 0x37b1d7c51c28a64e
        .quad   0x9991bb24773e36cf, 0x146670b5ecf5f214, 0x9a7d75dbb88f583b, 0x707e902c73f13c4f
        .quad   0x368691ffef69faa8, 0x118d47eafb99d530, 0xb5192ea6bd8b5c83, 0x34d8ac145dd6250b
        .quad   0xbc165ef51e819f7c, 0xfd290117a2a2615f, 0x0b028ef6ea970915, 0x891e0348b50faf7e
        .quad   0x85a96ac98c58db31, 0x2bacfa78d782c790, 0xaf2b7ef1e7cfc9e3, 0xfd436796cc373b43
        .quad   0x36195adfa410c55c, 0xfe179db8f6d9a9aa, 0x346ba7001d954320, 0x2da7a43f70959fd0
        .quad   0x33d578f84043af83, 0x360ca89c68d0f940, 0x25bd65288fdbc880, 0x4dcf53a5b671c7bb
        .quad   0xf23c6905e4bb5bb4, 0x8b9504aca4d55f6e, 0x0192ca426fbf311c, 0xf1d4bba3acdc0c49
        .quad   0x22c770606185ec48, 0xd83d0462aa608232, 0x50899e62f7186bce, 0x90fcc12096243dd2
        .quad   0x24bdf4243161079c, 0x18e1187cc989e980, 0x1831473ef8a27d79, 0x5e329267c6b76778
        .quad   0x526b20124265aebe, 0xc1ff48ac8f2a824b, 0x996e4162de52ac83, 0x25c0fbcb1b09e32a
        .quad   0xe73137fc2f22cd73, 0x38e6823beac2bc50, 0x580f8a03facd8152, 0x7f33f07044333639
        .quad   0x1379b9c19bfdc240, 0xfe46c7b97ee0500c, 0x426a498981a92b87, 0x6d0a3740e5a1dc6d
        .quad   0x5fe923e279feae7a, 0xaea1b707ccce8076, 0x256a0fc383cb3d78, 0xe8b65259b879f563
        .quad   0xf80744a66f547f64, 0x14e94b532054dd98, 0x6932115adf50cd52, 0x47a4a05d501adf5a
        .quad   0x625c0e6dc74a87e3, 0x8b7b8624ba8edbbd, 0xfd35b81d30014c53, 0xac8fabbe7a9a7385
        .quad   0x52b7ce497f533612, 0xc3055e5012c678af, 0xa2b1046001dec6e8, 0xbda267d9d3e01934
        .quad   0xeed4cb821479531d, 0x7e6bb0b01bd02240, 0x9772a5e84ce6549a, 0x420a62bef2121f7b
        .quad   0xe23bd9e3137262f2, 0xde7544ec685dacaa, 0x4d18efb1aea83a91, 0x1a89e6e4c1660f3f
        .quad   0xce26c64bdc2c37e7, 0x82df4d6a7c7e4e48, 0x3b0d450b61242e10, 0x1ec6bbeb17209bd0
        .quad   0x7150c2e875ecd1f2, 0x9aa081793f661579, 0x21fd19666037ad47, 0x1472737e3fd4774f
        .quad   0x5cf53500d494c1f8, 0x245880288289eac5, 0xde53060535a36f0b, 0x4ee0a42bc7f30bd0
        .quad   0x6e0252ad9e81c3fa, 0x2e47ffcc115bf6d6, 0x2314ec5cb88bd57b, 0x6c281a883ea25e2b
        .quad   0xf4d1831b3eae25e0, 0xfd216ba1d7a85d4b, 0xb87dcf4f5d84821d, 0x615bb28dc014852c
        .quad   0x666de1c1ad302e31, 0x12a9984405db2770, 0x4d482ba8475b7c03, 0xc551cc7f950b2898
        .quad   0x3269023bc8d29d06, 0xf98d0816f368edfc, 0x3996a3e4a09a06b2, 0xf3d8ded7428def13
        .quad   0x0d4f31cbc455bb4d, 0x83f922f6cc0df20c, 0x8b872256d4d025d1, 0xddc34e204c682979
        .quad   0xa55be5a25c5c85a7, 0x21e51bd540004072, 0xcf56232d339afb44, 0x50aa6b8947eae0be
        .quad   0x63e089324385491e, 0x170b884a9213fbde, 0x0155e68c192cc0c8, 0xf4b6d6098f37328a
        .quad   0xf9dbd7b7d977a033, 0x3949a3d05682c883, 0x41abfb86429fbc06, 0xc5752d30031a3839
        .quad   0xe2c26956d3edcbb5, 0x04f69f21078c5e2c, 0xbf1bd440190a21f6, 0xdf8061d568b359e9
        .quad   0xfdfcb46a300c74ef, 0xa60ed9d24fad0ea8, 0x2c4851c50dced17a, 0xa0e7ffd789227863
        .quad   0xd83efbe9d779f9f7, 0x1c4df10af3067945, 0xb6bad540302a0c37, 0x045d8410bed6a908
        .quad   0x7503719ce719690b, 0x77f4f595d06fb875, 0xee104b4c4d282c52, 0x82c6c3b6fa583057
        .quad   0xb099cf841cf32ffa, 0xda0ea4dced85c119, 0x7e7836f2d5312dfc, 0x79fb92a1f62f3e93
        .quad   0x5c9d0c472176f225, 0x210554e10bbd6652, 0x2d5a8dec5e8558a5, 0x5ec9b6defb9fa05a
        .quad   0xfbfb22090a72f52b, 0x59482dfa5b1ad11e, 0x6fd763363d2c79de, 0x4bc11497dc1683be
        .quad   0xd278d9122a0c7f0f, 0x5241daef0355d6dd, 0xdb0dba53335f0466, 0x1617d2ea90a17d35
        .quad   0xe0783ce3396c34cd, 0xe753c516e4828e3d, 0x4e1af03ffcedc93d, 0x0bbcd65b6ffee65c
        .quad   0xf566890a6544418a, 0xafca62abd34a5471, 0x8d1ccf27fd4ec732, 0x9a1f7c4df10da831
        .quad   0x1b33d33f73031ae3, 0x6a01e19fd1f91818, 0x83ab7b12cbf35dc2, 0x20087ad9c83bf57c
        .quad   0xbf95d73de7aee8e9, 0x6825cfbd601c31de, 0xac8ee34946c64338, 0xa42ee3ec46b9b2c0
        .quad   0xc279154ec397bee1, 0x32f7e05e29d0ddd7, 0x6a860744260e9ed4, 0x8579fc7a8745afe7
        .quad   0xfc48da9da80e6cdf, 0xeb100402198fbb38, 0xd8aef89477bd1359, 0x9b4709c4ddbde491
        .quad   0xe1f7c536e9c28ddd, 0xb6e1fa671aa4388e, 0xdb75e87d239fe2b8, 0xf007b71b73127cc4
        .quad   0x1fd3e79b1fcd4ba7, 0xf63d7a028619a042, 0x91473d918c180753, 0x7f0cb5f47eccf5a7
        .quad   0x9874ab8125243863, 0xc9e2e23dc0dfc07c, 0xf120f7f79ae5a807, 0xda500dd168757ca1
        .quad   0x8fdfa8e89a649c4e, 0x3063a867292b0de4, 0xffca0c6b6cb0349c, 0x44184278e804b5bd
        .quad   0x3ce7ed5a50b61804, 0x14e91bcc57584791, 0x8a023f293ca9392d, 0x15e4768e1b8d0a71
        .quad   0xc49a18b75fc6321e, 0xcad97aec2f1a1019, 0xc0bb3325ea2c53af, 0xa2341e7db9daf106
        .quad   0x8ee7435603456f54, 0x63e4c7e9f56683b9, 0x4bdddb6621ff6421, 0x9f29cb00468491f4
        .quad   0xc35bf6bf43c6eb8b, 0x1d85857d1bbfeed3, 0x0031626a76a1bd9b, 0xe9e13f703301937d
        .quad   0x0572d23afb744a67, 0xe3f8839a6a70f99d, 0x64a1b8a8f865120d, 0x554c374d4768acdf
        .quad   0x7e8737298158ab60, 0xacbdecc5c69f6e35, 0xaf9bdb806bdd8981, 0x2342ab87817e5036
        .quad   0x9521418cde131718, 0x6ef5ed4bc8eb07c4, 0xefbbe188ba362436, 0xd054691473d66bb7
        .quad   0xca33f6b6a233a9cc, 0x4bc258647a050b57, 0x47b65e63db5e1cef, 0xb0c28d89ae798f60
        .quad   0x401531a5bedefa3b, 0xd362cf4d33e76e9b, 0x30e9d39defe6071a, 0xa7223735bcf4bf0c
        .quad   0x1b2bb7522cb23492, 0x3a38f6416953588a, 0x1a692b100918eb7e, 0x03ecba5b45d192e2
        .quad   0xbdfafc15913d5466, 0x3013bff6feec582c, 0xef2d338c7065c01a, 0x0961ae4176bd04bd
        .quad   0xab09986b7d96bcd1, 0x37a937b4749f4bf4, 0x7bd9dac85ae49c7c, 0x68eb3171a20d8ecc
        .quad   0x5d3de05192bb27f1, 0xcb0e07e7c78ada14, 0xb04ea09a40516ff0, 0x1a705b6dc31d458b
        .quad   0x1b8fe59c6b73848a, 0x126af6dcba873563, 0xaa31c19fa604bd90, 0xc479591ccc6acb3c
        .quad   0xee095194aeec5c0e, 0x80198e5520365c86, 0xb4728a52ae67f46d, 0x17321e98d6942329
        .quad   0xba90e435f43b2329, 0xe62ce8ec86726685, 0x98ff5cf4e928a6c1, 0x33ac39df878a1a6f
        .quad   0x66603b6361f6f110, 0x06a74bb75e3e92c7, 0x501815f1e229a877, 0xb354dc3683c412e9
        .quad   0xc5e41dcbb5ca46d1, 0x561233af1f603d9b, 0xa6d0667fb4581f43, 0xb974eae3b3fe6d54
        .quad   0x249330ff027cd29d, 0x8ca178f071519b27, 0xa360c26b3e922321, 0x1d0f432cb2bca018
        .quad   0xbd5911c5c59d8557, 0x9b963d73a3fe2bde, 0x78bb7faea2702228, 0xf534919a2035b235
        .quad   0xf3c21e9ce8c2b280, 0x18ed874db4bce55a, 0x2c3ce01aa625c7c6, 0x19a41c78ba5bbfe2
        .quad   0x831207308dd1f04e, 0x355cdd258b35baa0, 0xf5a9205d008ece39, 0xaa05fca006d470e6
        .quad   0xd188e630eb8d82b2, 0xb1df1db1917618bc, 0x7a1ea106de0ef318, 0x51d148bfd6412af6
        .quad   0x5d7e066e43eb2cd1, 0x43e16e03c95fadfa, 0x1eef42f05f414044, 0x702cb87aa705ab70
        .quad   0xa7e5f34eb0ea621c, 0xa283b744f57c26d7, 0x0df5d78f4bf497d4, 0x74dcf5bd035159c5
        .quad   0x0deb81aaccd622d3, 0xdff515d99e98f2fe, 0xf1ef2a012845c3ba, 0x8fabf0b712f24caf
        .quad   0x3f2acb0785266bd8, 0x73257cb88238fa13, 0xacfb1bff96ba2bf7, 0x2dc20f2fa4f7e78c
        .quad   0xbb5335b18ef6ff67, 0xc0c5b9186f60389e, 0x2edb529a54a10211, 0x46fd955e0570ffeb
        .quad   0xe82972d27cf8120c, 0x5da4d52b9476f981, 0x958927c5579db0c2, 0x99b6d8404b86c1d0
        .quad   0x2f7c67a229404e30, 0xb2684dc944d785c4, 0x4d1913651841e06e, 0x9d474e7013d6ff80
        .quad   0x98a7113a620b9be7, 0xd5f5ce4b58f45d8f, 0x83c58e2501fc5c7e, 0xd2dfdb2a62855f6f
        .quad   0x34f9c23bbb6569c7, 0x89d3cdb8b95c9235, 0x45ada203eba3082f, 0x08c553d0678bb6e9
        .quad   0xbc21e6c74cde2e51, 0x1cae844fc9d98385, 0x6372e4ff5bf9e397, 0xaf78e24d3ad9bced
        .quad   0xc65f3f9f3804bad2, 0x877c5c9d08109dd1, 0xc80022da089f637c, 0x5d4d7eb16ab1eadf
        .quad   0xf42662364338b6c6, 0x9b0ed1b2100e3fc9, 0xa2b176a5a96d625c, 0x2b7487f90e9282b3
        .quad   0x32ce3998f9a7ef66, 0x08b43a14aa3dbffa, 0x7d9b243aed31b250, 0x529332ee591e3f41
        .quad   0xcd307beca00091b3, 0x240fef1a6cc5efb4, 0x9f994d766bb73e05, 0x736346b672f11b3b
        .quad   0x2e743f7b49469106, 0x2e6ee568678889af, 0x291861c0d95720da, 0xca97a91c26b032d8

// Block 1
        .quad   0x3e51a9759e9c97fa, 0xa13d6ba55c8a5842, 0xdec907567c839c6d, 0x76edfb4494416953
        .quad   0x3e4fc69c325421df, 0xc5a3fd358a8c7307, 0x742b4dd8e2e7fbfb, 0xbc6a89a58c3eaf72
        .quad   0x8eb7fa3a0a643763, 0x3c79b0e65a26b572, 0x2bf1f1d5f972766f, 0x9c57b474c2a7a45f
        .quad   0xbf78848e1ea946f3, 0xf33ddf9b1bc84f45, 0xb1ec2079159a224b, 0x57783e8b45ad7433
        .quad   0x627f8239ad33e124, 0xdc504e140455777f, 0x2e68cb8a6ac49a20, 0x89f52e52fe8a2955
        .quad   0x3223cdac7f4d1055, 0x427056a3e3a574ef, 0x7691536e24b9ecac, 0x3e2f5a864e199213
        .quad   0xab9ef246921cb7eb, 0x8b167b9d04894661, 0x3763138006a67ee8, 0xe58494f039c40ea5
        .quad   0xf975f37581a343fe, 0x512a0bc570f0b433, 0x9014cb529db2ce91, 0x461b3376638948ff
        .quad   0xc1bb67ecf0df5f04, 0x0d10bfb58781bf48, 0x1e7326f7e7d34fe8, 0x2d9a59bedf168530
        .quad   0x163c740f126dcdc7, 0x6f6643b1d6936c8d, 0xda3fbde1e66b971a, 0xc4260abd7ee2c308
        .quad   0x6241fdf0667b0cb5, 0xc7092de6335a43ab, 0x6f29e635811e5ffb, 0x3a9ca593f01adb8b
        .quad   0xb5b5f3a2f57ea5b5, 0x67cda2d65f88da1b, 0xcfe48dd68bc58ff1, 0x3aa8f1998833d414
        .quad   0xca97c467681cb83a, 0x29a7cf611af17162, 0x65b12fe8084cd12a, 0x2bae15cc9167da5d
        .quad   0xb091b7e7805333bc, 0xd13a59360afcbe9b, 0x687cb7a637be3019, 0x4961261ff7c1ab27
        .quad   0x76e30932e74a46be, 0x0e83958d4c9e6111, 0x94d10fd7beaf3bd6, 0x03416926d29ae15e
        .quad   0xfd6f3f93ca25c89f, 0x2c56b61837f0390d, 0xbd63fdc5afa43d92, 0x81d02e5e2afb802d
        .quad   0xa25c02306dfe7a87, 0xcbe7f90659b3867f, 0x274b229a7512ee43, 0x468866107bc49aff
        .quad   0x1d91da3260623f54, 0x95c61d381d023b50, 0x33a966f7a762a726, 0x4733f57daf2c1d22
        .quad   0xc2eb2c697d771fb0, 0x0250dd98c4542c6e, 0x61e8fd733929355c, 0x76bfe868bfffc803
        .quad   0x213da55b1f79248b, 0x5fc7de83ab12638f, 0xcc0defbb5392f118, 0x7a04a081ac9a8b1c
        .quad   0xe56728a32fb81052, 0xc6d0bdc0923c67b6, 0x3c6862cdce27a5e2, 0xd1f4cccecbc972cd
        .quad   0xb520a5e1b9548a73, 0x590f38a7e8631f86, 0x2effec50dbb895d7, 0xb081ed600afbee8c
        .quad   0xe8073cd563993371, 0x124eded4502dd2b9, 0x51dc7900c22f435d, 0xbbfb38920fda4a1c
        .quad   0x200e47ef4021ec80, 0xc94fc44ff7d9ace6, 0xc65dc6456c6059a8, 0x14117f828752fcd5
        .quad   0xc1d725cb0cf9b9b1, 0xd7ceadd7cc813668, 0xcee306b3f9070d29, 0xd1b93fdf3d1ce85b
        .quad   0x93801353ebc09287, 0xdc677b0c826edd8d, 0x874c1ecdde928fd8, 0x2d38c952681d4379
        .quad   0x3a7a014429041daa, 0x36977537493441e3, 0x17cf871597e4f606, 0x5cdc1b396b8b1d15
        .quad   0xc294f9b806f2db53, 0xda3c186795c3d07d, 0x183d58d65d912d3a, 0xa3476b1a1e6ea4ab
        .quad   0x5a1d6e3edbf876dd, 0xf9f7976c56a604b1, 0x23d98d3a1ba57234, 0xab67b0b8d3d30211
        .quad   0x2bce71bb92bc197f, 0x2c756ec356446eb2, 0x906e7066a201d265, 0x3ea1c578e8d8262f
        .quad   0x7bb30b6128374ce4, 0x78c409215b03fd96, 0x652c6ace2a53b389, 0x3191e56c4e38a807
        .quad   0x141ff17440d158c5, 0x029f9278a88c8aea, 0x34095bba251c6d2a, 0x8527d04f3fba28a9
        .quad   0xb4b3cab786d45efd, 0x29589572f5880775, 0xcc018d1bffdc5c77, 0x4be237530b33a9a2
        .quad   0xefc9418475b9cebc, 0xd0d99858c5caa941, 0x76be55005cc80382, 0x5694c3fc56c9a883
        .quad   0x336793440e03ca53, 0x36b3b1ea8e6f0931, 0xd83338412dd5d403, 0xf5be732b1a4f6da9
        .quad   0x12e63304e4302d73, 0x95b9b55fa045578a, 0x38e5857cbab4a42d, 0x9d680aadb3be8176
        .quad   0x9e71e95ff688e6ed, 0xfaecbbf666a60b47, 0xcf7df58578ef0238, 0x1e9944bfda83445f
        .quad   0xc3863801ac69cc8d, 0x5a8528440b89cc7f, 0x9340f24b45b4c874, 0x9379e158b096af9f
        .quad   0xd541dec0d054c166, 0xb54ced58af579df6, 0x28741838ab584d91, 0x1b92f9b5602055c5
        .quad   0xff7b504fdd0f2bd2, 0xab2339aad493be11, 0x4aa3b15274db0383, 0x5805f106fe9355e2
        .quad   0x56f5f4f06e240755, 0xb7b153d17660feec, 0x35b3777e9094fc0f, 0x9f25d98bd1d338c6
        .quad   0x8d092b6d9849f572, 0x06395d352165c565, 0x5d3e2f74d2fb0cbb, 0x1afc70994a25172f
        .quad   0x92e2edc0735668ec, 0xa35799623889570d, 0xfb956951d02a9397, 0x8a1ffd4b8295bd36
        .quad   0xed96424fe3db6509, 0x4bd32283ac1f0e6c, 0x0c110450ab038e65, 0xc1f3e869e69e9f4a
        .quad   0xc94adb2d6eea2a44, 0x0d093c9f767b8b1b, 0x1d9891846b2f3278, 0xa6eaa659de4c047a
        .quad   0xfcca86665e5c6530, 0xc0e8cee75ca9fa03, 0xd8338e390ccbe6be, 0x91d4e30f06d150ac
        .quad   0x3f0c2cde997e837f, 0xe261385e13dc8c7c, 0xfe003e3762fd4b78, 0xd18a82cbe58c8ae9
        .quad   0xb2c5cb271b7d8f5c, 0x3fd330448231e553, 0x3b33bea26d4ffa8d, 0x0c780bfc3a416e4b
        .quad   0x8152ece00df42e43, 0xde5bada6dd722154, 0x1fe4a5132104e177, 0x08f8f7997161d2ca
        .quad   0xaf313c822a695a18, 0x1b52ee2d65e75be8, 0x31e5cf0878db1c5a, 0xcf0f82330cd4c1b2
        .quad   0x00bc86a789d76f5b, 0xec79479a43b6ae95, 0x1c5b2e0b55f4859d, 0x00e85986bc11e6e1
        .quad   0x2f71155cee177229, 0x3ec46dd1b04bacb7, 0xab2319705d5366b0, 0x1c6aa2f7bb218eaa
        .quad   0xde96fc68f4f3a46a, 0x06c7ea5fc4ee24c9, 0xc783b1c0da920684, 0x761db537171c169c
        .quad   0x52d5596fe8fea7b7, 0x7089882be2289c17, 0x1eedd558538cf0e1, 0x380ff750b16260f3
        .quad   0xee9377837f2c0bc0, 0x0ebacf40cf8be3bd, 0xfe82ead5052dae8a, 0x217b1d9fb9864e1c
        .quad   0x8f74a4023d97f0b0, 0x9dffa4f06990d0d5, 0x316b1a88c656c2ec, 0xc959411fafbded82
        .quad   0x23f4714982f2d396, 0x83652925606bc0f3, 0x04928c62730dde1b, 0x92d3587be0a34453
        .quad   0x4779b1e44f975b24, 0x554e59cef3aef50f, 0xeb19e02948c4ad51, 0x55c84af721f655a8
        .quad   0xda42a5a4162c6fc1, 0xe4708b754c7d1fec, 0x11e0b6bcced660e1, 0xf887a2eb69deb4e5
        .quad   0x26e079773bb86129, 0xabf4b47e9039076e, 0x8d5261d1ca383eb8, 0xb3de46c1dff10c7e
        .quad   0x453afda7e2a229f7, 0xf87c1144aa9e8ccd, 0x6fd91b8c1d1e7d07, 0x772d794cbdb7b59f
        .quad   0x81b763d31c4ce95e, 0x5c635131f1fb7223, 0x0a55a7c444a3d9b0, 0x3be3b662838060ee
        .quad   0x2cab09d7a086abd2, 0xa5e1a9bf2a0a07dd, 0x555adf6b787dcfd6, 0x209d235b5051d3cf
        .quad   0x37ae75c3006f2f94, 0x6da0a9ab5efee588, 0x807ed0a467013638, 0x47ee2c6b7d4a1237
        .quad   0x9d7cc249e4bc8079, 0x2b5f1db89267491b, 0xbc1c62683f0fbe73, 0x6eed29c6c0836048
        .quad   0xe207922931e887d6, 0x632ffb36fe016140, 0x717dd6858d44ede5, 0x968f202b71004569
        .quad   0x14104ba746c68a63, 0x7754934cfcf9b902, 0xca09d7e4f2d56d24, 0x31e31e4f99947d78
        .quad   0xaddc2fc06f3a2b5a, 0xccea7858e1ab15a2, 0x3bf9dc4c3a2c808b, 0x08b3a419511e04b3
        .quad   0xeaae01fa8328f4f6, 0x134996bfb849d9b9, 0xa4a5d9e4a6dd3cde, 0x9265234ff45e9caa
        .quad   0x5a91eeabfdbc4a69, 0x79bf6852c24a543d, 0x867c10fea0e88cda, 0x068f8e7f7bc8adbb
        .quad   0xedc86192ea2f0593, 0x81c85c3c92c466d6, 0xe54d85c82948c84a, 0x10e6234f25aba6a0
        .quad   0xa7eb15866e5549ca, 0xe8f1f653a79ce909, 0xd27794c954bca6e6, 0x49def7993d3a4b4c
        .quad   0xf08167b89580597f, 0x62cb3cf318c85005, 0x91b588118abfc2a8, 0xf19870340ed6c990
        .quad   0xdef0d2d03f85c851, 0x354a463a4bc97851, 0xe4b871fa721c3a99, 0x847856e91af30efc
        .quad   0x9629c716871cd004, 0x31db40e0f5e75cd3, 0x5f05747b1aa932a4, 0xaedf215d535fb4da
        .quad   0xe58805bfb0cb8e45, 0x17e177d1f8d0ee91, 0xbf3668a5fa879ab7, 0x51dcc90381b81052
        .quad   0x63a1a33843c027c8, 0x8353f96a62282a1e, 0xea25fe18fb3783a5, 0xa610d600726bff16
        .quad   0xdf2bc907d7feab3b, 0xdcf5a5cecdb14a75, 0x4dd2409223571302, 0x43a250e108b7a205
        .quad   0x53e75065360e9b89, 0xa50eca0d3a67db4d, 0xf9b5b079bfbac0bf, 0xf6f18eb0497aef07
        .quad   0xcc5f7b9024399bd6, 0x27941da8bd52fd7d, 0xe7d6354637e8c76f, 0x3f622fba138eccc0
        .quad   0x228a37c498e9e256, 0x88236e9363f74484, 0xe80b5cb1e69bf190, 0xb1560650bae1a6d9
        .quad   0xa6c6d370a88b1efe, 0x7025529cd74c025d, 0x612556f61f59355c, 0x0c97135636d69941
        .quad   0xad35fe80105e6c18, 0x67573398a2fdf111, 0x6d5814a5daa2a390, 0x9dd9720791327509
        .quad   0xd1dfcaee3f88381f, 0x70fea8510d4b8b55, 0x6c32296419e1f52b, 0x1ff3f676cb422465
        .quad   0xf75926c47ba55d70, 0x826ed0540949039d, 0xcb1835fc4befc579, 0xfc9f40f8e19dd2b4
        .quad   0x1bd3d4bf7499ffd6, 0xee15eb6f121a8f65, 0xe0a3fb5582be83cd, 0x339f5e20e91cb5f3
        .quad   0xc9617e9caa5b8c1e, 0x26fcc93d27de1d55, 0xc39c4981a4328446, 0x51e0481696fd8181
        .quad   0x9ce270ef6d4dd253, 0x120c9dd48fc3e628, 0x692f2f300030d03b, 0xf4ef9db439db2cb2
        .quad   0xeadaf7d1647a381f, 0x9a50575b521327c6, 0xd1bc92a990dc7855, 0xdba156f550052699
        .quad   0xee9741d66fd3fc28, 0xc4791238cdd16f77, 0x92aea45aeedf9e18, 0x84b7deb4f9ae46d6
        .quad   0xed753d7852948a19, 0xf1ef5c14311db4cf, 0xf501a5a1e67b6182, 0xc5192533e97eaa9f
        .quad   0xbd5c183e45827221, 0xbd571d4539fee75c, 0x6700910db73295cf, 0x0fbe9d440437ea32
        .quad   0xfa42dad0b86fa344, 0x77007c2b89e48aaf, 0x6a84ff2e165729f5, 0x935a08dbba7b1e15
        .quad   0x171e86fcf8119f5c, 0x82032dff465619bf, 0xe59a44c99b983375, 0xd9825602050f1227
        .quad   0x1ea54026cf35ff14, 0x022c7daab79a733d, 0x0701faf72e7daa3d, 0xfd7a7b70701b4c0b
        .quad   0xdf4bdadbdc74babe, 0x1c058e6aab431ec7, 0x102653387b80e06c, 0x343e35b35af6046b
        .quad   0x4758fc01f2a3cb62, 0x13e545185c3c25d4, 0xac7ca126f2cf8df1, 0x4424f611bf8f5c87
        .quad   0x369810505bd50b01, 0x8d1a45fa27070ffb, 0x65ab067456d79c2d, 0xb1c29d4324e8851c
        .quad   0x9d85b291a0d0b656, 0xbbe2438c3e6dfc8d, 0x7f237ea33e3e2938, 0x2cdb333441e2542d
        .quad   0xc22d4006e75c7677, 0x00908171cb2b3735, 0x38e708bfb873cdea, 0xc02bc579a196a5d7
        .quad   0xe2deceb843d8cb02, 0x5c2266921c8c030e, 0xdca6bb6966f65987, 0xdc0059374929fd02
        .quad   0xe3c509f5c984444c, 0x165ba03ef818fc8b, 0x2c6bbe6a44c433c3, 0xa76351e3c1c749d0
        .quad   0x92d6b0ef7e51695b, 0xe24efcc190e99bb8, 0xb5a7568382cf3d6f, 0xbd6003763ce22406
        .quad   0x61265b8e27166782, 0x91662014a42a2ee4, 0xeb1d8135a6a4abf6, 0x2e66a56c12a1795c
        .quad   0xaea241b252854683, 0x76b88aa95d3fb0fc, 0x8387ff189af66e7d, 0xcfaa8106e0b57301
        .quad   0x7448d0850cf0e6ad, 0xf5885274632dc266, 0x7d23ba46ccc5e6aa, 0xe57c02e9ea397168
        .quad   0xb20c7c4ec9ee0445, 0x4caa935569cc8dbb, 0x9e8410d746e49a8e, 0x4e71e98cb7ded9eb
        .quad   0xa8ea8c9fa04f979e, 0xf8d5008c5e79eef7, 0x2a0794d7bd6976e7, 0x803f0bb9c1a0f0b0
        .quad   0xcdca16c3d2bfb0f3, 0xc3b9ed91987671f9, 0xd3d0b8644c7d9c08, 0xd179499fd9c55ae0
        .quad   0x19f419a1e9f929ab, 0x755d2f291913731c, 0xf14df4b173ba87e0, 0xf6af0f94b0c7235e
        .quad   0xfbdebc138375407f, 0x1cf77715c54bdba9, 0x34046210162dea50, 0xb295e3d419bb63ec
        .quad   0x40b72397ac4fe2c9, 0x4972f42691f6c1c7, 0x2a7b0629194975a1, 0xc0566a1a1fcca7dc
        .quad   0x9ec24eef2ca571f2, 0x29ea8e74379cfa0b, 0x95326fd703675a92, 0x5badd0c556d90022
        .quad   0xc32d3ead5219937b, 0x9fb09088b23f7fcd, 0xa09194639d7deacd, 0xb8a4fcd1dc4deca4
        .quad   0xc4aa8cdbe620fd36, 0x41cb2eff477d7d50, 0x29490c3d26cb7bf3, 0x68965126103abd34
        .quad   0xa1deb176ee7a4d10, 0x500ba3f0b744bc01, 0x92563691ba4bdd70, 0x9a4be8e3b69e3072
        .quad   0xb292d401f1481ad3, 0xd9f92c20478ed50f, 0x3eba50168294acb4, 0x8d060029540d1e6f
        .quad   0x8ffb1dd33d1da7d3, 0xb158def7ee99ecaf, 0x7bf4d5fb13c61920, 0x96b11c7ab4c83e98
        .quad   0xdd0d8d6ec522d395, 0x9e9484dfaabb94d6, 0xa685d825261d6e64, 0xc2d0b1c1c077819e
        .quad   0xd40d311ec21c67c1, 0x8bcb1a5a6f0dd38d, 0xfa0691c6ced6a998, 0xe34f93413de845d5
        .quad   0x4eb6cfdbd264b793, 0xf9658d8469b6efc8, 0x88ebbeb4d8d5dba6, 0xd591d26516f88d2c
        .quad   0x6d1315efe07b9eec, 0xcc1cfe65aaf623a6, 0xfb36a354d90be917, 0x9094b1d991618b42
        .quad   0x82f70ce84f90960f, 0x473bb7bb66f4bd0a, 0xb4ff97f57cada007, 0xe7a24b6cdc181484
        .quad   0x3c5eab3b635ad450, 0x759482f53331ed50, 0x843085695de3f872, 0xcb251cf328c65d4b
        .quad   0xc44cf5475a24951b, 0xba6697378c25ac18, 0x2fc2d3ed591a767e, 0x314300c9b9f09356
        .quad   0x99c59382524f4f60, 0x942b5125d557c93c, 0x1f640a002e9a5eed, 0x1ef1cb510544814e
        .quad   0x42c6639e4e279a46, 0x2c4b67589d3fa5c0, 0xe65034f90d17260f, 0x02247a6a8a3c4539
        .quad   0x9e0c32a69798fcbb, 0x57030c256e1ce6d5, 0x24dbd84893d9b786, 0xd081cd79ee986d05
        .quad   0x220c254eb3fb9627, 0xe449e326cf8b57b7, 0x1bc2771e2fd090c0, 0xc654feb6d50b4ddc
        .quad   0x2e307ee67fa46ac3, 0x366761c9dfbb93f0, 0xff03a6758da7d292, 0x30d5728b37926861
        .quad   0xcce6a153ff210950, 0x93d6712f2476d2b8, 0x1f940ebec68f90e4, 0xc174d4c3baf6eab2
        .quad   0xcca10aae83b4ca8d, 0xe0f9bf218e355dc6, 0x37ca4e7091357093, 0x64c47a4175518a42
        .quad   0xb38b8e52bbfc26be, 0xf1554358f661290a, 0x52928a421b6df46a, 0x71c8bed80d2f6998
        .quad   0xdce0da6153525076, 0xc8993583f95aebec, 0xf7941e34b6594745, 0xfcb2a0117eb5463e
        .quad   0x7d610f334f10bcc9, 0x9cca79f85333f263, 0x081763af55ae4d62, 0xbd07ecaa0254af9d
        .quad   0x066aeb62fdcad776, 0xabc5304c76b0d922, 0x65268145e5c9c4c5, 0x7c1934eb7c0ffeb4
        .quad   0x640948bddfa05754, 0x38d18712061239c8, 0x7c78c275e10d47c3, 0x2bb0aa585f990d1a
        .quad   0xc3eb8181f34bd9a7, 0xa76bf020868a5c4c, 0xc26807e421dd9658, 0x3a97e0dea8d929c2
        .quad   0xca2f86671677f45c, 0x3eccbaf094422d0f, 0xd69955c95fe45ab0, 0xf05b0e1c5450ebf5
        .quad   0x8c6d79f93b2b649e, 0x90eb89646d0b723c, 0x8f788557e954cba6, 0x485599e7fac7dc08
        .quad   0xd9b7f8bf52d8d86c, 0x8a393193d98e517f, 0x4bd3e12c77dda61b, 0xf7072d68eb66fbff
        .quad   0xdd187cdbfc8d4b02, 0x35555e46724bce6d, 0x3cba438566fcd2cf, 0x7bc40b9941e359ff
        .quad   0x154461f67baebb39, 0xe1e35c1a57c908d3, 0xb3773f56d427a6a1, 0x3781913f683d3a1c
        .quad   0xdbecff46f2972f72, 0x97ade641075b07b0, 0x2b149fb294e20b9e, 0xc9c4af76e46d6765
        .quad   0xb18d99c5eb4caa15, 0x6edcfd74c1c1d61f, 0x1e53087ed90e9019, 0x218a1547565506ab
        .quad   0xc202d2b0b926fcb4, 0xd1164868c9a4589f, 0xed9f1b5dbea4b39b, 0x9e2e0669b4f3364b
        .quad   0x6fecf7fa44059fff, 0x336c66bb4cf04997, 0x7de1487daa15b078, 0xa85868d2412d10c6
        .quad   0xf0b67f7eee08aee1, 0x0f5a2e256786f842, 0x84546d994189fd9b, 0xb081d15202ea2909
        .quad   0x38767a2015afc40e, 0xb63dbb78fd899da4, 0xec59c7f036873bc6, 0x86e304e69f003209
        .quad   0x1e63746fc10ae008, 0x7b2cc138625a43ab, 0x8e1f81d8887d1aae, 0xb9b911e27a473499
        .quad   0x2e7767eb53dff53c, 0x0af95649ba639177, 0x685907fc4c9da155, 0x1e2ab8c255ecc0bc
        .quad   0xaf9d9ad1cc360e2c, 0xdc68a4a99ae7b361, 0xb3b1de19d2afe3c6, 0x86e42aeaff862ec6
        .quad   0x51b0720acda79daf, 0xcf750734dde74d66, 0x8ad83b8ea0459a85, 0x2553add1bd5fa74d
        .quad   0x9b2d4e83d3f88916, 0x1095921d5e55380c, 0x729808a5890a1b03, 0xd8994f63392b9cad
        .quad   0x1f5381b33896a389, 0x1a6c050077887df0, 0x7d67a767ba385f69, 0xc53793a13b289a5f
        .quad   0x7cb4d7bc944ce915, 0xd9b34a7513409dcd, 0x7f6c6eb43d186385, 0x23a689048dd8fc09
        .quad   0xd97db703118752ae, 0x0421275758ccb23b, 0x7c9f93ca7b1b160c, 0xfccd4185b6798fc7
        .quad   0xcbbd74d60339d564, 0x0f84c13da3113b63, 0xeb1a79a9d39e1c00, 0xc9d6f2ec95b74993
        .quad   0x9bcb60bddfc56f21, 0xf10b9ad658685bd2, 0xe0566bebe41f7d02, 0xcc063c8266f2b6a0
        .quad   0x1c82435f0d40a66e, 0xc7a2337ac41e2f8f, 0x81f0fd11c6302c7c, 0x01eccd6ab7b99d01
        .quad   0x1fed6d471c184351, 0xb0a67a8a9ba9073e, 0x286dc7b37f6663c2, 0xb09868418727c78c
        .quad   0x841c35f947fae470, 0xde2820d342807019, 0xb1d6bec45d639892, 0x38fb712761b00d64
        .quad   0xd890fda12d103e99, 0xf4d080e56d47fdcd, 0xeeff6130f30d3606, 0x74f834416d436647
        .quad   0xc02e433c87e47d70, 0x6817f6e9941f7b4a, 0x4ed8d795009f98e7, 0xb618a7e7f0aaf133
        .quad   0xa6dcce28591ff8ab, 0x5593af67345258f7, 0x8b618f684fdb7e02, 0x6a3dc2e6f5a26654
        .quad   0xb7449db1084f0062, 0xea0df2edf4258bab, 0xc81bdc9e4c4345be, 0xbf848682c11f1475
        .quad   0xfeca74286aa9ba7e, 0x89c6ab0b21c09148, 0x447610456e026077, 0xed2b321584defd62
        .quad   0x506f11275afdab08, 0x48377e002a5417d1, 0x70cdaa8de5562a30, 0x09dfe56719cad621
        .quad   0x8bdbf7220b0b6546, 0xde8380011cbc9eae, 0x3e9ab5b06c7d1159, 0x34342f29379bae28
        .quad   0x4e0d710a61f9e95a, 0x5d7e9cc38f43e8f5, 0xa00d1aad6dac4b10, 0x81ca49f24fc32a6a
        .quad   0x1a5b6434df8945eb, 0x29b2606ca3d5afbd, 0xcc42f97688394fe4, 0x973d200404ddfbf4
        .quad   0x8e87ff1f67227ed3, 0xd1c6b31561ac2cd5, 0xaac5be2354f58a11, 0x1c9ac46dee657369
        .quad   0x9c3f10cbefc9fb41, 0x51762bfa23e4191e, 0xe735e180a0482ce4, 0x339b00cbe83aa133
        .quad   0xca3560ad4f82f5bc, 0xf1b32700ed086883, 0x651f67d5d541094e, 0x7b5d85461ab8da1d
        .quad   0x9e58c0dc37334f87, 0xb1ce67f8680325e4, 0x70e78b1e2c8dd8e1, 0xac631c6025ec3fb0
        .quad   0xdae7dd6229d3bb4f, 0x803c4d0776f33732, 0x5565c1eea8907a03, 0x10ef654979a478d9
        .quad   0x73344dfef3458df8, 0x95cf4867628cdc66, 0x430ecfbe2764d087, 0x72c847f591cb1fcd
        .quad   0xf950c587ab082f3c, 0xddc324b900e1a8bc, 0x96e03701b526500a, 0xc18368d86f511a32
        .quad   0x6e6d8bf7d20a3df9, 0xcc81314f614382fb, 0x72ef8216779541d3, 0x2966c30e01c30dc2
        .quad   0x00fb01574602bb0f, 0x482af237c06c66ba, 0x7235ba5d0430501c, 0xd447511b5fb22448
        .quad   0x9c7aa5f0316964c1, 0xe01da364f7647626, 0x2c3af4b3f71ad93b, 0x34411a84d1ec92e7
        .quad   0x38e354e2e771f417, 0x4a903301eee66e03, 0x939a975e931585e3, 0x741f8f580b207221
        .quad   0x990cc38e1330e5f0, 0xc4f00a5c096623a8, 0x64666593238a7161, 0xa90a449942391ebc
        .quad   0xd1dfae4d4a33e805, 0x25f471ea4a1598a3, 0xaba0c96a43353d44, 0x323819158016da42
        .quad   0x37c9fb9074d7cf02, 0x28161ed2aed0fef1, 0xb66ee08883103065, 0xf70108efafdabf5d
        .quad   0xfcabed733cea8841, 0xf143ad084c8c5295, 0x18fe3f80026cbfdf, 0x3d305f2dfb29ae9b
        .quad   0x1ff959f52a9d67b0, 0xc6161e513d6e3180, 0x816515b4b4079aa9, 0xf2a50a68b90c3a8b
        .quad   0x95ba9afd5ddf83bb, 0xe3d997ab85877ad6, 0x736480227eda9d9d, 0x9f9cfacc5b21b55b
        .quad   0x696ddcc127fa219f, 0x259440b94184d81c, 0x7d0764085dba9dbf, 0x3159f43c746150a1
        .quad   0x3a4b8a4dd3496cee, 0xcc2c32219c1f8690, 0xf15a99ad5a38bff1, 0xee509b461f489dc0
        .quad   0x5d4b88a8525e8624, 0xf28d781c147ada60, 0x2273748d5ee68d84, 0x17dec091e6950fb1
        .quad   0xbd39889f82094955, 0x1d51d8c1eae6c75e, 0x086231836682b941, 0x881f35a31485c48b
        .quad   0x1f991f393bd02c89, 0x98f1ec3f57bdc041, 0x07f96a639f794cc2, 0xd088d0c37c946b86
        .quad   0xf0cc8631494de69e, 0x2e7380829ef3cda8, 0xd2750edbe6735918, 0xbace85f0c635dd2f
        .quad   0x59dd5c1b30a2ed57, 0x45f28ce35e53aaeb, 0xf7034e5e4f304225, 0x4da7203447e8289a
        .quad   0x6c602a5688806b39, 0xb133baafcdf802d8, 0x03ae813446d9c281, 0x6de3212ecd69e1a9
        .quad   0x0124b64f400a90fb, 0xb02817191ae1a732, 0x169f71dc4c5731cc, 0x206c3ed47b935411
        .quad   0x918b2589e01841e4, 0x206e0b6c97717864, 0xa983fa0cf5906631, 0x021175279ebd0196
        .quad   0x6454004039d6bd50, 0x177b9dfcaedc36eb, 0x24b836fb4ead28da, 0xa14a5b3601480e51
        .quad   0x915b2c0095a18ae9, 0xa17e57f40fafdb0f, 0x499a83b792088827, 0x7333d94b22f18dc9
        .quad   0x29c3f9d14950ee57, 0x451d38db52d88804, 0xcc58a9a05277c9c2, 0x52a7952403db295f
        .quad   0xaece1a6dfff78093, 0x0f06e38e8f0f2df8, 0xd900ed166900ffcb, 0x31a787ec65d6b1e0
        .quad   0x05494c9e828a6cc1, 0xa01622b0b7883cd2, 0xd17fc24d4ddfc0f3, 0x46d0fb8324a3cce8
        .quad   0x4a0c9e97cdafe29b, 0x5e88f77838101669, 0x737755fac2c5628c, 0x0d120a66b43b041d
        .quad   0x0896a37db643e3eb, 0xf01003236051bc3a, 0x6708ccf3f7af22d2, 0x3ede58269c7dbc11
        .quad   0x64074b29bda8c50e, 0xdbcd6f158c0ec6a0, 0x6fde8a8ea3444ca4, 0x09055cd20871fe96
        .quad   0xf5ac9f14bb621cfa, 0x071e6b2b134b14cc, 0xda9889ca8df0fba2, 0xb2cccc4c50f995f1
        .quad   0xf8b11aa9c2f45963, 0xc720af2d5222ed70, 0xbc0fe338ebe34131, 0x4445e8011a55e0b9
        .quad   0x242687fa2dfd2326, 0x99a4de37cc447fba, 0x96b8d7af0394b775, 0x23800d8eff4df5b1
        .quad   0x3a9ee5b3f25257a2, 0xe5f69c6b1aa3dec7, 0xf7df53489ff22918, 0x4dedbb39c0cfcc2a
        .quad   0x7acbd1188c205cc4, 0x7f7052155078bbb5, 0xc1cd2bc7476774f7, 0xc3e872f1c3ab3131
        .quad   0xdf8cbb6adf78b4e5, 0x8b69299ddd9f1893, 0x06f8401182168926, 0x4ef88d3e1e8a9049
        .quad   0xb30b4325146e535f, 0xb193684e28a459c6, 0x12dfe771de6e3240, 0x8c06c894ae2163d2
        .quad   0xf1b89b584adedafe, 0xd4d271a872ffb03e, 0x914b07ea6931a127, 0x36d82e9c4d401e9b
        .quad   0xecca4391f2843774, 0x178346ff914b5ccf, 0x8ab7af55f5fe7f73, 0x418c7d873da20455
        .quad   0x58caa539ef8d5065, 0x261536f88f21f94b, 0x0b3c2387ff83d8dc, 0x53c3dad12a3872e7
        .quad   0x9f349965951f75ac, 0x657bb30899beba98, 0x7827e05105fae94d, 0x68253c84113ec261
        .quad   0x1ec9b7fb76c6c9c5, 0xee1bb46a9cbc9724, 0x664d26c983580aa9, 0x4f75e6770eebb8c5
        .quad   0xc718e0b157028b4b, 0x869aa54d82e1fc6c, 0x1daf43b3eccf0044, 0xa9f120bbb17a7996
        .quad   0x8dd4b3d0f7c3a22e, 0xb39c2f3858d974e6, 0xa49e8a00388bc336, 0x4996888c0ef55d20
        .quad   0x1bfccdbf14709279, 0xc2e81b0ec3e5fb87, 0xed38a312f16652ac, 0x1f68225671404f62
        .quad   0x867da0a9370df06a, 0x17353b27f0975cfb, 0x52566e8e6140cb5b, 0xa4b4414575e813b3
        .quad   0x20043a9b9709ea63, 0x3ea3cd4a7fbe026a, 0x18bc8c1c8126f4fe, 0x2cfd3f3a3c830ef9
        .quad   0x735945092219386a, 0x1423104bb20d0267, 0x9aedf01523f17c7f, 0xcbaabd6a5fe5e8a1
        .quad   0xdd2c360387c36e2a, 0x0e722ea951440ed4, 0x8008642c407536f9, 0xd947e346dc687938
        .quad   0x65179b1ce7234015, 0x904e374d6664389b, 0x55e559b345c4b2f8, 0x8dcc905eb723f65e
        .quad   0xe90ce3a6260d4fe6, 0x9de9358928edfd48, 0x32539d4f2ca51ec9, 0x675f0090dd3a40b8
        .quad   0x57dd87b099d24f2d, 0x85dcf72e1a178470, 0xea4e3c602a27c448, 0xe162799e2643ae0f
        .quad   0x0e6a571a93e60ffe, 0xde4e571aa656c9c3, 0xe932d39ba2a1ecf6, 0xff2857095ec5bede
        .quad   0x6d74524b496fe14d, 0xb8bda4775c0ecf9e, 0xaec2987faa415040, 0x04898964c4dcabc9
        .quad   0x9d2b3fee7055fa28, 0x17b8a63f9162c1c9, 0x0a7bee9c294c8a59, 0xb55d8035e3c36d93
        .quad   0x0b4af0132ecf3936, 0xc3713426142e6f6d, 0x034b21d54f67edef, 0xd0dae6d7820a5f49
        .quad   0x7ab8267471539daf, 0x7c1ac99de2dc8600, 0xdf9dc0dfc1416a42, 0xe99cfef55b250a40
        .quad   0x382a358040cce97a, 0x2733a0993b815d0a, 0xe4c5a49ef587bdc8, 0x1ce305fdd2a4fa70
        .quad   0x6fa5234d2b70a184, 0x8d07f5d2e22235c7, 0x6d96f9ead0ae4292, 0xa398665181d3edcd
        .quad   0x80472afb709b5bd6, 0x821d090e53ca36a6, 0xd8304bfc2d359623, 0x50a20eb0ddd74e39
        .quad   0xfa88f532d18b17c3, 0xc6b8c5f753ce39c7, 0xd0b56ff425411701, 0x7478ff73b9a69638
        .quad   0x40e34e13ff7ad252, 0x828e05b774eaa74a, 0x9c1ce1fdddc89ad8, 0x0d736ecd821da71b
        .quad   0xf6e5ebd5439773c4, 0xe4877128c9795f09, 0xec6dd0648395ce10, 0x264489b19d3b7b1c
        .quad   0x78053f3b4c26d91d, 0x45fbd5e2d393f999, 0x503c422a897a16b1, 0xaad38cdedca0e496
        .quad   0x4ad2cc680bd6245d, 0x3172b2de07c40fd5, 0x1bf01aaa3d3b9526, 0x751ed3e85b6e9933
        .quad   0x5ca055a26ff6f83e, 0x129f0a36eadc908c, 0x539d485914638fdf, 0x49e6494de2dc76b9
        .quad   0x43782430a4d1f905, 0x532d10b8b53a2247, 0x353c4636586a5f6b, 0x0f2c1eb88c6c3b58
        .quad   0xf410e7b19993bfaa, 0x314fd909a6dfc496, 0x048c00c89cb8acf4, 0xe230345aba5f26b1
        .quad   0xcc28b91c633dc083, 0x92c5f0ddb813b2e4, 0xd4c5e1ea4a630a88, 0x4a758ba1efad4f92
        .quad   0xdfea9d989d77a15c, 0x71ef88b41ee5c5e4, 0x031a734249b665e5, 0xef869cde3267e053
        .quad   0xf11ffa41a881bfdb, 0x6d645d4e0e5a2d33, 0x09ada2be1b50923b, 0xf8793978cd7a855f
        .quad   0xda80f227c1c8945a, 0x3e7b111d42d93afa, 0x4d2d0b584e00b19d, 0xb879fc6b1f8a2fd4
        .quad   0x7e6587effece6de5, 0xd12df3ee1879f3f0, 0x4032090fe23e949b, 0x54e52ce997b38229
        .quad   0xcd5fc77280aa7513, 0x31199182ab3858fb, 0xe1893d39f61b3ae5, 0xb5a3841be43a6750
        .quad   0xa4c82ad0aae436df, 0xff58638b558f9fff, 0x4a69f5c91b5284b4, 0xed0f9a8eba60c698
        .quad   0x9fa1cc31743854eb, 0x36080f69fd49dc45, 0x5e226e49b17b2cce, 0xffc08dc27e3d2a1f
        .quad   0x8de775d11718f654, 0x2845f36ac93605d7, 0x256589f549eb1174, 0xc30518dcd9d6a7f7
        .quad   0xe252370a9e50cfa6, 0xe7452c31cbb143f3, 0xee722d4599aa4b93, 0xe6a63ec0cbc07ea0
        .quad   0x87108db5f8e6783d, 0x9ed7723e4ecd0c45, 0x334d69992219cd1d, 0xbcf3615e3708a189
        .quad   0xc5f4e2544a36a218, 0x5d1aa683e604850e, 0x6617d028b05d18f8, 0x1d382a01b32082c6
        .quad   0x1c26e286d86b3f73, 0xbcff5423b88e693a, 0x114077bf269af3c2, 0x7b9b55aab71bb96f
        .quad   0x2af509e208a8cd58, 0xddb4fb45dae517c9, 0x4c8492d25f069d6b, 0xba95e2fa5d186998
        .quad   0xe470fa70a42df051, 0xa31bd00b93708654, 0x14000e954a982074, 0xf1193c69a934c92c
        .quad   0x865832d1d4751713, 0x97a73c48e563ae8f, 0xd0a618a2b902f5ad, 0xd62c114bb949ef2b
        .quad   0xe050a0a8b666318f, 0x02b5e2c4cfe24fe3, 0x129b2a89d8c0df05, 0x907f1c257fc47096
        .quad   0xbd77964fab69ac9f, 0x0ca8553e54f9b774, 0x5aaafda3dd6f4790, 0x92ed8caac745ced2
        .quad   0x9541ffb3852ffd51, 0x02687bd2c68f0534, 0x2424c8f215519400, 0x62ff952fdd480782
        .quad   0x5e542227213bda4e, 0x15cb368ef180d4c9, 0x97d5a9623c044335, 0xbbfe7d0b6fbe2c76
        .quad   0x5a855d98da9d43de, 0xafdb4594daed73fd, 0x8591309068dd563c, 0x84906c6f57641a57
        .quad   0x63a50e9ff6aa2124, 0x813bdb91596c6a93, 0x680a126073acd9a3, 0xdaaeeaf6924b5cf8
        .quad   0xbe210a341275e814, 0x7e3c0da78355c4ea, 0x98cde64c2f8a4f11, 0x1cd8a3631bf8b9ae
        .quad   0x73b62ace38664401, 0x0de493afa85450d7, 0x4d3ddf4c201fa929, 0x9a2dd8a1ad3e3605
        .quad   0x9a504d8ccfaad357, 0xf274eeb248581ffc, 0x2a1e06de91c788db, 0x50f149d8ffe0b3e7
        .quad   0x47577f2bd127e958, 0x6bdb28743dd9cf58, 0xf7c5bb5078809ac5, 0xe6686783085cee3e
        .quad   0x739c7c2eb0cc4f09, 0x112a97ecbfbe3c2d, 0x3ec174f839f1eaf3, 0x36d7833ee1c0ba39
        .quad   0x4d5391a86bc99ca8, 0x0c10627646b09dfe, 0x06b210961fa42ae5, 0x8caed1e167294f31
        .quad   0x348e2fc251473e87, 0xfa50e111be560ac2, 0x6615ae13e15b2ffd, 0x8419f0bb623be173
        .quad   0x3014fe2bb0fdca9e, 0x34d786c1ca4f2141, 0x9b3343e9ef969318, 0x05b1f57478e6b6e5
        .quad   0x860832dcaf6b94a1, 0x7c0f171fcc160683, 0x06a6ec4a0b8185e4, 0xf4e62b1ae8645c57
        .quad   0xd8d4acc171f7b7b3, 0x47898b1c5f9c37ee, 0xb10af73d80e051a1, 0x4c9391cb849f16d5
        .quad   0x83f9fcfd40d7e8d8, 0xbef7b7f9360db96f, 0x78bc8deeee803d9e, 0x2012306f490353d4
        .quad   0x1cb683ab740d8ab6, 0x8713a6d2365cf3ac, 0x54e0ba133dbf0e33, 0x5998f0a72381989e
        .quad   0x70d4baefb453a945, 0x828643e416fc0776, 0x742fb6fe3f1bdf23, 0xd08d1d5d7e0ba8cb
        .quad   0x4c50f11dd68f7fbb, 0xe31e87774548533a, 0x3113dd737fbf4554, 0x49d6ab01eb4031f6
        .quad   0x0d15a0de89f59a55, 0x2d48ecb31b25ac61, 0x74408238e0edc9bb, 0x2377ab73c1f3be99
        .quad   0xe34ea71fa49fc99b, 0xe2ac6fe762c3748a, 0x6555d8b22ba30537, 0x4ade8a7accb6a13f
        .quad   0x95e5750bffe837a2, 0xc45632ddf96f7d42, 0x3ea62eac9a980577, 0xfb12edc7e4abbacd
        .quad   0xfb3cf9c6c406617a, 0x224d77d0747be7dc, 0x13625b214181c406, 0xfc8e8f891d8dd828
        .quad   0x171c67529c3594db, 0x0d41e36c3615f918, 0x11cc91b90dc8aa6d, 0xb35376af100a18cc
        .quad   0x5f45277d5fac1711, 0x7d1760a2d982d21b, 0x4a54c5711c10777d, 0x3c3f9a50896b215f
        .quad   0xf0cbc92ce381029e, 0x2b1b197d6c9961c1, 0x9cc62336abd52907, 0x184782696ed372bd
        .quad   0x414d07588946fdd5, 0x0c9210375c3fc200, 0xe3b746a5d7864112, 0xa8cebef0ec857dae
        .quad   0x4255e1ff2ebf82cc, 0x8d75f90fe2060508, 0x61678ee621f0ffe6, 0xc9e4b5cda8074e73
        .quad   0xad065468c56be8c6, 0x314d17122d964681, 0xc1fae964b4d789b7, 0xc2c53cc46138d5a3
        .quad   0xf5f7c3207ff4f4b0, 0x8b4a2ea4df266a1a, 0xe4e67084ae6485ef, 0xcdc3d4dac59d4b53
        .quad   0xfcaf51e2dab4f993, 0x842861181975d9e0, 0xbbfcfe299c937e21, 0xd04cbd203e5cf7b3
        .quad   0x75aa4bdefe44d386, 0x90895f83f4069424, 0x4462ed57ec8e5602, 0x2876ce63b22e208e
        .quad   0x574d4e4e08f7bbf6, 0x18a2729d6833fbde, 0x55515d7ee5a2209f, 0x292f0af6e64971e3
        .quad   0xd9b21523c5edb0b5, 0xbda1c64da16da883, 0xa78520bd51662f69, 0xc22663f6f69cb35c
        .quad   0x5b121aeab892377a, 0x9bb261ac8fafc8c0, 0x30fb7bf41d71ee4e, 0xa3f168785e4ae421
        .quad   0x1d531ffe86962652, 0x8ed1c95b720bb32e, 0x4758e22b7da03d05, 0x0b87364a726e1fd7
        .quad   0x0212ef6a3d875b30, 0x887e40918cd32f56, 0x9117756a948d8448, 0xa10ab9a35b787ae2
        .quad   0xf83598b4c0cd530a, 0x11e9ce701cc1a74b, 0xbee8600656a1ba25, 0xb967c6592d8f9444
        .quad   0x7ac1ac51f04a9cb0, 0xec61aef3745f136a, 0x09ad326063c6eb16, 0x480cfdaf5a70cb37
        .quad   0xbfd28e86441b4c60, 0x2db4d6357b0fbb2b, 0x312db6a506d937d3, 0x000cd619b20c4486
        .quad   0xb15b2894483c5c23, 0xa56f46a7fffd7d3a, 0x83eb65deb25ebc7b, 0x526fc8ae8ac48664
        .quad   0x0350fcb01fc13120, 0x8e459439ffc25385, 0x6ab83b1d510cd0a5, 0x7fe58747e8e68941
        .quad   0xadcfca0585a47655, 0x3a2b03207311ebd9, 0x5367bcb1ad8c4f7a, 0x250cd59c8519c1da
        .quad   0xeab428cd51bd06f8, 0xc736b56369b7823c, 0x54e490a3fe5caa6e, 0x57cf98a7dd596579
        .quad   0xaf919322ea51b226, 0xb393df3d4347dd1c, 0x461fa2fbe68a75ad, 0x82dae0175629289b
        .quad   0x33d01c3c91d244bc, 0x32817765d532fe94, 0x510967446691658f, 0xc396c7f1b4cb37fb
        .quad   0x48682a7f9570c075, 0xeeac94fef3ea9472, 0xd9b2f04c1cfbdf8e, 0x2d9d7ffbf6d32f63
        .quad   0x6d477a7dbcfb2ea9, 0x668663c07f79ac33, 0x8bcea2b98d3999ee, 0xb7655150d409b294
        .quad   0xb73e4be60a7a038c, 0x33726f5131750e84, 0x76b956b2a0ceeee7, 0x4c9e4d23e1ccb3c0
        .quad   0x1ed42b5221450931, 0xb2bafbf221caa6e4, 0x863fe158dd8cf4a2, 0xe1ac05e10a8dec03
        .quad   0x2f1d66f673d9f861, 0x8a82614bc95f96d1, 0xeabf9ffd5604bbf8, 0xcc585f350bfb5a94
        .quad   0x2d35dd4d6f88466b, 0x74b339c1f0ed054c, 0x4b9fc5b8c0c10bdc, 0x977a78cae6a68030
        .quad   0xee91e071d46d695c, 0xace8f822a1a07e55, 0x9b3d666c34ded3f9, 0x996bd154cb083509
        .quad   0x6c195bab72380780, 0xd2cf3092773ef647, 0x492a4636b9e1691c, 0x6e45f2ad064ac8c1
        .quad   0xe986c22335c1b925, 0x6614564787e9297f, 0x43330d1c84bc53ce, 0x4e16195094504cb1
        .quad   0xc79454a408dd7fe9, 0x966b3c0e16622a8a, 0x39fe2ce2a23d792d, 0x06aa6c264b256bf3
        .quad   0x16304a3c53e09509, 0x65e12e7686e3222b, 0x1c8b7c18a2455107, 0x016f44d9663a77d9
        .quad   0xf0df900a33d2d76a, 0x3994963253b949aa, 0x6e43dbe457797c1d, 0x41b90a8eeb1611b7
        .quad   0x9a9e975820707bb7, 0x1bb128a3e354821d, 0x552d9d9f7961f115, 0x4a96b772699d7f4e
        .quad   0x47149762e95a0c77, 0x89d45cc3f8276451, 0xd72a0d6cd52edab6, 0x4b7424fcb1714a70
        .quad   0x724e6df474e2fa7c, 0x62094bbf954b7a07, 0xe8a70e985c7b6918, 0xaa14b208e968b355
        .quad   0x95bc010321e40443, 0x47764b8c045b29a0, 0xb71a666ffac49a00, 0x2400b642a110912e
        .quad   0xd1b695aa9ae2dfb6, 0xd1bf7ff5123bb8ad, 0x87643b97c4783865, 0x296f079d09d63ac5
        .quad   0x84ce54e93c1fbe81, 0x05a09d87f9d20415, 0xccfed3ceb935e108, 0x6ded65bcea85a4ea
        .quad   0x69463427a819d7b5, 0xdbd234011e17881c, 0x1dc8372c0b9198b8, 0x8f0183da89436f4b
        .quad   0x777affcc5c0cba4f, 0x5b1b3ed180ea7583, 0xb62a74b0e3c2927a, 0x9b0032b479a678a9
        .quad   0x762370ec03b150f6, 0xcc5ba3af1db10127, 0x17612c0d9f0b739f, 0x158089278739e134
        .quad   0xc28902ec195c0da1, 0x6cd822c581a0395b, 0xd6dbb1742b96c919, 0xe07ca76afef59f74
        .quad   0x9518aebe15f288ec, 0xc5abf58df79db9f9, 0x3d33d60f354984cf, 0x030c400720ea53fe
        .quad   0x61b3ddd5e3ba7e20, 0x9c5d3f6de558acad, 0xdf121e70b38f4146, 0xfd04812ab4a84f70
        .quad   0x1a3b5c270db946f8, 0xc52510666560902b, 0x913a7dddadd7b2ec, 0x9a208ea6cca1852d
        .quad   0x1879b8f0c53f31bf, 0xe50a5e69b0c36f06, 0x612b04f6ce0855d0, 0x8342faa2c007508d
        .quad   0x43fd1d6c2781ef94, 0xd07a24cae8e409e3, 0xd43e266caf707078, 0x3129ab90befd11bb
        .quad   0x8e4ab84b5738faa1, 0xf213ec7bfb05cf1a, 0x3e618991483e3bb1, 0xa4530a36354a2f63
        .quad   0xfe45d970e51ce9f2, 0x99bce0e25dcc5aca, 0x315e72812373c646, 0x60a4474d9fe79319
        .quad   0x7a8e343439c3bc54, 0x1eac1781540f71f5, 0x5abaa657b58bd006, 0xd229f6246fbd01e8
        .quad   0x693fe0b0cc94a022, 0x4ed05ffd3afefce4, 0xdff8182214701198, 0x627607da39586e12
        .quad   0xeed837e4cba445c9, 0x2cc0c12a1dbdeaef, 0xd473b0841c58a3ec, 0x69f837a07d7f3573
        .quad   0xf6fd17b581b32236, 0x3480ca84160e4d0d, 0x56e7adbb73f9794e, 0xb227517d89b27fd4
        .quad   0x2865c26de24f6514, 0x38383b525191605d, 0x93ac56f4ec08d666, 0x1c206b2e0dabe88f
        .quad   0x54839c11d16831d9, 0x9dd07be482d9c769, 0x1b356091de3ba89d, 0x9b4a66a94182c102
        .quad   0x99157dad4c5ee3d3, 0xea43b1acd84aefab, 0xd4dfa4f2b579a629, 0x57bd6e39cd675a1e
        .quad   0xa450dae38e4228d1, 0x9bb2e41242e85afd, 0xe3e56afd92da03d3, 0x5bfe8ce41982677b
        .quad   0x52c9b216ebfff6f3, 0xd7a87f7860cca127, 0x41a6fea72f4ac182, 0xcb2be3188ad17ee4
        .quad   0xa86e12494215d1ed, 0x9d9fe873a60cb8e5, 0x3521eff4e0d622b2, 0x3457d493580d4a60
        .quad   0x926956e2e24db343, 0xd96ffd68b42a38db, 0x67ab05cacbb979e4, 0xfbe5907b32a5d482
        .quad   0x48fd02670678f33e, 0xe6c7f8ee73d9d6d5, 0xcced657a446e197d, 0xea9fb8aeeccb8374
        .quad   0xc751c29461338ad2, 0x3deb4216fd135d08, 0x911360c37d4557f9, 0xd949642c9d5f2615
        .quad   0x6ee7e5efb69e6d46, 0x1ce9e26313ae33d8, 0x06929a515ac91e01, 0x91253d1f5fec536e
        .quad   0x27e804155ef9be65, 0x46c3efced9de9171, 0x1c7dcd15d048e714, 0xa964904751fe2e78
        .quad   0xd4da04d612d79f8c, 0xf9bd0e4d0a9820f8, 0x91e014c0344bf7f0, 0xd042a6ab17fd7666
        .quad   0xaf7955ae09e542ae, 0x7d20fb0f480a55ee, 0xc6ab52a165f5e767, 0xd5764d44b3a5fc65
        .quad   0xb76431abaed8a207, 0xede503c4627f8226, 0xda20cddf08960579, 0x42d67ad43bcb8d28
        .quad   0x34b05ab330a719b5, 0xf2d9842522ed6cda, 0x4483813f778c906f, 0x2a255982ee705276
        .quad   0x479855632d9b47a5, 0x8528b7bb78cc9c71, 0x6f85fd5d7587f1f8, 0x9804632a2a090ccf
        .quad   0x92263ba79508a368, 0x6d4874a7e9dc7e09, 0xe0c25a8c251f420f, 0xc20c556d2792b0c4
        .quad   0x0ba350f7e70dce2e, 0x59c9b50c6a762fed, 0x32e07466833f8182, 0xcdb062c9a9f54330
        .quad   0x60640592419764d5, 0xa4bf5c27362f37ed, 0x909abe202f57b3d9, 0xc61e981024d2816a
        .quad   0x4eb28c70d7883bdd, 0x7547b3c92c4a5141, 0x27d586b1a72e7bbb, 0x6924670cfd113bc6
        .quad   0xac0bc049d955fd78, 0x525516744ac1309c, 0x54407d4b325a6bdd, 0x4baff55930726723
        .quad   0xa9c5e58997620594, 0xf0602f8a85325357, 0xdb2936e50c54a90b, 0xc25cbc2318fc0ef1
        .quad   0xfe35f22a1cd8e450, 0xa79562c5d968f6ea, 0x48002dd2f1d0fec7, 0x9bbd995fc0bbedc0
        .quad   0xa1c9b174197b10f1, 0x6d32b2d999230764, 0x673d018a55cf3553, 0xa928623f42617950
        .quad   0x52fa37cb2ebbe15e, 0x4b225d3e09b20d73, 0xdc43ca5e06603f83, 0x02b88784afd095e0
        .quad   0x3cbe8e39d28a751c, 0xcd35217f6cef45c2, 0xe5448c4af3e72546, 0x7b2e4641458796fd
        .quad   0x887e97e45da2833a, 0xd80fe83515ccfaa2, 0x8caafa01cc980993, 0xcc8c567a7bc770eb
        .quad   0x80529f1613caf139, 0x4738af6d769193d1, 0x1ed66cc316650285, 0x8ddb20ae57e9dd3f
        .quad   0xd7f4e87ca7c57f24, 0xc6e8236d0b636dad, 0xf1e09c26b810c3f9, 0x6edbaf98804f4665
        .quad   0x62652511aa924b6a, 0x89c6d9370f3f6293, 0xb3e4f0dcafdd44c5, 0xc4287c6939d1e7e1
        .quad   0x866ede36e2b3d08e, 0x5e9806b215f1095a, 0x0a1dbdfd2097dca6, 0x945d36b2bd2f349f
        .quad   0x4ea3fc05dce0d1e4, 0x8560bd7f3d4a226f, 0x1fb87fd1666187f0, 0x7978e31bf1d912b4
        .quad   0xd61f4c43b61349dd, 0xaa97a70f923dcd1f, 0xc97d3fc821562280, 0x5b0585348b1385d9
        .quad   0x87114ea8f0555e0c, 0x310b30349b8c20ba, 0x95170b1318bb84f3, 0x33cacd40a694959b
        .quad   0xa149755be24c0f6c, 0x83aedc737258651c, 0xe100134fafc87e98, 0xe8508a1b69c34370
        .quad   0x7bce30eeac229279, 0xcd17a13baa554888, 0xb988d55d613dd2b3, 0x5807546a960f8b4d
        .quad   0xdde9ba734a2ea061, 0x40f2227ccffa77d2, 0x80333ca468ce1058, 0x050d31f9c5ad41d5
        .quad   0xcc9347d80164ef43, 0xc8aca518cc43e355, 0xe7a84ccce24b66b1, 0x4fd0a02b26035ae5
        .quad   0xcf70d299e5841b48, 0x81350c0e3341c24a, 0x10e694c9b566b844, 0xd5f003363409a840
        .quad   0x615017e15a7deaf2, 0xd888a0e556c35881, 0xf5fe69caeb223e63, 0xa02c93e008ef3240
        .quad   0xecfcf4842e5d22fe, 0xefe481c4163bc10d, 0x3e5abd182c4f1de5, 0x560f19630519d89d
        .quad   0xccb1bf0f4061071f, 0xd3df2c8a153d66a1, 0x2d9cabae5fb86eba, 0x1fb422951c64c372
        .quad   0xfd81dc5f8eb5bd53, 0xc35d0c2d4e46b484, 0xb4295c28762dfff2, 0x50c48abf34c694c5
        .quad   0xd486d3b2360d6368, 0xb4bec7ac1cbe9e8e, 0x7f8d2ad48ecd3faa, 0x6a2895a4af263ec8
        .quad   0x28c5e5c01224b828, 0xd875220ac9debb93, 0xdf74050aa534ca27, 0x9f21f60eee02a8ab
        .quad   0xaa11c10d6879b1d0, 0x801710f0d60c3073, 0x88891f7465c77d74, 0xcf50ba1f1e492916
        .quad   0x847d1d24ebff56fa, 0x93998ab15e737caf, 0xb349f61c3307184c, 0xce44950c8cdf2b16
        .quad   0xd98e596a731113d0, 0x1ab17e404594b716, 0xccfbad20be252380, 0xd0e7ed5e22b94862
        .quad   0xd69ac74bfe958cec, 0xef3cb66ae0706220, 0xef3e7040d630afe7, 0x3bf65c8b4f40eb2e
        .quad   0xacf855df1b31b044, 0x59b4d1cb8405bf15, 0x7eb73125ff0a0df7, 0x5be3ab4c244a44ad
        .quad   0x5335aa8c0631a6c3, 0xee4a3169f33263c2, 0xd9ba34722ecb2c4a, 0x094d1bf08c3eb191
        .quad   0x1b08951d5d64462e, 0x1ae67d06a08d4f10, 0xf36257312ff5ba80, 0x234ecb196ead4b20
        .quad   0x578eed3ea333b910, 0x485ca54a889a3348, 0x001da873501809ad, 0xd503a4d61662c656
        .quad   0xe7a099b3eb073354, 0xc23b39595103760d, 0xe76e524326074ea0, 0xf75df91334fcb06c
        .quad   0x0093b83c345aed0d, 0x1a48f0056441ed9f, 0xa67216baf481f599, 0x1478288d5d5c6b58
        .quad   0x0e168b20f9d6adfa, 0x606121fff45f46b7, 0xd16e0ea3bd761b5d, 0x9456766af6c3420e
        .quad   0xee9778561c1f16ab, 0x3cf76f7d9d720e66, 0x84bc76337c9db661, 0xb40f49fc68fab939
        .quad   0x92f1559466f32c4f, 0x558450eee9a8bb04, 0xe44283c0a7b9df4d, 0xffad9021bece70a1
        .quad   0xf0de1a78636d0b04, 0x894df6b719f3ec82, 0x6be72973e7d346db, 0xd2d30a81516548a0
        .quad   0x1aeac701a065a4a4, 0x58e25d5bbe279c34, 0xf1bad24dda0c734b, 0x5c6c0b7ca060b086
        .quad   0xe56d28d4a0a3e4c1, 0xbebd1450fcb1d585, 0xb9f734a76d82c1c8, 0x4d5c761d8843c843
        .quad   0x2e67c32545e8c9f1, 0x01893fd68839bf59, 0xd32f79e03bdfd62a, 0x44d599a3ac35d577
        .quad   0x1f3f0c036d741087, 0xe660d3ea566acfda, 0x02665b4b9554116f, 0xfc9bec68984d7eb7
        .quad   0xe2def37c3bd2912d, 0x6f760926dfb02e19, 0xd445e83dde8ac8b2, 0xc92a706fb835ad74
        .quad   0x554dc50b66a9e708, 0x82456df89c5786c3, 0xe2c8b0827a00926f, 0x6b5d8a67f401fbd0
        .quad   0xda1ef6d11b6cd765, 0x952e3f0a60bb7213, 0x7386a23b8f6b83ef, 0x648ec1cf2d4eca36
        .quad   0xf94f0ed360e67752, 0xd256b77ce8201bed, 0x6c52822bbf239da3, 0xa77cdd13786121f4
        .quad   0x0dc6672635f9c5a0, 0x7e9c8d0d0bcb5bb5, 0x7f74cd5991a97805, 0x622bfecb79748281
        .quad   0xfbec76d927980fca, 0xf34ee004c32a1802, 0x1e4a48e892d0b3e5, 0x18302267bfe15edf
        .quad   0x91857234909e9186, 0x2edbf72a6c63eb9c, 0xf057df72d9c7a680, 0x90cad9b80b63b924
        .quad   0x4249fd0c10112dfd, 0xa244733c034fc0aa, 0x90570b30a9a3f241, 0x9c118af714a89aa8
        .quad   0x359096fb8504d03f, 0x9b1ba137e0e9a44b, 0x165f376fda97bfd5, 0xd5dd4126fd2f9bc4
        .quad   0x1179e4ae4a4e83ab, 0xd8cf6fc0bc3bd1c6, 0x603f9121337c10cc, 0xe45689c732958cf3
        .quad   0x814ed086e8d87270, 0x9638f4926eed89e1, 0x3355709bfa96b583, 0x737840588a19948a
        .quad   0x0792dbd53e530423, 0xcb8ca600330b5e7f, 0xeeadfa90704973dc, 0x89396d669043cad2
        .quad   0x297c43d949d8e597, 0xfe7b859752163eeb, 0xee6ba63e5b82b33b, 0x75b419a67546cd12
        .quad   0x039ab9096c524342, 0x52b26cfb3d082be7, 0x8aee2f4d71486be0, 0xda9a2066432bc93a
        .quad   0x98518df993ab5932, 0x64bb9f0738419a45, 0xf66532c1dea8ea14, 0x5f8d4119cc173be1
        .quad   0x028b7d9ee955f5d4, 0x7b6ea0572e135bfa, 0x7fd29c5979634ace, 0x2af6208bb2988c5b
        .quad   0x36469202a3007986, 0x69f1176ca77a5067, 0x11385f776cc229af, 0x204c3aee72f71e4b
        .quad   0x32159ea8f8cf16f9, 0xad8a2bbbaba53bd4, 0x3e7e3ad3a7c9c186, 0xbf948ab5efdc420c
        .quad   0x248cda9492bf8b9d, 0x6eee8f07f05c9821, 0x3bf6f233674b1065, 0x0140aec639994bbd
        .quad   0x235e419585756c42, 0xde29bf5b54cae2bb, 0x5f2efe30fd33b18c, 0x762e27008d0bdc86
        .quad   0xc8bb556a4d12198d, 0x1f8b3a0a165bf680, 0xfe8e112872b2cbed, 0x8fe5f96ef662a9aa
        .quad   0x26f0783fc14e56b1, 0x5f74b9c1c82806a9, 0x2fbdf2154f56e4a2, 0x9f309aed465e807e
        .quad   0x824a6bbe39330663, 0x23f801f81c2ccf49, 0x3e32d8462d522f2e, 0xf21e198be0234315
        .quad   0x73ac8d3c1346da07, 0x1ed257f14ea611f0, 0x382fd91537cc0b72, 0x18439cc12464a858
        .quad   0x12c922405436b10e, 0x2c9c339395777878, 0x6823551e085c67bd, 0x865101d03faf6756
        .quad   0xb6c35ec72fff393a, 0xa00c33b4505aa1e8, 0xdaddc354ff8b30ff, 0x936a08d0f776d596
        .quad   0x025b7116edbaedad, 0x2d50882ebdb9fe2a, 0x7cdfe5bc18da6685, 0x1fe50e4810639aa7
        .quad   0x620e7a5949f7ba9c, 0xfb92009eafd57a25, 0x684bac46103f9ee5, 0xd691e76f4f8ad36b
        .quad   0xecf36ee0e487aa79, 0x35d95a9c839c8cb9, 0x981e5785c369c33f, 0x2c9bd265883532c1
        .quad   0xe8ad2fce09ae1443, 0x767c4d43462606ff, 0x0fe20f91dc8da520, 0x58097a765c3e9b70
        .quad   0xd6e65807083a581d, 0xaccf4c06d067636d, 0x6464047342a717fb, 0xf3b1b0f30618f7b1
        .quad   0x4605027b80a374b9, 0x941b37379d1b88f6, 0x9ec2a1233b9d47db, 0xa24901b06f6b5c80
        .quad   0xe630c005e6f79456, 0xf969ecb039870a59, 0xdafaaa3eef4905dd, 0x5d78b61770ffaf26
        .quad   0x22e26ed1b7bee0ed, 0x4ae4172d00e7e512, 0xadc094d8596e71ab, 0xf66d75640d7a9bcb
        .quad   0x03dd558ef429b0d2, 0x3605bf073cc3694e, 0x7738e98ae22229b6, 0x435df5bf698a0113
        .quad   0xa31e6e9fb2e402fd, 0xfe39dcfb51103c91, 0xf0482d806f0f6da9, 0xf7295678abb9abd3
        .quad   0x6a566bcdde69fd2c, 0x039b6f51521634c3, 0xc67ad45294648701, 0x738314a716a23907
        .quad   0x7542a10d40519366, 0x15b07783fde5ef23, 0xe5b6b1370d1908d8, 0x1af3fbaeea4316d6
        .quad   0x35cc0fe030f8fa5d, 0xfa7dbe9c5907d7f6, 0x5375b9d7b626caeb, 0x790026e8437ba9a7
        .quad   0xb06e571a6ae965d4, 0xfbafd1fc487f2c69, 0xa45cdf53189b6488, 0x9ad514a35a5d1b42
        .quad   0x81b18716ae18e188, 0x4676412642707050, 0x88e3eb77a4989c04, 0xd2c0592274992083
        .quad   0x6ef702359ffe5229, 0x483a504b647064ef, 0x2e6deee4e897415e, 0xa445da505b6bee0c
        .quad   0x2f8ea76982881875, 0x322bf72bd311aa9b, 0xc12074596518882f, 0xaa43e5c46711280c
        .quad   0xc3cf850aa895c0e4, 0x96c2a674129b1bbd, 0x8895ff0262e48d41, 0xe2e388ebba1da604
        .quad   0xb72d0e4c61380a8e, 0xa09af6de35a0ae4c, 0x4120813daa73b4fd, 0x5dd24b6b8f1529c7
        .quad   0x41b7573052feac22, 0x22afdb3a8940a1a7, 0xa973b7d0007cba50, 0x6ff4e988ff9b7d59
        .quad   0x0d26d98a0fe8c6a2, 0xa889cdaad4042b58, 0x2631b88aa2720b0a, 0xe4b6496d9291a02f
        .quad   0xd55e6ce4902c0cd0, 0xe2c367cf0e3503de, 0x54ec0f477c009c39, 0x25b107e6f4ca9ed5
        .quad   0x5462d2d12ad45c65, 0x1dc531433c2203eb, 0x2bbe9ff4802cef0e, 0x613f1d4921451f13
        .quad   0xb022a8078ee50a65, 0x4b708022543105f0, 0xcaca92c5d7702aa3, 0xb1316b9945fde110
        .quad   0x576fbe90626d460b, 0x9260ada537936883, 0x39cbe41137a5f234, 0x5091194d4e969315
        .quad   0x3bc859eae97e367a, 0x04ef4553cd33f37d, 0x5cc5b42c71874953, 0x8f66ea666457b987
        .quad   0x967a10e5426b102c, 0x2b1703c769046290, 0x87988822e2f1aca4, 0x5d64dc93b9386ef3
        .quad   0xd344ca62ce9cd617, 0xeaf08347d08a24d3, 0xa7214d720f011152, 0x466d9e9221654a30
        .quad   0x8c8915bf795df998, 0xe4b0ea5c3b730c89, 0x79e8f8e4016e7370, 0x50f447789ecdb0c6
        .quad   0x34f1b3c18df50dc9, 0x2ec8a98158cb5e05, 0x26200e15da89702f, 0x8539a490b3a0d187
        .quad   0x04d5e4aa6a6f0a15, 0xf3b0462eb1fbccc9, 0x072d78315450d5df, 0xf8321dca40d1c0de
        .quad   0x5c60b483313de46e, 0xc7f99199d4d01120, 0x40d030a04787dc33, 0x0d65cafdab44909d
        .quad   0x23c857ac8981775b, 0x7fda60415a93b5ef, 0xe13a7144f75e2f87, 0xd2dcd79f9649523d
        .quad   0x48fd6651636079a5, 0xa1ac6d114f25d5ff, 0x680f41d613256ea9, 0x2d2647f0645c4f80
        .quad   0x28dc8e8eff8cec4f, 0xd50b16e6e572c51c, 0x30c977fed1adf640, 0x1cce06724d8cee0a
        .quad   0x5249624b6c3703b8, 0x565adcce4961485e, 0xa1ac748de4a38670, 0x1b5f53ea19ace902
        .quad   0x18285fafdcb689cd, 0xd88d5cc4311cf310, 0x3eb637c220fc76ed, 0xf4cbfa45a8d582c9
        .quad   0x4326f90135b6dd7b, 0x89a5ec4d7bd3ac04, 0x5f8eba231c687c02, 0xb372a5a21b196dcc
        .quad   0x1663c3de01a56fa6, 0xb39c8fa23c93be94, 0x17fa3cada926693f, 0x068aac694f2f88a2
        .quad   0x75830baf42f226f2, 0x837736f2f675b306, 0x173283ba598900c9, 0x65c71cce229be183
        .quad   0x24c2bc240f87dfef, 0xd884adb29f1e6c6a, 0x9c37f5caa007179f, 0x11f2c41575319792
        .quad   0x52626ae53122c4ce, 0xb56193f0ceda066c, 0x358492b3cd512c0a, 0xe3a920e8dcaa614b
        .quad   0x6d45e56f10c3b3c7, 0x2a1ec8f19d5d5863, 0x39b3c440e4a00b71, 0xee1cc241d3c5f1f4
        .quad   0xb705d39787a15392, 0x049e31d98b78d0db, 0x631d1fe022855631, 0xfae87e733ca413e1
        .quad   0x31b98c69a6a8b650, 0x9c55ad2b85721b45, 0x58c0dae0c7d29946, 0xfcd0705e728e1a44
        .quad   0xcdc66aba5f0a6882, 0x8e34857e1e49d72d, 0x8a1b6d0c01aac1fa, 0x3b4c1b07f25b4437
        .quad   0x1ff298a548c51d56, 0x2eb2d94265c2ebec, 0x20094260b38887d9, 0x9e02aba6b54e0872
        .quad   0x38ea66e8d8e28e88, 0x0cc2a4232ff2e1a8, 0x2e601bba9aabeb72, 0x93447a3463d681a0
        .quad   0xa8e73105e0450065, 0x2f0f9201eb5595d2, 0x154be94fef047ff7, 0xce1bc866d836c84f
        .quad   0x2175b64ce2cc399f, 0xeaa4564d61fd9550, 0x905e043577da698a, 0x6f2d03fc9fbb7523
        .quad   0x53bdc209d06e478d, 0xb84b215ac4f89aa8, 0x563349c219a92e7b, 0x7e904a4a81287e93
        .quad   0xcd708bd2bd86c5fd, 0x5d013cc99c4cc1aa, 0xa71cb2fb5100fed1, 0xdee1bdc06a81ddcd
        .quad   0x2e5457850ec44950, 0x4f407f6579028a59, 0x52e9525275c0c4a6, 0x8e624ada42d92265
        .quad   0x88f64b3b0d2ac1ad, 0xc9ff588301f0a16b, 0x96bccb689714e1c3, 0x96033b52f89af382
        .quad   0x5e04c696722f72eb, 0x4df6916da8be42ba, 0x0fbab98ecc7e7424, 0xe7a3ed457d88b78f
        .quad   0x7509d344fed2c7cf, 0x9a02586be15f6776, 0xe18fd7c1b6ede777, 0x2ce2704b7c90777e
        .quad   0x9b150f2e5417cc54, 0xda2aa37c134a80cd, 0xc47591e421b8f816, 0x32fea3e479cf73d3
        .quad   0x9c0364f6c36a5bb5, 0x6681bf0e086150c8, 0x79bdedcff453405a, 0x1d345839a98cbdc3
        .quad   0xad46a2e0ab88baff, 0x4a1cdc3b956098c1, 0x11c2bc2a379aed68, 0x597961fb231873ca
        .quad   0xb4bdce3eb118c2bf, 0x631867f15aa0d619, 0x1caf6e412cc1ec4e, 0xc8dcf1db3af5786a
        .quad   0x1934b1697ae6bcf0, 0x0c8db674c7379c51, 0x56c329574cfcf98e, 0xeaac4ad5d81f818d
        .quad   0x72f77fc717499cb0, 0xc823ba797114c7d3, 0xa5949da01053fdcc, 0x2ec7ba7d440fb223
        .quad   0x5584249dcb65c154, 0x80e4a1147398f4cb, 0x0afaa987770c623e, 0x90bec63f2363e271
        .quad   0x49cbb6d752d1dcae, 0x6e2205dc27ba4336, 0x84f3bf86240a73f0, 0x2488a28eed81ad61
        .quad   0x7d9aa1d76ed21580, 0x1349cb5deef23a08, 0xdb7c1dd4cc0e4f4b, 0x45487578ea13ddd8
        .quad   0xe7655d87d0c6ea1a, 0x34ca028b3b1cf22b, 0x94ef77e99bdfd439, 0xa0b19509a1868c88
        .quad   0x7e0c580f05ff9c14, 0xeb2ab565bfe0d572, 0x4a6334f0d8303a10, 0xca9001f2c549a8eb
        .quad   0x18db72d02d6bfaca, 0x6a839ffeef3b46c3, 0xba9e0a8d4316a448, 0xfb8c6c0d930450c6
        .quad   0x9c1c999785d788c8, 0x5efeefabe961bbb0, 0xdadfe813b7cab511, 0x24f2ebfe10dd7776
        .quad   0x823199b47f7b928c, 0xe4602f735e928419, 0xaaf85a3e4665bdec, 0xe75a3b67d7000a63
        .quad   0x48dcb22a5ec3471c, 0xa127753a3a235ef0, 0xc89b695f27c7c288, 0x1e403910db119bc5
        .quad   0xd90ed1cb8b732780, 0x53fffb342c907d0b, 0xa7133d1637a6def5, 0xb018af132b62fcb1
        .quad   0x398145df60416ada, 0xdfd08498849401d3, 0x5af9ac76a281d4f7, 0x538106d56e764e85
        .quad   0xf86e4703ca81807b, 0x74065c37087cc9da, 0xe6bfb6473ebcd36e, 0x3c6ce799d282c9f5
        .quad   0xa15b909a4ef56f52, 0xa7d203b729cca603, 0xecb4b174dfcef556, 0x42b42ff835a2b26c
        .quad   0x310ef71267eed800, 0xb3f8ee006e8e02c0, 0x9571074f4fa1ae8f, 0x8bac379e76b22f75
        .quad   0xe8d56d34bfa7eeca, 0xcf7ef04c4584ec36, 0xa895b132cc3d793a, 0x31f0508bf0c3f6d9
        .quad   0xe1456ef4321d8cfe, 0x145e4d4b1d0c8e56, 0x05ae6bd97890182c, 0xd98eb6af0a07f9f2
        .quad   0xf46ad67aa497b13a, 0xa8415c584782b528, 0xf0ee4c889492bcd4, 0xf6751c9fdbefe4ac
        .quad   0x748417efbf42371e, 0xc0cc92a6eb418170, 0x4cd005a9fdd74e3b, 0x611b6a477f080a8d
        .quad   0xb0fed5b3f20912dd, 0x01bee43253261f61, 0x5a450ecb05d34283, 0x16d43aa31d7ccd8e
        .quad   0x3cf90654da1508dc, 0x5692a7d0a19ca65f, 0x5a49aa622356e369, 0x1ed98b291b7df61d
        .quad   0xfa9afb6be2136bf9, 0x8cef18827fbd8435, 0x74cb9cdcdd874a13, 0xfed1688b1bdb055e
        .quad   0x27d56355e85b0194, 0x0989139364dc0577, 0xaadff272435f214b, 0x74d7cfee5983cb35
        .quad   0x9d79057348bf4e33, 0x45d2e0eb9748e5b1, 0x74ab57bed1b636d8, 0x3f60030527e1471f
        .quad   0xbba62363a2a87e3e, 0x6decfd3094679524, 0x98abdf3041e14e63, 0x5fbcd63fec839490
        .quad   0x0fc57253af69b3c7, 0xbd72616d4af7515d, 0xe756122cd5da35da, 0x87370c1354d2702e
        .quad   0x63da74282dd13452, 0x69d33ede151c3425, 0x0970d9be382f12b5, 0x328aff1ad7a3f5ec
        .quad   0x3d4239edd892d51f, 0xfd8b6420fc51bd62, 0xab1248074e4acc10, 0x62fbf690e7b8da6c
        .quad   0x27ba5b7f1cee231e, 0x33b7f727ea42dc6b, 0xc395188e41d3c4b9, 0xc69d92fb6d05f0ee
        .quad   0xb94e958de38ab9f5, 0xf04954209259246d, 0xad40862ba917737a, 0xebf884bf154f2a90
        .quad   0x1a3677ee8ba37708, 0xb8fa893dfaf20176, 0x122aa77554116a35, 0xc04ce25c2b58c2f1
        .quad   0x83311e0a938a919d, 0x0d1f964aef814649, 0x13323f23c7fbc922, 0x54430fb685e5c0c0
        .quad   0x4e443b8e9ee276c9, 0xdedc4de744eb782f, 0xef97e8e4ccaf53ef, 0xa6fb6dcca28bfcc9
        .quad   0xce3dff902171d068, 0xfde867f6d5001baa, 0x77469e5f60cb3c31, 0xfb76714254ecc138
        .quad   0x519853a0203634cb, 0x4ffff7b1863606f3, 0x10910bcfa7e46cc5, 0xec3b9c618b7fc867
        .quad   0x220309fd7ce1b11b, 0xdf4eb85666f73458, 0x876ab0aea785fa66, 0xd9987fa22f65fc76
        .quad   0x0fe06f0d5af803fd, 0x2f5040c0a4546b39, 0xbf7d11882d610504, 0xc90c58eedc812b3f
        .quad   0x5dabb0d845eb5337, 0xd632720360cd6e8a, 0xb2ef79ff0d467ec3, 0xfc8f74623bfc80c1
        .quad   0xf35c94bbe345f598, 0x5c0983274c474195, 0x132aeff68176bc9c, 0x16cd33c5d4787c42
        .quad   0xa3deab3309764512, 0xfdb8799a2c940f1c, 0x0e53479c3205dbfa, 0x90eb3872994019f1
        .quad   0xc768a02ba91f46e3, 0x77de53ee4d50f8d3, 0x21057ab02577ff15, 0xab030602b151c043
        .quad   0x63fb9e0a407e8e18, 0xc785b261cbefa57e, 0x9f8908aa8c6227b0, 0x1daffb2dace0c860
        .quad   0xbd5fcdeee016b12c, 0xb96d13e23afe7c37, 0xb03a608e4cbfd353, 0x2d6047809840163e
        .quad   0x9f626c28d5605e5f, 0x87ca13432cc5802a, 0xe5774544d7c56be8, 0xfaec95347697d71f
        .quad   0x54cf83bf508af32d, 0x884e06a937707fcb, 0x1bc206b19ce1256f, 0xe50326fe11938d48
        .quad   0xbf6d18f0bd8681a5, 0x8df5529aef3e9bbd, 0x5797c610f0aba991, 0x0963164949729cfd
        .quad   0x4e1b5db5addaba69, 0xa531c79f17546516, 0x91b9214a14bf594f, 0x0ce82edde19712ff
        .quad   0x54573d7150fe7d9c, 0xc06df03cb781c3da, 0xbadd458c7857958e, 0xdea482afffb9e0ae
        .quad   0x70ef907554213e5b, 0x17125140ef765b86, 0x7385e08a5f51c10f, 0xcc040bbd8c32ccb9
        .quad   0x189ddd26d4c9b6fa, 0xe66ba5955d3296ed, 0x3423be93461056ed, 0xf799e399eb4a7d4b
        .quad   0x0e7051f70b3e8f3a, 0xe50919e8dbebd02f, 0x635115e7dc3baa76, 0x7abc4c10d1d466d2
        .quad   0x7b44e73021742246, 0x6c99b50785753ba1, 0xa0e1f202429b073a, 0x1019f8f614528175
        .quad   0x3f5b0d98a1f48caf, 0x693f66bf6fbfd190, 0x96840b24cf28eb28, 0xd15da8b4cb9423b2
        .quad   0xc2a41f36b0f33f0e, 0xd903d1fc2e703912, 0x0f843e9ec892becd, 0xbc6449334ff752cf
        .quad   0x00ddb04ca44f2038, 0x339175d0d96bca75, 0x2f224282cb9dfec5, 0x541fcfb57fbac1c0
        .quad   0x90d7428af92976d7, 0xa55114204d8be18a, 0x9948989c7e752f39, 0x611d149e2c9ab2f4
        .quad   0x8db93ae6855ff3dd, 0xbb71655831010301, 0x565b2578805df81a, 0xf79277300b420a38
        .quad   0xa359a390f16d1b3b, 0x04a7a6dd2ab85aa2, 0x5bc5972241db23b0, 0x60f5b9bdf978e6b0
        .quad   0x13227bb3434bb965, 0x665a0810e4d52b02, 0x4d0950ed9937d44c, 0x20543ee18255199f
        .quad   0xc0addcd9d8f6773f, 0xdb42977f1c32fbc5, 0xc7194e81e5880e9b, 0x5662f9894e0c516f
        .quad   0x49ee551f24eaa6e8, 0x8bae42183718e783, 0xa8d294d22748771b, 0xd0782e632c3d0de2
        .quad   0xc4d8922e6996b4cf, 0x58286d7d2f131f23, 0x1c2eced6bb3f92b1, 0xe73855361cba1ed6
        .quad   0xf20d65ba29dcb77d, 0x48b60b63c9b4fe7d, 0x6e6d5ebde7e42565, 0x93dce53bb88afa66
        .quad   0x759f8aa8c92b339f, 0xdf70c5e9536aeb24, 0x3ca1d20cac996958, 0x96826376c09e3a23
        .quad   0x7b40a969ed3766f6, 0x1134c0282c0f5ac8, 0xef8a45e1189fd433, 0x17b6a011a7482395
        .quad   0xd1b307eb07fa9bd2, 0xd7b4c5fe97b6f22e, 0x99e89b1c089d4521, 0x952be2a11cf99c5a
        .quad   0xdf7f9255fd46d8a3, 0x7494e90e91e49b1d, 0x3d0fafd1b0cef792, 0xad9a1f3dcdfbd810
        .quad   0x4d4cc076839366c6, 0x99f75f50b5f7d00d, 0xfd5e29aeab38f8f3, 0x46a9889060cf037b
        .quad   0x03de49a6f3a4c150, 0xb1e7594da0720d9a, 0x9b462b5312acbd2d, 0x2ae71fa0cd72c0c4
        .quad   0x8c89dc1f0b152bcb, 0x2d8351e454942982, 0x6b16eb65f3c508b4, 0x407012b2e290dec8
        .quad   0x5cd817c2d9a0c6f6, 0x00ae0bcdd3820710, 0x90910f856b405efd, 0x75daf908cddd61fe
        .quad   0x0b36fc9cd288e5d0, 0xd9ab77330ceb9612, 0x5af3135869dd2ae6, 0x94a5029510208d7c
        .quad   0x7a871fd75d686d47, 0xb8572c51fe444f00, 0xc31623dfa83f90f6, 0x4501420f8473c0e8
        .quad   0xf12c2f544d9551d2, 0xe32d11003a40ff72, 0x055dc6fce405bcbe, 0x9d789f3c7b511ee1
        .quad   0x6a571d59e6713dd3, 0x42263791bffe1d86, 0x03007f99a208e4a4, 0xdf0954da4bf071e0
        .quad   0x8e9e29cdde4bd807, 0xee8b0141b48a04a3, 0x1380eb40ff8bec57, 0xeab9e3a460c4a255
        .quad   0x58f4c7bd43980f1e, 0x6441a9fb1d856735, 0x5419d76634751b90, 0xab8b5799b4492df9
        .quad   0x4ee80f180dea43ae, 0xa1c93137ad9e216e, 0x4f248936ab45b925, 0x7c4b46d6b5391566
        .quad   0x52ce5d484a5e3deb, 0x07c92e2f9e4900a0, 0x9f3d98474546a09f, 0x51bca41a4b7f92a5
        .quad   0xde30446c2ef29122, 0x86a111d8a3593130, 0xd15df8a816e21e33, 0x968579b399e84804
        .quad   0x605c9215740c4c30, 0x58be0fffb6a56186, 0xfa9ceb5038f5de1a, 0x58061109664734e3
        .quad   0x0ca5617e82944cbe, 0x1476e331a5ba4f1c, 0x925773bfc9fb4f8d, 0xb0c0acc9b02f3eb8
        .quad   0xe2164aa282151059, 0x02bc88f3e922d5a5, 0x0477a1d0780e15a2, 0xd7e905c43c95c823
        .quad   0xc4f13185be881853, 0x7cb5feac8da090f1, 0x05a3cd03888a1251, 0x0c7049b9971649b8
        .quad   0x1f9edaa00f02c546, 0x0589336cc4df055f, 0xe422709c0f5f7b8c, 0x818f1a30bc13bc51
        .quad   0xeb8a89be054d3a70, 0xbac0851950eaf53d, 0xe55119c926ed2978, 0x491738ddc6367d17
        .quad   0xac292b38341a261c, 0x05809d414ac0a9df, 0xa985c46b1f12c2c9, 0x20021b66f95768ec
        .quad   0xee0d352bf2220205, 0x056376b6c2ce37a8, 0xcb6744b38d8ac3b3, 0xfb70195ddc3e73a3
        .quad   0x0f1f5b3a14d88802, 0xa36564972e04230c, 0x5a3728de4b5a0059, 0xe3e96de0c0dad132
        .quad   0x7abe9160e84cb2bf, 0x0d4c9615acaaa16a, 0x8f4b5ff6b4e26fbc, 0xae2e02b1e3c70de6
        .quad   0x6213a9cd336007b4, 0xa1803f251a528be7, 0x3f82a6147c90adf7, 0x6c7b833c05201bb9
        .quad   0x6d248fa1880ece02, 0x196316056548f044, 0xe444cfb1928aca86, 0xfab5f4edab061956
        .quad   0x4effc240e504ca09, 0x5611ceeba6deb0f7, 0x60c9764c6bff82f6, 0x40275b25fa08f15a
        .quad   0xd47c64f3cca9b8e6, 0x3e476bdfa96cfc37, 0x5c0923011683440a, 0x8c01f0471cff97fd
        .quad   0x2079e386550064de, 0xdf08f4cb264f505f, 0xcaeb3f8650bb710d, 0xf96aa02a44c281a3
        .quad   0xb23c1a2c1cef9ae5, 0xed5be2793579f05c, 0x146b9f85d7f48c35, 0xc3db4d871163c1a2
        .quad   0x4bb1dce08480e57a, 0x82744c9587368d30, 0x0f6c813e19439d38, 0xddfa5d6d4047e8db
        .quad   0x0cc8b8c802723a8d, 0xa0caa162202bbb07, 0x1e670d50bc855a38, 0xa4edf4d760ebf579
        .quad   0x3a805d8a212f1c8c, 0xd3276d3d15c02cc4, 0x6bfa32f45cabc6f4, 0x23703547bbbc23f7
        .quad   0x5e92cfa49b82a65f, 0x0b45732c57149363, 0xef9fcfebbd3e0b6d, 0x8df2d8bae41bbdab
        .quad   0x044542ec84d9245e, 0x95668b6ffaa9a997, 0xb1631b14ad144672, 0x9b282fbd97ac36d8
        .quad   0xdcddb5601aee1b84, 0x5b5b670ee431c592, 0x319477d75bb7787e, 0x0f00c6e7d316c401
        .quad   0xba18119240ac1af6, 0x68b1e3c882c50355, 0x91a59275bd783ae7, 0x6de29adce34af57d
        .quad   0xf616e96747f7d502, 0x61c4ffa17873b988, 0xd375b94ca48bda70, 0xc39551d9accb38a4
        .quad   0x8c8bae03745bbe5b, 0x68919b323b418525, 0xde2603a5dc0e0bd6, 0x2623f887618881ac
        .quad   0xf9c951586ead2a82, 0x036b2cdd6b479ba2, 0xfd090283ced21e17, 0x8fc6a985fcee0a6e
        .quad   0x172db342aa6f9091, 0x7a5824563141acd8, 0x27453be0d4cc1931, 0xbd727bc333e0f6aa
        .quad   0xe8213b316ae7a526, 0x5cb992fecbddd248, 0x3654a0b65b47775f, 0x8ee3a637eee75a09
        .quad   0xae59a5b18890baf1, 0x37718a2ea0c3f020, 0x9ec4e15ce70b90d3, 0x227857a4dc14cbd5
        .quad   0x93d12220c7a4144d, 0x0fde4b874906314c, 0x44f27b50c4fc0a7b, 0x47dab10cbde655ec
        .quad   0xc33d60043872d2e4, 0x2c16c84e5fb8e48b, 0x92c0adceb6e6f4e9, 0x2ea1faab5e8a324b
        .quad   0x508eb7e315520fed, 0x1b54d0db6268a36e, 0x1e4a0344d89be747, 0xeeca41f7d7d46216
        .quad   0x45dc32f786d19566, 0x3609cab3bb2dd42d, 0xd7ea77895bb2519a, 0xabfa3b244936504c
        .quad   0xfdc200191cf46331, 0xff48a0868d128e7f, 0x71f5af1b6a7eedcd, 0xecd7f4aa9d74bc33
        .quad   0xcdb4e6033244c721, 0x0ee938cc283165ae, 0xd5f4ae927d994fb9, 0xbf4528b76bd4a996
        .quad   0xd7808222c5ae1021, 0x25dbe332ec649dc2, 0x2c4bd0d40ebf30d3, 0xc8220c0cf648bf5b
        .quad   0xf5ac3065fd37e6a2, 0xddf7ba2c5b4d0fa4, 0xb633b76b3526fd95, 0x7b0578a7877f4afa
        .quad   0x64587bcf2823ff04, 0x3eb43352c64825af, 0xd790fc569694507a, 0x5660cd88c4b8cf03
        .quad   0x652d3f8a15c5cf64, 0xe5a5be79fc7124c6, 0x6c90dc003f3bf88b, 0x1bd7877f3a790d3a
        .quad   0x941d3db19d336bbb, 0xe9346f8719cf5ff7, 0x104485b5171d1055, 0x3191a4384888ffe8
        .quad   0x861bd332b9dfc96a, 0xc714f1a778d30c43, 0x6ce9d57f53caa44c, 0x3a768a1892616002
        .quad   0xb74729af96823ce4, 0x728c51f16a2f0579, 0x576191f24a322c96, 0x5822979c95c256e1
        .quad   0x886996367e18747a, 0x4a47a848a2560f20, 0xe101d58f4186f6f3, 0xa78a6271edbbe30a
        .quad   0x5bc4180d18223e7b, 0xce46c25905e175e6, 0xe20d15fcd1da5409, 0xd2ab03e2d5829abb
        .quad   0xcd059f664f98fb3d, 0x97818dac9d55ff11, 0xe285a9864972e7e2, 0xce9319d414e74845
        .quad   0x89f68f970dee435b, 0x58a31004581d0bd0, 0x3214768cdc7d29fc, 0xbbb7455a538ba4a5
        .quad   0x674e7c5c16860578, 0x4321d1c9fabb86b0, 0xb22bc00309fb893a, 0x4fd5258643565be6
        .quad   0x0ce139d2f90f588c, 0xcbdc6835d122b939, 0x1ec6f95d390278af, 0x6a0119d832d47d02
        .quad   0x209a6d4be09147ff, 0x2b70a0afe6831e05, 0x5e2c9b7e3fc6db96, 0x2120ac1a992e3661
        .quad   0xd9724488e35ec6c4, 0xdb7220270faa33a7, 0xd7dc18e694e04405, 0xbb84324b9d1e234e
        .quad   0x4cd3b7cb02b4b858, 0x59e36e21c1eb86c8, 0xf711d494b73c86f4, 0xb190c03d50be97c8
        .quad   0x3a93b829ae9da97a, 0xd038cb7d9e832774, 0x0f543a00c1ad9b48, 0xf2a1a0bdb61049d1
        .quad   0xbaf4a030e86cdacb, 0x695d08e0340ed0ac, 0xe4daf36747b92e5c, 0xee6853f92b75bd07
        .quad   0x7a02ad2a5fc2dd72, 0x3a1a963a71767ebd, 0xf6829edf134b10f4, 0x1f56b17900039bb7
        .quad   0x1e3a4b3b0ef8c5c6, 0x5637e7233c4fd96a, 0x4ae3229b84cb2d8c, 0xe79025b223fbc57f
        .quad   0x5d365e8af1b3b7ce, 0x264bf559e9f34724, 0x2c41a24c941a3aa1, 0x6b21ade1fff7378c
        .quad   0x0a75a6918debcacd, 0x9c97030e2a0106e6, 0x0b38033df1cc82d7, 0x6395f497442042a2
        .quad   0x16dda2374725967d, 0xe7e3377352adddcd, 0xa0154fdf10f04191, 0x6176c96a1f659613
        .quad   0x599f33ee481f3b18, 0x5ca435cff70ca01a, 0xbe91208a92ba88ab, 0x5349b3c6aa443324
        .quad   0x924d1b5688ec1a03, 0x3f70b13cb4ece4a2, 0x3fa7c0d0b416033f, 0x97db8120cf40c2c1
        .quad   0x8c6fc4a7a1ff43e0, 0x13d7da3ddc14e793, 0x8f02079e04cf8364, 0x68dd6a77ebc31b92
        .quad   0xae661932717acc85, 0xd10535853d7064de, 0xe92bd103976c90b7, 0x5c7b00e61da2f571
        .quad   0xfdeb1e1f6743c722, 0x878302a03a8ce7d5, 0x44b2a3849d0ff504, 0xab32c7298ee08bb9
        .quad   0x5c833c09444f1486, 0x29365aff22d38212, 0x77259da0ff8709f1, 0xf8f2c5cd9ca9d618
        .quad   0x8ed7be48b07f0b84, 0x78e576521e1264f7, 0x30889d5594f9dc9c, 0x6187cb615c52f5e8
        .quad   0xf5108cc095a5270d, 0xce01098df3113b02, 0x5292112266415977, 0x8e4c671cae1e5d35
        .quad   0x6d0490dfca9be7f2, 0x88f47313f038095c, 0x332d33d469241746, 0x5f8d919fede42c65
        .quad   0x7ab5f9c1f077a3d2, 0xb36442d28a9b441c, 0x6a455ca15da15049, 0x2eb81971e3d6b90b
        .quad   0x396e81279c260c8a, 0x54e70dc267845553, 0x4c6d63d74e88a3cd, 0x2303de3d6e1ace07
        .quad   0xbe690e276be52e9f, 0x4591138e1a81a4fe, 0x38ddc3d5a9594202, 0x7de724a1536e91a5
        .quad   0xc5f3b95acfc7bcaa, 0x6badde31dbdeeade, 0xd38abd6d732825e0, 0x5e266971ca50b8fe
        .quad   0xa94decec4924e68f, 0x94fed6489038ba01, 0x1d2a8b97ac4f7f6d, 0x6686b9ee8ac79607
        .quad   0xc0385cb69d7408d3, 0x6aa156055fd7c97d, 0x0ef06495321996aa, 0x5aeb5a2a3d8c1f00
        .quad   0x1a994835ba000be6, 0x95d6248f52552886, 0xf301d09a0a5befd6, 0x27d63c1963f6ffaa
        .quad   0x23050e5ce29917d1, 0x2afbd756964c6bf9, 0x4ea0db669138894e, 0xcc1a6984f49fa362
        .quad   0x9c6125537e87ef15, 0x1827fe4337b1f676, 0xab7c04fb2de7cb88, 0x0516a65709883bec
        .quad   0x8f0650d9ee4849e6, 0xc85fac5ec23e6bd8, 0x2b2fa06b8a30299d, 0x8ab72ec8f03502a0
        .quad   0xb061c065fedef796, 0xffb49a4abb366165, 0xf61c34e4e0557857, 0x9b2f6ed7c4147c18
        .quad   0x71bd0179f0ede692, 0xa51a5cdb2e409918, 0xb75e223893a4d290, 0xf4b98351fcd39e49
        .quad   0x0b8b911c6afedd6c, 0xaaf6e08e817e9737, 0xd38c4338687d7a7e, 0x8e93dd0a16ba0a12
        .quad   0x61d52a9e426c74c7, 0xd4874d508a45f1c1, 0x7a1d6d1a39239263, 0x9b49a08b6429204a
        .quad   0xd90fc63aacac3160, 0x12e7836c046d8382, 0x91aa270572618d16, 0x9f1ab5c99be80718
        .quad   0xe065502d9904f6c2, 0xfe031017f71c63d4, 0x0a3260d8c8da553e, 0x8762477b2884f1af
        .quad   0x969154057ada642a, 0xb687df91009127b8, 0xa429f7bd1b5e2dd0, 0x1f15254750a14cf9
        .quad   0xddae9699976b0305, 0x0a458b45324f1bea, 0x6e9ff3cea205546c, 0x7e823edb62361426
        .quad   0x39e1990602d1f598, 0xe665b507b7f6919b, 0x92733a9411da6091, 0xdc5667eb7ea0563b
        .quad   0x993d40e1f4d14b3e, 0x1dcd8da35c7448ca, 0x81cc6ed3eeec4443, 0xd2038822a74f9d24
        .quad   0xe3e7a8abef08fcf2, 0x63f9eb98fbf4370c, 0xd3755a05979514b2, 0x7ca3dd3d968e95b1
        .quad   0x882b3e2dac42debe, 0x31816d70bf6aa507, 0x285b3b1fcdef4c28, 0x4b17c14637dc7b80
        .quad   0xb2e7b7b723965f4c, 0xa29b5c91165b3c2b, 0x8a7a81f932166857, 0x6210d2fed6b78fbb
        .quad   0x5ee6b183a2c1f6d4, 0xfcd1009e6579d663, 0xefb30ac5e4cdc4a6, 0x4c421558c670506a
        .quad   0x479d464823de8ebd, 0x37ce1b2f6b118e43, 0x215c9dc5594eb6fa, 0x3e59615acddbf52b
        .quad   0xcd3ba55dc8dd8243, 0xbd18ec29764f34c9, 0x48075064607045fd, 0x9cb11ae62e214681
        .quad   0x14ea7ecdfe1efef9, 0xb9b8e48df9a4c3f5, 0x1f34c479710ec688, 0xb8ef6b17c7c7b9be
        .quad   0xc8189f3f5ccc4813, 0xa3641ce53b187f1f, 0x1edfee277c6a692b, 0xb0921df9c96820dc
        .quad   0xa2d06bf6d766c4db, 0x4d4cb27d9fc9555c, 0xd1a4353c60430385, 0x5f9f5f9594284dbb
        .quad   0x3ada68e480f3a06f, 0x9cc22e041b4aae52, 0x43ff07f0a16297f4, 0x56d3e21139ab75ae
        .quad   0x33d4771782f8260d, 0x769e7f79e7b7dd0d, 0xb02d09ce23efbd56, 0x6862faaf94106e89
        .quad   0x151c148ca638cad5, 0x203b0de0e93e23a4, 0x3b3504f4eea1bf50, 0x4ce9d7f50a2b91b5
        .quad   0xc7774b53e593e7c4, 0xf93ae2c829dc7788, 0xd0a28ed447515728, 0xf9d11196ce3d7f45
        .quad   0x475ab67856cf5902, 0x74641cb09b709877, 0x656e10c82b72183c, 0x26d4c7f6391c5451
        .quad   0x57c800a8befd22e6, 0xdbbb3dea4694e976, 0xe5f35ade80aed458, 0xe0d2e4c076a9d040

// Block 2
        .quad   0xf8eed905d429a864, 0x908ae1d2696033d9, 0x8f9e808d035f42d3, 0xb6c953f725539386
        .quad   0x4cb322f21779f029, 0x74599dd4a299078b, 0x730c6e1d6548eabd, 0x231495c97b9541d4
        .quad   0x2f78240e9d361c05, 0x5240abb3597a667c, 0xa73ee867ddd4a14f, 0x53e839bebd95e9a6
        .quad   0x797746f1375497d7, 0x411c6a48c6da58c6, 0xb503cba2789b534d, 0x5e91be5bd4f74a95
        .quad   0x851d13185e5cf0ee, 0x51c439b6dd12ba54, 0x32dcd383c707af53, 0xdd0b60b105c9181a
        .quad   0x4380f305e1861a3e, 0xe6a2afdb17ed2b0e, 0xd41e8900dbffde4f, 0x252dbbc61617ee85
        .quad   0xf9c5e8c3cbd62c1a, 0x6651cafce0508611, 0x30e222868742033c, 0x59ebbf33274cd725
        .quad   0x72ceb104b9649a9f, 0xcbb29f3defdf1f86, 0x5f16f2d122283b68, 0xf871e1638c4d10e5
        .quad   0x21e7139234477e92, 0x7d5419de3288d303, 0x2ebd410739e8231b, 0xb113f09cbc0269e5
        .quad   0x2ba4735a1c421ab4, 0x29e743c2d53e1148, 0x7bac37494a85de0e, 0xc9c4c482666b564f
        .quad   0xfd20f1a0cf743587, 0xffeee04a5e66529d, 0x73e1db954d515efb, 0xe7afe60beeb5e962
        .quad   0xdce069369be35c95, 0xf17864143e23b7eb, 0x018dab95b88362b6, 0x57195dcdedc7bd73
        .quad   0x4ac4954a9b37ca8d, 0x328feefe48d61976, 0xa338cdd91a8937be, 0xf7274781c12e9de1
        .quad   0x1c565aedcefd4a79, 0x49949c1f516ed03f, 0x1e996eb6864c71c2, 0xbacc6217a9db36b0
        .quad   0xb6da5ac78e9978f5, 0x9e270a1e7e0336c6, 0x3c19bf858e321fe2, 0x1bace050bb1640b1
        .quad   0xf22cea756607a10b, 0xb74a6411eb00555a, 0xc266e0779fa39080, 0xff1400aaa6680ffb
        .quad   0xc8a1daee10b880f7, 0xcc973bdb00ac7792, 0x403514d55927ab4f, 0x4417d7121e88b2cb
        .quad   0xf6c627c55c443467, 0xca6094dbc9bed435, 0x6a878ca35344b7fc, 0x2302f92c5126f4f5
        .quad   0x4f1231eb2417dd00, 0x1a40284a2dcb485b, 0x978ec93885aaa029, 0x0cbc00cfd882c1e3
        .quad   0x3e777580827a7045, 0x5f682e0ec90706c2, 0xacdbc5f3ae7aea4e, 0xa850d6fc5f76a77e
        .quad   0x30a0e135cba188ad, 0x20ff5405900e6156, 0xedf519b1f37bc474, 0x9c7fe72caa19f8ce
        .quad   0x45ae2bd33c0f4d6f, 0x4bcf36e935fe6169, 0x7281397a704c986c, 0x4a39da817a23bef0
        .quad   0x44d2c462b1ad2fde, 0x7b365039db8c3a87, 0xa4924e9bcced09ad, 0x421bc936f455bbe4
        .quad   0xbe9a2982afefbd61, 0x696173b29b0ab5e8, 0x19bec6bb6bc348f9, 0xd7fe09e68ff8f390
        .quad   0x8fc17dc2dd941d6e, 0x52883e36a7712562, 0xce8ffc890d60c5f2, 0xdfeecbb3fa2e9030
        .quad   0xd4c58c721973e05a, 0x5fa255c8b416e356, 0x5a3f7a80a7c52096, 0x9214b8c9711726e6
        .quad   0x59dad0de979cbb9e, 0x37a6984a704f6ea8, 0x055840d14524914c, 0x347c6f50d46d9108
        .quad   0x15864a6660150da7, 0xe7593c8f4aa1b41e, 0x9a83d9558d9ffb0c, 0x63f0afe6390a767e
        .quad   0x7a3f04fd7d127136, 0x5bde672632734403, 0xad015c9ecd0ff2dc, 0x3461dcb49363cdef
        .quad   0x6a7cbdfccbca4e19, 0xe53502e0ab218436, 0x8a1324eb55243738, 0x6db4aee46903c937
        .quad   0xda6ecf125fdaf660, 0x3fa4ca5039857d3b, 0x68e51062823d3028, 0x225d05dcbf40d03c
        .quad   0x62ce0e0be4002d0a, 0xc64d52b7082e3acd, 0x4152e666e3097a81, 0x15740ddd03d2b954
        .quad   0x6a90129fb5970788, 0x72476c49633c9aa7, 0xd08b887ab3d3032d, 0x357334166ab4f1ad
        .quad   0x2003302caed3252d, 0xc460582513e4c0db, 0xcc4decc3cb8062d3, 0xcf43821b1916ef4a
        .quad   0xd3ac85a351921fbd, 0x5d39f9b2d912c9d0, 0x5f9f45e864e66cfe, 0x8a42950d76000d19
        .quad   0x3ac85e44113e74c2, 0x5ec797c1b8122c66, 0x37cf21dc723014af, 0x634f5cdcece22c3e
        .quad   0xe8aa892ba167e2f9, 0x7dfed0a721565fb3, 0x46d25d8656dfe11d, 0x6caf98fcdca32c21
        .quad   0x25a6d4bbb07f3306, 0x0524b70f21914b5f, 0xb9e18f94a87d8cd3, 0x98c9507757ad8619
        .quad   0x82a439ce622a6fe6, 0x7a95dbaa9d445993, 0xedee67cdd9934228, 0x35ac122c85c39e2a
        .quad   0x9a078085b4105ffb, 0x597a8aeacf3c12b2, 0x5f8d31210d7df2c5, 0x31b49a3533a145eb
        .quad   0xf2df342bbfc7523c, 0xe3cdc27ecd36e294, 0x3f3508da0bfb7995, 0xa8e4da4955424f37
        .quad   0xc46850e9fbe5e6f5, 0xf7fa3816d522bd2e, 0x71bd70a29be84ddc, 0x304aed667cdb252d
        .quad   0x331bdf44808bc079, 0x8d3fd8e0b77b5cd3, 0x873a51528ce51e3f, 0x63f87e11d5ae4786
        .quad   0xdf992100d5a73fb0, 0xa4786d7a41e86529, 0x15eff0ef9fe978e5, 0x94f430ebc7f1ea8b
        .quad   0x8cea06525a4ddc95, 0xd05f6b87c61058b1, 0x97af474c89919c6b, 0x9204ea2d4d472a08
        .quad   0xc65632af52cfa2c5, 0x71b8affd3b4a8447, 0xf22a4ef1e4f0185c, 0x54ec6bfa40f1e494
        .quad   0x40fe1f15147965b2, 0x41322563a35e1021, 0xb417836159c48b72, 0x512bdbf58b180913
        .quad   0x3238896bcb23471a, 0x5f79c17878aa70d6, 0x083095f2e4b401c2, 0xd4862a2b2cb3256f
        .quad   0x3915d13aad1e0e67, 0x9962e4b51386570f, 0x8dfae543afe6705d, 0xbe5667a84458f4fc
        .quad   0x126fef106a82df39, 0x9666e28f4ff052ef, 0x38d568e2993251ac, 0xd9031b0bccc7bd6a
        .quad   0xf2dce423c44e3bdd, 0x311e1020162b8c73, 0x66c263f8e0d7fada, 0x3820248d7d767e64
        .quad   0x77cb4b988422ee5f, 0x2584faaa7bff7148, 0x9af677ff8debb863, 0xa33a2513322c6cab
        .quad   0x659750c14d05b4fe, 0x552f07cd0f818f7b, 0x7063d24f8ee231e3, 0x2ab98638cefad2e8
        .quad   0xc3a539e298d5090e, 0x9c875dd4703af86d, 0x40ebfc4e690e076f, 0x648aad415d2c8fa6
        .quad   0xac5eec390b4f5a58, 0xb3ca51ad91b58586, 0xd0b4f06dd2eb576c, 0xd4c9678e891bda49
        .quad   0xb92a72930135af18, 0x4a991a44c9dae02b, 0x4519b6ef7c82b177, 0xb32fa24608846ea6
        .quad   0x5672f71273978d9d, 0xbab912dc3f2c3ee1, 0xd8fdc042804bf723, 0x282eec9ca08b89fc
        .quad   0xb3700e472b98fd82, 0xae3794214794a2c5, 0x516ecec05ac948e8, 0xed3ec431f3f26258
        .quad   0x4e426daf6b2d496b, 0xa8121e614feb16ec, 0x20a1a413b2436efe, 0x4a1941e44305b489
        .quad   0x30d254b45208e284, 0x782cbd6664f27ad9, 0x05b56fa92e3a7390, 0x8222e57b38c96ae4
        .quad   0xbee730118fdff4b5, 0x81b757d10b51f14a, 0x29208dd3a34ceb4d, 0x183b4005001c3b12
        .quad   0x1d4a3d9a7f36ad06, 0x924e4a9e1362873b, 0x7d27a374511b0606, 0xbd509e6ac16fcd41
        .quad   0x892082ddca532eb1, 0xfa11f8467549900d, 0x7a9e22c9df1db533, 0x3c74ca74ffe1db88
        .quad   0x0e5f24d91a324b90, 0x006eabf8a547ea1e, 0x07d3750d7545ab5c, 0x52999169b7591777
        .quad   0x6344e18e01756eac, 0xcde9edb45f9b2891, 0xd7b483427dc95781, 0xa36dd0e9dcf65215
        .quad   0xe96ee410f2040e64, 0xdbb2e6e746763bc6, 0xae1a3a6853b2dc9a, 0x18e059a0cad3d3cf
        .quad   0xbaf4ae56d0f131ce, 0x45fadf04360175c5, 0x2188fb556cfa395b, 0x4ef00fbe8d50a416
        .quad   0x631d55b83d9309b1, 0x7d625c9b11ace313, 0x3c91c2473dbc84c6, 0x25eb1bda986c0ac8
        .quad   0xc4cde549034ff56e, 0xcf3594c2fbfeb8c0, 0x35e0c0e542233e9f, 0x9a71a2c66942d307
        .quad   0xd23c86f38b5dda46, 0x38e12356822f842d, 0x235537793df3e285, 0x9ec0a21256cb503f
        .quad   0x95a7976392272afc, 0xa32a74ba5e6c9667, 0x19ab870cc3504793, 0x2e501fe50ce41c16
        .quad   0x11a83af29c1f010f, 0x6eaaf3b65c219f2e, 0xbc86a1c5f4c5330a, 0x7983a0ba146d2004
        .quad   0x1c24edcead72300b, 0xfbcbea54d057a69a, 0x490b16fffd2e63b3, 0xe2c0ba80160874cf
        .quad   0x85f850403b4ccb6d, 0xb653036fe10b369b, 0xf0b33a8ae32c7952, 0x82031c4444eb75f4
        .quad   0xade536a265752e58, 0x4524cf9240eb18e0, 0x85c36123e2a350e8, 0x98ce637b4e5b0bb6
        .quad   0xeca6f0c68b5e24ac, 0x63dafb064fd0382c, 0x56d68571455aea2a, 0x25b8bca09a804a27
        .quad   0xe53e8ff23f6812f9, 0x026447e3c2bbc032, 0x6bba30bda4b67b61, 0x253447a9480b1c91
        .quad   0x3a31b459178a83c7, 0x0c92d263378fb7fb, 0x618bf3b187038ed6, 0x51055686399d7c74
        .quad   0x0040e2fa7d0ad9f0, 0xefccbe206d36f123, 0x2cbbeb5ff939cdef, 0xdfb32e40c4d2be14
        .quad   0x59f48ab1b47fa06e, 0x08938136b60a8599, 0x1b747c46f02fe003, 0x6028924a60ff40fb
        .quad   0xf4f04f8f99e266d9, 0x70dfff409c8a4dd1, 0xc541d747fa5497f2, 0x645551076faeb067
        .quad   0x882d9d40982889c2, 0xa20a63a970442101, 0x2f8296b8d4ba4e4e, 0x7e8116478e3f7a71
        .quad   0xa5b50e7c4b9bac9e, 0xc1ebd00ef1b4ee40, 0xc87a5b464516ef6a, 0x3061ab42c98778fa
        .quad   0x6692583752cc79b7, 0xa78b6765165b54d6, 0x6cd285265039aab3, 0xf7e4d1d33dd7aa7f
        .quad   0x010f0b15d178af31, 0xab0e38fe0eeab8c5, 0x21754ae5d576220b, 0xeeda01ddf709b6a9
        .quad   0xf47fd1913ef29b64, 0x9a7c7d7d9ed7507c, 0x3fbc76e8a92c435f, 0x14909d57ae5396a1
        .quad   0x350ba11f47394817, 0x4526019abc4ed64f, 0xcd792140eb345432, 0x95dcaad974c12042
        .quad   0x8641d3f8a7cf00d7, 0x8e1e338930027eee, 0xce1e515b61530a7f, 0xe198dda927eaad2c
        .quad   0x19eccd023c8b1214, 0xb490f600681fc834, 0xa54da3d91c6a0fa0, 0xb3e1dad485d47c4d
        .quad   0x82fc0c79902365c4, 0x8c35c68f5fc2c1db, 0xd3af305b00c34716, 0xb4cf2993021301f3
        .quad   0x4a13b11c68dbc80e, 0x3dd791f0820bed90, 0x79b79eafdb143135, 0x42a19c187a782b21
        .quad   0x6f01231afa5786fe, 0xef7669b722bb7615, 0x109b08617772e508, 0x4c627d27c175a1ed
        .quad   0x4f9fe95b2f0acead, 0xa96802eb234612e7, 0x527f45be9b82e27a, 0xde98e44498b7a971
        .quad   0xe0b4fe1c650df6c6, 0x1a65080192378003, 0x5be9ecd50704a5e2, 0x8781943de1824f94
        .quad   0x4a743acf319ea50a, 0x80b3fc2d40cfeea0, 0x72fe78b5974c8192, 0x8eec507ce76186f6
        .quad   0x10009d23151d2c00, 0x8f4a3040b69399c1, 0x4bcf64c912bb0bf5, 0x3847736d4c607b6d
        .quad   0xd7d4ed3d2309722e, 0x73065c0313ad46e6, 0x98cc397f0089e466, 0xced09185f0ce1a02
        .quad   0x816c8ed4015eb02a, 0x268f5b2b20706467, 0xdb6ff099c8f25bf1, 0xd2951ce2e5af0adb
        .quad   0x6f8be94e300842fb, 0x142c9f38dc527aad, 0x7ca4d378994f8984, 0x594cb69db56bbb41
        .quad   0xb446be4e5651690e, 0x1069eaf4abdd2783, 0x0f0fe45c0435239d, 0x0cf7ae063b1e296b
        .quad   0x961ad37ec8447747, 0xa425f68ba4e1e652, 0x86f9a1e79174d558, 0x53cd06ba90ea3593
        .quad   0xbf72c859895d62c5, 0xe69d08d7bfd331fc, 0xb9405cc8c42307da, 0x992868bb22e75d50
        .quad   0xf7f2bbf5ba5c631d, 0xb5144abace2bdc73, 0x974e9163f95b0a2d, 0x51aff025ec3d08e2
        .quad   0xef4d8b3db11691d6, 0xf3e4a54e3a2fba38, 0x85e72775f432d563, 0x2836d3c83d645735
        .quad   0x48b2f093374a7eaa, 0xd12b873641e44337, 0x96f8b8243a0ecafc, 0x03aa8f31e26ff546
        .quad   0x25d678c428d3c11c, 0x8cf75c33e10db4db, 0xf00dbff12e2b8f58, 0x23d65b59cb08cbab
        .quad   0x648e6f36237ba524, 0xe258a110c8402998, 0xcaf5ca92abd8a2c5, 0x7b7234708201840b
        .quad   0x288e6a2dd0a5ca97, 0xf8aae11c24bbb31f, 0xe8a8b9c403f2657f, 0x5aaaa81131e5f7a0
        .quad   0xd33ce998c18e32b1, 0xf019929ca049e8aa, 0x72646bb04acd553b, 0xdbab150edf4a01f2
        .quad   0x63ea4549f08d75d0, 0x259adc2f170aa83e, 0x6e6ba99f01645522, 0x5a018af99ca48f26
        .quad   0xc211ed6c6a4f055c, 0x8d0e05daf74ac633, 0xdf05e51fef0596e3, 0x3ae97f06bc9a1ad1
        .quad   0x3e0973e78fb9aaab, 0xc4f2206b99b6610f, 0xb2af661ca5339878, 0x4dc2a807a5daa4dd
        .quad   0xdebf762490b3c0e3, 0x61b04b180e5da65f, 0xd10005ef2b8f27c7, 0x0eb2928553dec7d4
        .quad   0x6ca41a1c94377815, 0x9e658da991d10b93, 0xe7abb2837dc09c69, 0x3ec178965e743b8d
        .quad   0x59dab2c9b35b7f4a, 0x1cf6d44170f08e7b, 0xd276a095f60120ef, 0xfa9922cba2eb13e6
        .quad   0x6a4ed2a61d624083, 0x02d071c7652a0fda, 0x53289230825c0101, 0x154f5c4e1a885306
        .quad   0x662d2230d07aa051, 0x6a1d8a03c09223df, 0x5a5a2f156f3ed464, 0xb6e964396205099a
        .quad   0x6d063443e94d51eb, 0x32048e3aca4ea33c, 0x5d52b181ef69abde, 0x7b933fbeb557fb2d
        .quad   0x1c8dff383064cbfb, 0xe7fdd344494b2fda, 0xfcadbe345adeb38f, 0x1fb5aa85aa735970
        .quad   0xc159accfae6065c5, 0xa8f30faa044660c8, 0x575058591d818ad1, 0xe5a90d5a82e3e9ca
        .quad   0xdb199a99af4ff014, 0x336310d55583e2a8, 0x452ddaab55b21d66, 0xfb8d23c0e1524a66
        .quad   0x47d15dc14dbefdbb, 0x36bfca9fdff2805a, 0xce420c8b4e3c6750, 0x5d63009609acaedf
        .quad   0xc310f2bccb7d8c7b, 0x8f817933913b6875, 0x658c4f27755aff9b, 0xbf779b6f1cc47286
        .quad   0xc757f8eb631373bc, 0xdbfe5d132c80a868, 0x415dc06a5ae89975, 0x41a53f9b1242df64
        .quad   0x96904a8ecfdd7552, 0xff9f6c88fc095de3, 0x4ec3ee942f86dafc, 0x1b7452aa61a2a86b
        .quad   0x09d0ce0defc1b6e4, 0x36c5cfbf36604b7f, 0xda3f2d1bdc33520d, 0x88962984d4c23b51
        .quad   0x3c31b75e6d5423e2, 0x2480296d95ed6279, 0x632173531d87228f, 0xc56b6ce996ceddaa
        .quad   0x3235c0947f85d461, 0x9b60596d13750942, 0xe898b6e24249c9b0, 0x47fe27d36ab825cd
        .quad   0x18633b35aea5f1a9, 0x396ccab2acc8a9ac, 0x1ede862e592b6ef8, 0xd58f713afcc4a529
        .quad   0x1155be025f4ffe37, 0xf5c6aaea6a20f534, 0x4fc8cc159fbdcaa1, 0x3bdefaac95b7381a
        .quad   0xacd520b81fd4de26, 0xc17cd3a59457f8c3, 0x94464be5fc8fcc2b, 0x331a888cefb81553
        .quad   0x4e6053c8495401aa, 0xb488ed134727928d, 0xd587648fa793b250, 0xf68eb70bb7fcd19e
        .quad   0xea029a991477d129, 0x4f2687aef3a60fe9, 0x93901d8010fd78ed, 0xbd2c01e1384ae491
        .quad   0xe9d84bd9ee048da7, 0x4abb49b4ddfecf5a, 0x105a49d461bd29c3, 0xe5426800f5c2e30c
        .quad   0xb8035096631c8139, 0x655212500f330470, 0x544de6a45df369bc, 0x4bc3ca1a00fb75b1
        .quad   0x6c18e101b376b131, 0x929cd94c948e5dd9, 0x3fea80be198e69c5, 0xf93db4acdae72573
        .quad   0xf005cdcc517b4efa, 0xbb4f42d7d2c4ff58, 0x8b9e1c513755f26e, 0x08316c574ab6fd31
        .quad   0x3ec0022b9062126c, 0x6008cb1935978c9d, 0xdcd93f7da834c5cb, 0x72ad1960858e45db
        .quad   0x033f5188c148a249, 0x8a6d7ae8f724078b, 0xa371381d87850e82, 0x5c844dcd578ade1c
        .quad   0x4861a6189439d02f, 0x6d5f4d9507a0df2e, 0xb98de4961b772c39, 0x92a0eecf6671502a
        .quad   0x27ace0b13735a848, 0x88b0f9fcb54607e4, 0x873e5b2015a313ed, 0x210f6c3050522ff4
        .quad   0x7ea90298409739e8, 0x3617d1c79704a0f7, 0xde88b832dcc91df3, 0xd1f254c82e0e3e88
        .quad   0x9858ad14b75df23a, 0x185ed734bc6f210d, 0x414c9b39aa951626, 0xfa4fa82090b55245
        .quad   0x0f55a2eddb70b9ca, 0x97f508a91af225bc, 0x012519030022d379, 0x4aa7a4561ddf38fe
        .quad   0x71aa1ca0d5bd0e02, 0x85434d2d3e6e3e6f, 0x9271d54b7f806b2e, 0x4e345d5be74d5a6b
        .quad   0x153219720f157fa0, 0x1e980a551ce36b97, 0x714bcf4085cbfade, 0x0cd78768644d79f5
        .quad   0x0254b1234f41b71e, 0x3cbd09ef640a4994, 0x960fc5a597649b98, 0x939930c150dc7b2e
        .quad   0x83ab998720ce2e10, 0x3c89c95ac9a37e15, 0xd258d4c3c3c9ca14, 0xd294299ff44af936
        .quad   0xcf2d3d312dc070e2, 0x8e8591d22c5e3d31, 0x70a2555db33391f0, 0x657956d1216e66f7
        .quad   0xcf14eb6a06ee2593, 0x7592f38d836f8592, 0x940e555dcda1d171, 0xdd88647c103ecaa3
        .quad   0x510f9fc228917a3a, 0x9ea7309d5bd58144, 0x121d8f5429585e61, 0xf268ef843b6b914e
        .quad   0x51d587c4726318d3, 0x81df303bc318757d, 0x752fa5abf60554e5, 0x4c3b105e2aae70fa
        .quad   0x1fd55df9369b3d32, 0xefe4877f7f20de10, 0xe59bc2653d6e9d71, 0xf94f23d032310a26
        .quad   0xc0d9da270787f8bd, 0x41f36ec6abad878a, 0x0afddcbaf869ed5a, 0xf5457b0a9af67938
        .quad   0x2687bb27c6802919, 0xeddc9e8dd1cab7d2, 0xc0f1d708cef36f60, 0x9e2cc18fcbeab34e
        .quad   0x5822e5e7b3abda9d, 0x0391cc5d187dbec8, 0xd3798aa627196790, 0x0d37583ea7204459
        .quad   0x18d902ed859ab10d, 0x8c36088ed153e144, 0x4d2032a1c29a17dd, 0x8a5dea0c8022bd62
        .quad   0xbcf9d747389fc596, 0x1c7690bf54d231a6, 0xff5420dbdba6cec1, 0x7696bb27dd35857a
        .quad   0x320ff662d1252de5, 0x82fbd283ea44baac, 0x8ddd73749255b54d, 0x4db8ec2ea30a5262
        .quad   0xcb5088bff5cd7b0f, 0xac1701ffc10265ed, 0x7ddce923f63f0a86, 0x83a86603640a7de5
        .quad   0xdd394509381ab686, 0xc562b3601becf830, 0x3b6fd9dd0963b591, 0x14dd98a2c46bd2c5
        .quad   0x32dbdf41403a4ef2, 0xf81ac6833782468e, 0x523a5b29b96963ee, 0xc53e8200dbae786f
        .quad   0x2e9bd7cdc6a889ba, 0xeebaa078dfde59b0, 0xdc18448eecfc5c86, 0x5a602f6365262be4
        .quad   0xca35c60bf4fb744d, 0x40934d84293b7cf4, 0x931fabb3dbacc841, 0xa3b88ec4c039e27a
        .quad   0x6320f46e3eb38d26, 0xf7dcf66d5f81b26b, 0x4073d95a2a3fd08d, 0x60601a2400a5920e
        .quad   0xa6ee1a11cb2edc76, 0xefe68a462fd57c7d, 0x0dd31e4b2809aa86, 0x98dac45ae475cb75
        .quad   0x6feed03fe254507e, 0x860a517d8d687b96, 0x7e15208cd7ee4d45, 0xc4c43720718a1091
        .quad   0xfbff6b999c18381d, 0x6862331e99f987b1, 0xfa349098376ad225, 0x354125c783f53277
        .quad   0xfda70d50b38a7a06, 0x6af7253a50b03eb2, 0x1d57e32d89a58bd0, 0xfba217b115a7cc68
        .quad   0x88e44742697fb38b, 0x7de65cc250edefb8, 0x4ab69e90baba4fcc, 0x91e9147d4625386d
        .quad   0xa43849c2a878b814, 0x55cc118dd9c6c07a, 0xb9570c9932da2d24, 0x2b123a6dc965fb09
        .quad   0x859b8fc359b2bd7b, 0xe91cc967df64b3d1, 0x2339f9932255b8b8, 0x242ce1abfbeb3321
        .quad   0x5963990a94e7c095, 0x49b8db1e5adae28d, 0x9d9af7ddd68fd6d6, 0xb8fe06bcee61e36c
        .quad   0x1117835af7706c0d, 0x0921897f283ac49c, 0x091e40a2359541e4, 0x89f7235e20f5b9d9
        .quad   0xb0ced7b198659c19, 0xd8180fa736c73fdd, 0x09aa48f7d9ed5253, 0xf599ba15d613856c
        .quad   0xd74c0ecea4bd845b, 0x7eb999f26a080684, 0xb576215719087d90, 0x920cd42d16a112a8
        .quad   0x1a996e19efc75b00, 0x5fff1b10afef9cab, 0x61aeea382c686bc7, 0x9ca860d405b61383
        .quad   0x91f3e7ed3106faa7, 0xf7b0ce2cf1e61b4a, 0x32980b619b4ecb94, 0x15e56f039fd5ffc8
        .quad   0xe7b68e942478d48f, 0xaace67851d40ec4f, 0x159e85e3607b679d, 0x79b609d1cc3b7552
        .quad   0x9847fc8819637210, 0xdd8ea796685d98cd, 0xa8790ade6550cd86, 0xb311cce08e56a1d4
        .quad   0x4eee843b58a1cb4d, 0x2f1d5e9fbf8d8430, 0x9e4b6dc4f38a05e4, 0x1a9f01772dceb830
        .quad   0x34c9b3767fa5a552, 0x076d0619015de40b, 0x4eb23a09b25214b3, 0xf7cac6cd7ddca0d7
        .quad   0xc1753ff4ca9b5542, 0xe10966190d15487c, 0xc3cfabc36b8427c7, 0x9f6d2be5395dc115
        .quad   0x4298ab95d3a6f798, 0x9b3b7b7fce3b393e, 0x1029fa6abe8bccd6, 0xdce2d1cebc82178b
        .quad   0xce62bffe27e151ee, 0x03358839d7220860, 0xb1f35d14edd0c391, 0x564d35de7b77268a
        .quad   0x476eabbeba51529b, 0xec7b4c30c3c2be75, 0xbef8a2888ee51a37, 0x3f8df5429e2f14bb
        .quad   0x423a860fc1c9e4df, 0x864e111cc7de892e, 0x75535dbed778bf2b, 0x024941c4356da0be
        .quad   0x5dae668fbfe50b78, 0x87852229f1a50ce6, 0x03257c9e76279cf7, 0x0e57feec5346bffe
        .quad   0x78dfc6243d403f20, 0x35076523a16fbe32, 0x7671e3272022f83b, 0x2ab0995ac3dcb326
        .quad   0x06f94dd0943edf73, 0x5b871c8cd7267364, 0x3c061c4cf676b508, 0x8cb0dd55c9ac7143
        .quad   0x6c18e8eabc115c1a, 0xc26ddc60dbaab131, 0x84b41a2eb4d90e8b, 0xa1cf401503bdfbde
        .quad   0x0f8024358a51f60b, 0x9d17974cd86eaa59, 0xc2f58d1b99e0f4ef, 0x8386628d4223643b
        .quad   0xf0aa7c153c288b3e, 0xca3423a0268d7130, 0xaf0a88d1025af616, 0xbca53f4abeaade31
        .quad   0xf0b9f60c172881e8, 0x093ebf3ab94cad14, 0xdcba6ba6fe656f93, 0x79891009489e1fb1
        .quad   0x82aca2975e1b490f, 0xcd031913b6835775, 0x1bcd979f7afc0cb2, 0xccf2ed55253fb3c0
        .quad   0x8575343705444733, 0x6e8c71ff70024945, 0x590302809d1e4d47, 0x8ccd8356995ca1f3
        .quad   0x73e4a8408a43c275, 0x193d495f79761259, 0x68fa989c47fc9022, 0x4ac7108e18b300f3
        .quad   0x5403db7b41b6b061, 0x7e01a0d313e21adc, 0x0dc7edeaa294279b, 0x4150a1a7260c1707
        .quad   0xf176809e1b364a4e, 0x97337dfdc17c0d2b, 0xa9c894c6b64a414a, 0x1226bd57b50d4c62
        .quad   0x7a61f30331d28dc1, 0x1e5dc90c7436cc46, 0xc2da78c12ee73250, 0x5bcc1dc7934021e6
        .quad   0xfc0d052cef3d79eb, 0x59c63961e21a75c1, 0xbf0b4bf58cc873f5, 0x47f12fa907b9bc00
        .quad   0x31d41cf2f894f72b, 0x92b0bed138f9c31d, 0xcf748c6f978b6165, 0xb50ea8bf7700de11
        .quad   0xe9743f7a230ec6da, 0xb1004209e1f04e35, 0xf53d45a5128c76e6, 0x0fe70141945b8228
        .quad   0xe9c3c1b5772ff9f9, 0xcc0c10c1a4864ef1, 0xbf41cc0971e76fdc, 0xb521627c6e3fa7c9
        .quad   0x63397cf6be1a51a6, 0x480554a4c6acfd79, 0xf8670d8a7e7ca833, 0xd71d15a1b6ef1f3a
        .quad   0x016845c7fc0c1490, 0x6a3665037d8da979, 0x656956786c189bac, 0xb727b7d655eb86a3
        .quad   0x9832f9e1e5bc7807, 0xde49af4be7361ccf, 0x8475b6a5c6e13235, 0x97a5d7d08f80857d
        .quad   0x14259abe0fd7a581, 0x4051465f7d296f96, 0xa7d1049db22d1e51, 0x042d4282ef25418d
        .quad   0x13e5c6200974d0a9, 0x359792dbddd85d21, 0x8c1430bc11f100aa, 0xe12ee94be0140f23
        .quad   0xb87eabf2e8d400ba, 0x3abb8aa4eea92370, 0x611bbedacd319843, 0xb60d6d9ab2842cf1
        .quad   0x0468ae0dd2a3cf06, 0x43e782dbf0e53790, 0x6cdeb009e69ecc21, 0xbd69d0a0f09ceec2
        .quad   0x11910da0085bd052, 0x3a48c74ae2e9386c, 0xe6188613fdd87b08, 0xc7fc1b38b2a58741
        .quad   0x2ffa56676f785490, 0xddbf697e2b1a584f, 0x1f7751304d2836d4, 0x870aaf71b3d8a83a
        .quad   0x539333d5f2cb260f, 0xd56e3fe66c7811f1, 0x26c394e3bd96f0d3, 0xd1a01091836ba98a
        .quad   0x3451b08a6eddccf0, 0x127e1380c1d6e435, 0xc627d4e07f2ad763, 0xb6a064fb03901ec4
        .quad   0xdda860e3decdf10f, 0xba96fc3a10728f8e, 0xb35e770ff2e3b812, 0x27653ceb553bf209
        .quad   0x68ef8742e0b83dbb, 0x6efce92552c6d553, 0x0493741d923430da, 0x3d182aafcd608b7d
        .quad   0x2e076b8a048e413f, 0x943c7f358e7efd2e, 0x7a9fa0649f79a333, 0x9d79f8b25f17d051
        .quad   0x5fa44f6aa38fcc84, 0x3f2faf0955d887e0, 0x9c0639ac8f4d8770, 0xb65794a032f17fb3
        .quad   0x2ff3d18fa43d7332, 0xeb742120309afcbf, 0x7439997d9a444bc0, 0x9d9159b0014cfd70
        .quad   0xe1970d67a944b2e0, 0x790dc2c050e546ae, 0x9801b66c3867cb96, 0x060dc3a9de586c81
        .quad   0x05f2174ccf09c57d, 0xad6bdcf88756ce1b, 0xc669f40328779a19, 0x295b89e4a6fbb4a4
        .quad   0xd303acccf5394302, 0x7f0e40b9b54bc0fe, 0xc3ef23b4ef030aed, 0x3446c0c29b226cf3
        .quad   0x62e3c7843b7727c8, 0xc7a0e2b6fcb4d3f5, 0x5776a5cc7d9eed4b, 0xe9e0b57d129e3af8
        .quad   0xaef66e5f12e69556, 0x4aadaff91dcc3659, 0x13a3410158d517ba, 0x97adcef739b3f18b
        .quad   0x008d795b9b61b2d8, 0xfc7cbebb0d6ea3a1, 0x8bcb10ad86ec2e5c, 0x6a3c7fd5564a5f2c
        .quad   0x1b04fc95af850c5a, 0x0ac5cb8d69500a0e, 0x4e0b60d5e4904f41, 0x3e1c1d8dea680e3a
        .quad   0x74da038d40263c50, 0x370427e3307e0c1e, 0x82308e69f4f77d02, 0x1c5dc94d97d95160
        .quad   0x6ededc0ad7da3dba, 0x4ec6a7ceda22d295, 0x82f2a8c6f5965b4d, 0x8bbbe6c4d1c80b4f
        .quad   0xa189d8e73a5921bb, 0x6844192a7581df9b, 0x4985fad30bfa6aae, 0xb5a7b94cac4bc991
        .quad   0x63f3149fd8082543, 0xd99c271389f17cb4, 0x112f75ce3866a096, 0xb77ada23a8f9a727
        .quad   0xe9d95d341f943d9a, 0x2a41c453cc72ad3c, 0x9d016131233081fb, 0xb8e227aef18c7cd7
        .quad   0x43b0bd7e1c4185a1, 0x1927fe7026e85267, 0x3eca4ea8ae421749, 0x74924d185b4f2be6
        .quad   0x07ada2b5a2bef654, 0x0720562152035a5f, 0x8c87c47beb2271f4, 0x21238f16b8600a38
        .quad   0x0ea0d8047d08441b, 0xb5768ede5ac538d4, 0x39388ceef8be115b, 0xc76d804010d6a951
        .quad   0x72714ab9e9070ffa, 0x5f2ae18709b8d58a, 0x649dfa80e33cf2db, 0xf4a5510bca33394c
        .quad   0x100d5b06e6cb34d0, 0x22149ddb936db1d0, 0x443ef61f0c27f3ce, 0xe73c30f19082e73c
        .quad   0x51bb8faa4d24ef51, 0xb16ec81f2a40a590, 0xc9e0793d90f38fd6, 0x129685aa651c1dc9
        .quad   0xc371537acd053bf0, 0x7f680cb9e58750a1, 0x9faba3dda33e82fe, 0xa074debc34b119ee
        .quad   0x2cc51954e7d89157, 0x0f72367a23666769, 0x89001734858faca0, 0x558c93e442d1e178
        .quad   0xd720a78ca2cb0da4, 0x9cf6b4364ecc42c0, 0x113643a92668f22d, 0x0284986afecb02e4
        .quad   0xd19151fafeac0d75, 0x7ee01b7aa154149e, 0xbf928297c73ad77b, 0x299933e7cedc4f3f
        .quad   0xce82efb18eed0abe, 0xbfe40a66d497be7e, 0x3111a652a50db35e, 0xbeaa5c11203779a3
        .quad   0xa597f54c4e4e816b, 0x541e0f6ef29f608b, 0x63251b9818d28c9b, 0xb989479e24a010fd
        .quad   0x8778f166060f0372, 0x60c6230e2e2f7879, 0xcbee14e0d6e048bd, 0xf1e4590cea4b6975
        .quad   0xdd8cb7f3c22a81c7, 0x160ec2515349416d, 0xa20dc02ea9f193a6, 0xa25f75257b3ecb0d
        .quad   0xa077243bf0ff9904, 0x5e72328b827e6e4b, 0x3ebec295f2e7f59d, 0x49309e7589b0aa82
        .quad   0x739b87564581e26e, 0xd9d2d8f86ed66989, 0x49215ccef4d4ae2a, 0x41840c22de71d538
        .quad   0xf669078cf8824fbe, 0x9b053c1aae186091, 0x1c5d0dcd1b657b1e, 0xe49abd5b58830200
        .quad   0x85afb1391009d9a2, 0x9708eeb4756b261a, 0xda7aa0fb940f6a54, 0x884217784cd57b58
        .quad   0xcd5d47cc690f0fc3, 0xcbf3a58ee0dc829d, 0x867317483ae43dc4, 0x63289b05fc42efd4
        .quad   0x6efed1993bdad1a8, 0x267b04b2c103f990, 0xe079ae9fe30bee6a, 0x1ef1e9631cdc3d68
        .quad   0x61d55d2232ada67e, 0x5d925a207bfa05f6, 0x50eb3edd89257844, 0x464474d69261de81
        .quad   0x8bda001065ed33c5, 0x97aef3a475cf7705, 0x605ce664be1dfb1a, 0xc755ea782ab398ba
        .quad   0x815a9e8be56bf35e, 0x4bb66ac387864575, 0xa0a050ad2ec6422f, 0xb02d7694549c7822
        .quad   0x46318ed48c67bd8c, 0xc428b0acaff3adc4, 0x5849add739406dbe, 0x2e4de7d7a8aa8136
        .quad   0x00b0fbe103496d78, 0xf110903e57c5e3c0, 0x73f321d05c93094b, 0x410ff56d8b3528a5
        .quad   0xe13b8017c55a1ba4, 0x22e39f5d2b51a5c7, 0x53e243d775ad6e76, 0x59027a0db7035cd1
        .quad   0x8d72c1330f39c518, 0xe6133bb47b93dfff, 0x6c6047a131d355b6, 0x4fe9a1c3d6e7655b
        .quad   0x79493ca454c1830a, 0x3c06fe2a07e75952, 0xe803dc8ce8fe6ff5, 0x906018e70803342b
        .quad   0x70e475154a5b5ab4, 0x23a4fd0352487144, 0x8688b87715527f48, 0x618a4e72415d5853
        .quad   0xa887f266333de58c, 0x1a9e7fe2a2a3100c, 0xd670dea1b2918931, 0x523ba2779b5c6ac6
        .quad   0x411f754ee2f8622e, 0x519f4129cb527ae3, 0x264b8b92116b1c76, 0xdd7695c947824754
        .quad   0xb96ecb4545debb55, 0xba69257edc2f4f45, 0xdf962e7a6a85a645, 0x690947ce5bec8d5e
        .quad   0xf8ffd17d0eb65bda, 0xcc276c03b61b687a, 0x1c18161884cd36c9, 0xddf337debb2ac44f
        .quad   0xb11b68669fc51545, 0x13222cf90facb82e, 0xd6fffd7b582a7192, 0x08d470c212d05ba9
        .quad   0x2f43cc2d42c28708, 0x37fc9ea56790f269, 0xbc090266cc356ee9, 0xf9bc5c613ba6ef9e
        .quad   0x34db019fe228c63c, 0x1159db401fc474b6, 0x4fde75a97e2be995, 0x71db1be208a56bb0
        .quad   0x604f47daea2ca4b0, 0x87dceac650697ab8, 0x1d0b0c20ac75b081, 0x67d3cdea32c26f26
        .quad   0x8619ddc4f8856427, 0x8db8a4b305196ddb, 0xf0a57d67a9eaf9f7, 0xf662d6daee9d6ed8
        .quad   0x96c55597bbb5f1c0, 0xca79cbd533c7d5d0, 0x076fd26c3fb6ddd4, 0x240c10fbef4f54b5
        .quad   0x7f580c37e9ca5a2f, 0xe99cbc91fba846a4, 0xcc7927e9668b1ce7, 0x2d6da4ec15c7d987
        .quad   0xc392db4aa05a56c8, 0xdacc18f741ce54ae, 0xe35d14cbde72e793, 0x44b987c6db5ad4f7
        .quad   0x0f40a25d3e363c66, 0xe0bbae791620d987, 0x48627dea4e47aa6a, 0x9f465d8309bc59e4
        .quad   0x48288f4f3d0c666b, 0x58504db396fda084, 0x5cf8be1b2a61aed8, 0x2e262e04e635f0a8
        .quad   0x86d32abe173a6611, 0x1ed2945a1e3f2059, 0xd192aa601d930cc6, 0x2669107216187d49
        .quad   0x9b3b2184840cb0e5, 0x9c212e80754e2d27, 0x69740fbb01762a6e, 0xcfeba1c1b5d4cb7d
        .quad   0xfa341667bacfb6f4, 0x7f95120fa9c6b312, 0x65e639cdd5cf795e, 0x3628ba675a5a4341
        .quad   0xd8b4d61f79107aea, 0x96e96d3bd9642d65, 0xf694e19e0bc7805c, 0xab824d3c3bb3f057
        .quad   0x971a0f23f2d20b5e, 0xdd30ee53fd4414f8, 0x6e1b15962a641853, 0xdc9405b46efaa791
        .quad   0xe9765298f20cc833, 0x6964997c4d3a0bb8, 0xe1ce2bee346890fa, 0x41889d51c7a9a4df
        .quad   0x6ab088219357a5b4, 0x2e4fffcea4ffbba1, 0xb80de426717bbf66, 0xe6c508ed6a592f9c
        .quad   0xfc8c69d4a77c5bea, 0xd678a84291aff2c1, 0x1e08b7cc6eab7697, 0xeefa509a02daa67b
        .quad   0x2a166ab915ec1ad3, 0x47625b322320bfa4, 0xe8ecd1227e5c098f, 0x3d64d34f7fa97902
        .quad   0xeed0e63a55fc3953, 0xee03b5889381c09d, 0x95ca8432d8efd2dc, 0x6c6c3a77247963f5
        .quad   0x70ef67f1017733e4, 0xc04ee3f34b96102a, 0x51d7c30e0f4db537, 0x3aa157d5f7915741
        .quad   0x4a81759e98d0393c, 0xe1a1098ff6294b91, 0xe67c39797c2cf8c8, 0x01cbb2fc959b967d
        .quad   0xa6670beef718c232, 0x9bdd716ce3ade726, 0x047ba1f51d0294cc, 0xb0ec090e3b414689
        .quad   0x86fa72d096138cae, 0x484e5710a61e4730, 0x14ef3ede22468957, 0x251c96af96d6de10
        .quad   0x48371756e32cdde8, 0x4c26a12955a07667, 0x3f66ed11851eb44d, 0x3c205a8dc4880f9a
        .quad   0x5be84d983aec4412, 0x002a0c87566c4888, 0x758c63f9b7f34069, 0x9f7621cbbc026598
        .quad   0x643edf49ebc6e2bb, 0x544b194e03b303f8, 0xc3377b10323cfa5d, 0x1945c990f1f93f33
        .quad   0xaee875b4202ec517, 0x276a7048b4c04dc5, 0x51d26ac509ec0c83, 0x06b6ed3b1647ef2b
        .quad   0x4e3f8cecddd3ffd9, 0x0ad7d52b82737c4b, 0x706e874ae162ab86, 0x3012d73afebd4325
        .quad   0xb71b21ad89d7e338, 0x0a6f434fe2056003, 0xa88853ed2282bbf0, 0x134b2fef09ed2d3a
        .quad   0x7bb9d74a418c0cd8, 0xd9e3ef9928d7c41a, 0x5ccc47bf6961d040, 0xb8558e49fc3e8d5d
        .quad   0x074f367256dedd23, 0xeaaf7703f488623e, 0xbe99b5e68900a743, 0xda34b7c9857e0165
        .quad   0x269b3ea7453bcc8c, 0xd547d5f6d31c7aea, 0x3e2b460e9b0506e3, 0x96c8a82f8ad3326f
        .quad   0xe3e622ed38d1c345, 0x715e753a0becea4b, 0x916ce036cb5b9c22, 0x3ac5092239b51adc
        .quad   0x44289233c1569ce9, 0x93f42ecb2414dea5, 0x4195ce3066389fe6, 0xcf7ab133904c6595
        .quad   0x40e2dce357aa3aeb, 0x13a96d525d5ec390, 0xd3ceea135f6174a9, 0x165061c0246694b1
        .quad   0xbe2a734278155773, 0x01a7e436d04cef6b, 0xb54b611cbf065e27, 0x0d4109fc77db4645
        .quad   0x44ff7fa98a8af275, 0x9c8913909c67819d, 0x0e60a79f221371df, 0xc28874597a4cc072
        .quad   0xa59ca3fc19b8b081, 0xd1224f96cc147ab4, 0x4dcdaf8ea8a196c2, 0xbc430150a5d8062e
        .quad   0x127d33335be403e0, 0x882430345896343f, 0x96216cbe4b6bf2c3, 0x543e3cbba5589bf9
        .quad   0x00be99a83b50566a, 0xe00b9647688ddbc8, 0x64a00f644cb9d2f9, 0x6cb1a881e08e163c
        .quad   0xcc77409d5b472222, 0x668c2805e99db744, 0x591d5c124591723b, 0xc5fb2d3469a57f2a
        .quad   0xa5199eb42f6f482d, 0x3eb995201651be7a, 0x32772be0933d6345, 0x81c6472b66ebf1e1
        .quad   0xdc5002e423e1416d, 0xf2a6b80858e84052, 0x4bc5e32abeefe1a6, 0x4571b47671e14f75
        .quad   0xd9452cf05ff981dc, 0xa3c82a01cbdba00a, 0x062f732a7d984e25, 0xc59cdd990fa36994
        .quad   0x2b8c92a183f3a5b1, 0x05354c07b6dd0f15, 0xe11bbf5bd8da7469, 0x09b2790aa414def2
        .quad   0x9288d7b32b411e40, 0xf3f0197b07732cd0, 0xfc753ab7d287b711, 0xa9d40de23a62349d
        .quad   0x16372f626d7a1e4b, 0x056507c8525ab9bd, 0x09cf719ccb1a5c16, 0x21b8e328261bb073
        .quad   0xe030a0ce3470d69c, 0xb57b7a6b64e2c8fa, 0x44f3461a21491305, 0x1a755577d5ad0e33
        .quad   0x191df290ceacb654, 0x930dd1d2b1b31b85, 0x32206a897a27d52d, 0xb8521a8b39fe85fe
        .quad   0x9c47bf32bbba3faa, 0x3082fa1a80dcdd68, 0x3fdb49541be09f25, 0xf1c4fb7f999cdf28
        .quad   0x462c672be37f785a, 0x9f1df5d2fc95f9af, 0x9ec3482438914e78, 0x3c0c729938bbbc7d
        .quad   0xef8cec5180177ba6, 0x240b260105fc03af, 0x8f078a44c8c39b74, 0xff93d3fb56638d2f
        .quad   0xe8ff63cafd0c3684, 0x602aa8ac9b16667f, 0xffeba92d2a5890cd, 0x00a6f1e63432bc0b
        .quad   0x80dd61fee8280c7b, 0xe5b1ea774d54cb60, 0x4c379c7b9ac8f671, 0xb6ab14c8dbcbd746
        .quad   0xd794fa24d15be2be, 0xde0859190b47b332, 0x16c45a1e10111353, 0x5fe38701f4c39a7e
        .quad   0x016524de9709eeef, 0xaee4fc748f920acd, 0x6994ac721a2fa808, 0xbac1243695de6c84
        .quad   0xe88916fea0014025, 0xbf1bafa23cee297a, 0x5a3c53b059a433d1, 0xb94e6a8cfe84ab90
        .quad   0xfa277dd835330337, 0x4d423245a89dcb14, 0x0320552d776fa980, 0x118edcadc7742ec5
        .quad   0x934a9b75a5188a6e, 0x7236961b79ddc3a7, 0xa3dcaabff79667f3, 0xf5d1af93250e4c19
        .quad   0x2eb528e6d0f2c7bf, 0x2d9d8f147ee8fa10, 0x171556572af5f14f, 0xd0bd7b57f0daeedb
        .quad   0xc82823396f46039c, 0x441fbbc87f20fe81, 0x51b9ab72ae1382af, 0x201d072b89587fb4
        .quad   0x375ee43c52ff581c, 0x459e62bc8f6f782e, 0xcc6ae4a5cdc31324, 0x7aac94e694eed726
        .quad   0xccdeed2256de2470, 0xa15671f83ac5d2e4, 0x77f0c28451328bb0, 0x91c166b7e0b85ff0
        .quad   0x9c5b08c158684cee, 0x710c0eef70255fb4, 0x363f4a15fd2f9369, 0x5cdcb56246245400
        .quad   0x64c6650a4c0b4433, 0xf53cdc8225be8971, 0xc0cf04beb6de6e09, 0x317dca983aac9832
        .quad   0xb3e32d63f5434333, 0x723e54e1925f1219, 0xf7cee2d7127b893b, 0x260c0728958d6730
        .quad   0xe7f6588b9f20c01f, 0x8164cb59f73a5001, 0x321b50271d828921, 0x6f30d0b68bbf7e2a
        .quad   0x6bb3854bd8f1c638, 0x2edde7d3969acfc0, 0xa81599400d76abd3, 0xfb35b505d80a7e18
        .quad   0x6cf162d547385b5b, 0xc61ef2c09a31bb6a, 0x931b08e2407fad63, 0xd1830f4d98b3796e
        .quad   0x7835b1c5b0661d58, 0x43e015dd381179f7, 0xbde45d883785429d, 0xc422b0a751618fcc
        .quad   0x7521c670f574b8a4, 0x6ddcf4798ceb371f, 0x6dccc7ced8dfb9c6, 0xcc4e1c9f713e010d
        .quad   0xaa22ed23995056a0, 0x9d7a0a5c100fdea7, 0x7b2039d2b3f8092c, 0x5abe53595763b512
        .quad   0x927e68df33f11aed, 0xb807ee8133122b8f, 0x472654e08f156246, 0x5036c2e21ed1e6e2
        .quad   0xd73732cbdf6cb672, 0x191403281d1a831b, 0x6d96ebdd9412848f, 0x6b7084b328eaaaba
        .quad   0x225736517a2a6f6a, 0x44ce0a7f6f29121b, 0x1b85021db829bc86, 0xb8551aa894d4bb8e
        .quad   0x22f24d86b78047a6, 0x03c649f7a2ca247c, 0xc2eef844f4bde3e5, 0x07f60b505ef857ba
        .quad   0x74bea02cb4e2df33, 0x4fcd6845cb66a895, 0x1ad66e1e283f92f5, 0x7f1c8b0f88a41cbf
        .quad   0x18e7d699a235c667, 0x626f76b8ea46e811, 0xf0a741c8e8d84f89, 0xe05af69b87776685
        .quad   0x3758e8eef9f8e1db, 0x3488a18889302aa2, 0xe3d05e3f44288574, 0x1c83dedef7e68be7
        .quad   0x8a981f395fc6fce3, 0x17927e9b3c9f1eb1, 0xafeb647330a861fe, 0x48e8f6cea3e0fd16
        .quad   0x88d601a5615c0840, 0xc38dc7e1429f5438, 0x72b28884a6ae8d2e, 0x3b4dfc5f9bbaf5bd
        .quad   0x529870b9a52edae2, 0x3186f5a29d92255f, 0x74f93321424a5a06, 0x5e2e3a01341a957e
        .quad   0x932d15db58d856d5, 0x80b9ff40efdc6b8d, 0x42486578385b5c3e, 0x706202985b80f736
        .quad   0xbb6ebe0b70819d16, 0x71be416d3c034c28, 0xfd0b27c165a4470d, 0x676f55f9ac12590c
        .quad   0xf3d8e57dbd53383b, 0x3dd743c039dd53dd, 0x730aeee4929bfff2, 0x47a33364122f6665
        .quad   0xb5172b4f2a87153f, 0x8e3483fb7a742237, 0x259ba96feb83677c, 0x460f631656b494f2
        .quad   0x44adf5559bf028ee, 0x208560bd032a2a30, 0x0caeb0a1545f448a, 0x75cb2d726c257c07
        .quad   0xfbd5fbaaea4793e1, 0xf3611a3e78040bd1, 0xb48ea4eda89cafb1, 0xe881f6faf7ddb2bc
        .quad   0x24c29b12b0a6b152, 0xab2c8ae026c3c895, 0x5be5423cfe1c65af, 0xa3cc8c5bf20fcce6
        .quad   0x39f0575ca9bc7c8d, 0x0c6b6038368cd9a2, 0x9ef5345bd69d8093, 0xc381730f0f8df653
        .quad   0xff21f513ac5c0c1b, 0xd4fbe68d0b60969c, 0xd2841fd11bc79d32, 0xfee922f90298c0fd
        .quad   0xe53b2e4ac4419060, 0xefa31dc84acdce02, 0xceb1c523e4e80cef, 0x1afa881cbea02b81
        .quad   0xe0d464a60316ba18, 0x01e0bdde915134d0, 0xadca786e8c28ad67, 0xab53f0252c10d840
        .quad   0xce43b1e82dea1cf4, 0x6921c9ec4aba662a, 0x54f6a877e2d3e7e1, 0xa38098e4ff95be89
        .quad   0xb4acbd1ecaee9600, 0x34ccf0bbe32358c0, 0x0e20134fcaab41cb, 0x74b8513be7b9cbfc
        .quad   0xd9f763df6dcf32f9, 0xcce60903d758eb3a, 0xdd0945ae45a81abc, 0xaea621aec0cc26d2
        .quad   0x529549e6db3f1fa1, 0xcd6e72a4264dcc55, 0xf6938dac1343199c, 0x8fecc147920de781
        .quad   0xb8517815f49e97f9, 0x2b2dd8cb68845f3f, 0x93ead55f5df8d9ca, 0x70f22ea43f38da57
        .quad   0x694dfc994886e8c0, 0x79321b6899273f18, 0xd8c272315212edbd, 0x460b731240e142fa
        .quad   0x9256182008f27da9, 0x03e0fca2abe9cc3a, 0x1743161dccfe9a55, 0x60236f099efa97c4
        .quad   0x63d3d5aed9c26f17, 0x264d6169c64873c3, 0x429b862a58037ad4, 0x971bc9343976a965
        .quad   0x663a58a1c0b20cc2, 0x1d82efe7abd6635f, 0x538733b98d258bdc, 0xaa19f57b51c2842f
        .quad   0xcc5895a186003409, 0xf218dc33124f7eef, 0x453e6cfbbf2ce3aa, 0x68946abbc4eef6e3
        .quad   0xd1c03c6f26e85d90, 0xbde9b8b2562195b0, 0xb8e9b2f51184ef60, 0xc0819a44eb70ac1f
        .quad   0x7644b25fb7f26335, 0xb8521653b6c6b241, 0xfbb8a7decaeb3a7b, 0x0ff0dafd94ba69bf
        .quad   0x7c85e98e697e8f45, 0x97c79f84eeebe5fa, 0x9512a1a3adf4deb6, 0x1fa1315560e6316c
        .quad   0x89038c9445ce1f5a, 0xe73d7f5b27e19e03, 0x965fe30ac12b7ba4, 0x9e3e58f9e1f75c2f
        .quad   0x7148444d07ab6aac, 0xa0d79a9fe9b426ad, 0xa6a132f9e18788aa, 0x055308c4cc1f40d6
        .quad   0xb7d527cce63d5255, 0x8634af9f639bab04, 0x870e849d8097e88c, 0x545c21e1cb3484e6
        .quad   0xbe59fa768c6e37ca, 0x0052e0e75059d852, 0x00e3beda2a50ec9f, 0xd575e82ccbd32a95
        .quad   0x644da2f7b7e26f6e, 0x51e9d8349d66404d, 0x728e9058c2ca9b4a, 0xa90308a95cac2563
        .quad   0x283ae2d4280e181b, 0x2ba6df279974326a, 0x18beac13da8adcd2, 0x5161b1483676902f
        .quad   0x53cbc7ef31f9bd30, 0x7bca4c2f64c88c63, 0x2fc5b072fe60eb28, 0xf054fa17d609ad98
        .quad   0xce1c8c8b45e003bd, 0xd78b5d2d2af1fc26, 0x64fe40927f2b7b4e, 0xf5c17a9760e8a41d
        .quad   0xfb73c7373de52711, 0xc8ca7d392dc2c633, 0x621f015a519177a8, 0xab9b24ffb04e6ddb
        .quad   0x2fd66b52ece98936, 0xeba4615061bbe3f7, 0x96c102314f999f23, 0x19ff4f5eca11f098
        .quad   0x5900dff59a72c005, 0xc0141b0be6f4c740, 0x7c50032c58fb69ba, 0x87ae7d6695f694d4
        .quad   0x2189df5d673bab6e, 0xacb69fdcfdecf34a, 0xe849c95b569e4d34, 0x5caed062fb61777d
        .quad   0xb12d31537f9a8c75, 0x11924ee01ee45ef6, 0xeb01ad65e0f900af, 0x601b6ac33893499b
        .quad   0x5fd0d8c16b212a59, 0xfb9bd8bd94388481, 0xf892d6c218332257, 0x47a59e6da6b6b299
        .quad   0x18d222a3e6624ba1, 0xf0746b2b7cbcceb4, 0x83b7afafe997025f, 0x38260d8e493ae6f9
        .quad   0x2a63ca48eea61982, 0xc1adf70faeff4bb4, 0xc94f8ba9dade3821, 0x85996443ee224544
        .quad   0x85f8c9481e843775, 0xcb1f2d09d4aa902a, 0x64781fbccbabb384, 0x65def17f802892d7
        .quad   0xc50a3609cad7ec70, 0xc9808582c9f2a86f, 0x7ea8d9e137f80c9e, 0x88ff691e3de97cf4
        .quad   0x80e2337cbe649ce6, 0xb0f2b8bd1060975b, 0xba918c027f1c180d, 0xb5e7257cf0ec42c1
        .quad   0x8b5c574e64a1672c, 0x69d66d174943b570, 0xa213d5c69da006ef, 0x47d5716dcf38d412
        .quad   0x79bbba95d15ca57f, 0x009bc0820010e813, 0x12e75d2bc96ab19e, 0x33553f7c6546b57a
        .quad   0x4e60d964968e25e3, 0x81622ae70c48fdef, 0xe2743209aea3c765, 0x5814642f21abc61b
        .quad   0x136e3c4259fef904, 0x952f020305256da8, 0x073e4569af97e117, 0x3197c3c341bcae24
        .quad   0x8fa0728e2464a127, 0x8743ac68ca88cbec, 0x29699aea65db1040, 0x7131641f803d2654
        .quad   0x234ece7aefd5fc48, 0x3f6b766eda26fa75, 0x674eaa2269dc014e, 0x45973bef451622be
        .quad   0x6040e040d4658b25, 0x303a1d45df8c77cb, 0xeb7cd50a23f5e123, 0x390f02b2b77cbcd5
        .quad   0xaeb95f52bef3f7bf, 0x6bfd2f63362ce1e8, 0x3ff7a7f455603984, 0x6b79aa7eced7f394
        .quad   0xbee7e3d9b9bcf19e, 0x8f038959ff7a1fab, 0xcfa042ee9034070c, 0x7e38ae74626026b0
        .quad   0x5d853de54877693c, 0x37dcf7e7f45d2610, 0xbdecc73f12bc3272, 0xdd7e217232bbb8a7
        .quad   0x54f62694f878484c, 0x99f80aa81093beb9, 0xb15af994fbb3ce15, 0xbc341efad76b662e
        .quad   0x8de6e58d2007af38, 0x1617c7b01d1a0967, 0xadf7a81464a284a6, 0xdaf867cf5b1d2bbb
        .quad   0xc69596ff7f7bfda3, 0xbd2b2579e5d5372a, 0xadd865c7d6cc93c3, 0xc2cbbc9221009497
        .quad   0x3f2c20dbb62f2e7d, 0x401427436921ada6, 0x26372672ef594f88, 0xad7d4393a16517e6
        .quad   0x2db9de119d3b5f78, 0x9ef8e3b1eccba80c, 0x5a17a1c6581f777c, 0x2cde52aef0cd32ab
        .quad   0x2adea3a2eee81072, 0x421250fb34ec74e5, 0x488e2511cbb89cc7, 0x4c10e44062a880a9
        .quad   0x38465e0d40e29d7d, 0x25358eae71c7299d, 0x69b5fc3f297faa79, 0xa4d82a0affb5a7fd
        .quad   0xebdecb624807591a, 0x486949c05ef43e44, 0x343fc4a3b4d92c7f, 0x392a2245a3532809
        .quad   0x9a834c610953008e, 0xf6c85930ac8d036b, 0x69fd28b1c9c23d93, 0x5da64d33a50e6389
        .quad   0xecd417513b4659cb, 0xc816cfe6b62edd05, 0x80dbc0cc1a585357, 0x2a417ae8e128a0c3
        .quad   0xd93f8080218640f9, 0xfca4c0ec5fc80d0a, 0xbae6fe43f7b04f3e, 0x454a68276fc055ee
        .quad   0xea2d38fc95533bf3, 0xa73ea0d5edf46bbb, 0x1392e5dfe304d11d, 0x2e987a9f7285164b
        .quad   0x3104ea68fe78573b, 0xa7aaab87490d349e, 0x69e2b385df7faf94, 0x0d7d86812e40cb4d
        .quad   0x29ae8f070e3b7761, 0xff7b7f8fbc1c476a, 0xb84392a728452796, 0xc04ae750d7434d56
        .quad   0x1c6a1975d45510e9, 0xe05d767789324f94, 0x5453b1d30fbeb2e2, 0xbb74482333cb8b03
        .quad   0x986452c6b69f1626, 0x90954bdc41f29e26, 0x735ba352547724a6, 0x7a10e0211de9fd9d
        .quad   0x6e8a612464259217, 0x254e8c58deefb1bd, 0x92d0fe609c455656, 0xbc72d3ace3bfd3dd
        .quad   0x0b2869f698514208, 0x1bfb17ed0e8aa46a, 0x9b47bcef69398b5b, 0x7c21696a1c66aeb3
        .quad   0x34c58caf691f9cc9, 0x795a9c63ef91bb7c, 0xb0ecd5939f497c69, 0xd6878405fcd8c958
        .quad   0x6c761ef8e925da9b, 0x4b25de88149ff8e8, 0x1e1424a4b91af6c9, 0x8a965d32f23dbdc4
        .quad   0xedc25c5b451f0b25, 0xf8c84a17bbc2a4bb, 0x53fb08d56d003ad0, 0xedee909abce4a1b2
        .quad   0x1abda9d308b70fdc, 0x9b414511cd6bf325, 0xbb65ac57455c38e1, 0xf6b5a1013d873a2e
        .quad   0x4596c0b2712eb21a, 0x0233ce0d26f4605c, 0xd269db2c7004664b, 0xa4f1b66ae11e6440
        .quad   0x6efb3231bbb564b6, 0xc73bbad2c908e7c4, 0x8135b0b88628068e, 0x11d811b56780d581
        .quad   0x7632f8a6800720cb, 0xf29021816c674c72, 0x69990948c403144d, 0xc5ffe7466f89c5e0
        .quad   0xa57b801c1bf155b7, 0xc6b8938bc395624b, 0x0c12fbf96c79967d, 0x44a5e68441b28f2a
        .quad   0xe37c46870c03f2cb, 0x2dacce77ee7365d9, 0xd4cbc4ea7071b7d2, 0xecc6bfac1075c119
        .quad   0x4382985174285d6b, 0x7bd9c87a29084b60, 0x63c03b05329c2ac9, 0x04e5250d95b5bcb9
        .quad   0xef0301dcd1279633, 0x7fb67dc1b9fa2641, 0xdb561bb77b0936f8, 0x090f6dbcecab0150
        .quad   0x7ecb8f5fe13f7fce, 0x7906364dae31e59c, 0x724b1138c7613467, 0x59c288846e843128
        .quad   0x6a411056c14cdaa1, 0x86613ea22392639d, 0x6631919ec3b29481, 0xcc73934dc7d9eb5d
        .quad   0x463d08e5df2842ab, 0x3128c47c1b4f4806, 0x7b5815c8fe2b9754, 0x586d15f124793a7e
        .quad   0xb049a3ab3f81c428, 0x9fe1b2a0c7a414bf, 0x917218966ae9c60e, 0x545bda24f90f329e
        .quad   0x41cc71f281e72035, 0x7bdba2afbdb24f54, 0xff46f3ac225d7b23, 0x82c2ae93d28f9aa2
        .quad   0x0c4cf61b20d75553, 0x5e97cac1a21f9515, 0x440a5ad0b763090e, 0x386936449569aaf1
        .quad   0x226053c74e34e1e2, 0x5eb7b9ee303ffa45, 0x6f6adf7310c66190, 0x0077b3a49896a51e
        .quad   0x5886e3a08e9472e8, 0x8e1b6c6da914a0df, 0x75a488307f890c09, 0x45e9c12b18abbc87
        .quad   0x550c8d3e02a206c2, 0xb0f28b2fdc5252a0, 0x8740300ee24272b0, 0xadc4d97e5315df9b
        .quad   0xf1a915160fc0c280, 0xcfe4ad0d4bd0998f, 0x29a2bd2f87f3ef1a, 0x714e2e9883c0d043
        .quad   0x14ddf83f0fd3d9cf, 0xa9d9f20b1ff8a764, 0xbfbc8aa3ef896b51, 0x3242d1f07bc389ae
        .quad   0xdbc7775575205d9e, 0xf38b54c5c8d44769, 0xf97c956c63d4d381, 0x5f3dce710457e9ea
        .quad   0x50c926f6bd2b02b9, 0xf4c1d7ebd660c62c, 0x1cad528e96f2de87, 0x112bbc07c8beb5ee
        .quad   0xcebb7a4ad35060cd, 0xfcfa24255e5c0658, 0x209dacd6d9e1e42e, 0x74db9c321263ab99
        .quad   0x9a237ec8a26b064a, 0x093cc2d4b3be2e0a, 0x119a7f768644b50e, 0x4868d50fd2d231dc
        .quad   0x800d754b86840938, 0x6ce3dfa0ad9bef2d, 0xc1be64b7ee550fae, 0x8450702cdbbf3f55
        .quad   0x42b4240182d4f0f5, 0x3aad22133288af3a, 0x6846693086a87249, 0xd9a46af4f26d8fce
        .quad   0xec133cf51126f596, 0x5597948eb3cc77b2, 0x9cc6c102f6c7d30c, 0x97422fd8721f7029
        .quad   0xa2ea3b1611fab4df, 0xed4842dc3812795a, 0x57e0deb49b0c281a, 0x2e7963c0442f0337
        .quad   0xa828969bb71b7480, 0xe07dfd2b3b6462e6, 0x8768bd7b0308029a, 0xd998d4ee20cdc2fa
        .quad   0xa64f4f40f268f8da, 0x08c0890962a3f544, 0xf583da56f731ef6f, 0xd82682c16aab38b9
        .quad   0x0220c44bbf72af33, 0x6fca2144c638f853, 0x211a7fdff16a7e91, 0xff7f200583f56e45
        .quad   0x4f6bddce4c3f8185, 0x9b9ab72203291523, 0xc9157b9fab3b95d0, 0xf36a935baafd573b
        .quad   0x18a3d0bbac83add1, 0xd9ab23dd7193b0b2, 0xc5e136583ca71cf4, 0xff4a437b0807f848
        .quad   0x52b5b7bc132fc47f, 0x91f97ba7897af902, 0x641bfc4039d82ed4, 0x78087ba8e5987a72
        .quad   0x9e8f6174eecd14a4, 0xca3db4e501ef20e6, 0x2c784a8d58df90d4, 0xd21880428adf46d8
        .quad   0x7bed77469920ad68, 0x2a710d0238eb442a, 0x840e894a93d28088, 0x00cc678e526632a6
        .quad   0xe16d5230febb2693, 0xb2d5764b5a75e285, 0x027a8da0393d225e, 0xdd8da6cf3cb7a9e9
        .quad   0xb95b073e3533ee78, 0xd05f6be4a346d7be, 0x0ee8f041be0cc35c, 0xa44db6e26f2fbc4a
        .quad   0xa0b5737c2179dddb, 0x6ae01c5daa8147d7, 0x5015e984c084a4b7, 0x3b93f1172a909f71
        .quad   0xa433af0ce81ef718, 0xf4c1658cb744d889, 0xe7063d938bb66abe, 0xa2689fd18d4c4889
        .quad   0x5591a07a976a5262, 0x9f1d1b7259f0510c, 0x0632f6bd6e4531ce, 0x2a6b14eadeb6ae1a
        .quad   0x3ee2d92f64a6b141, 0xe10d185f23bca442, 0x0cfae997672c17b8, 0x8cbc8ef5ac0c1280
        .quad   0x63e3d915edaceb8c, 0x4de6ad771588028d, 0x1d5b289a990dfc19, 0xda0015b1bb63187c
        .quad   0xa92fcd18ee3ce87f, 0x16e4f37b8327f8e5, 0x3cdda5bdfb753674, 0x122a439dd8b393a9
        .quad   0xae4d1c001c52f608, 0xee44cc8b08fc721e, 0xe2c697fb27034dd2, 0xcfff799b46ad521b
        .quad   0x5f10c015202b4a20, 0xd55d780e69bcd4f1, 0xed5d308444910328, 0x809afba97d4fd19e
        .quad   0xc0ff80596d690dcf, 0x41780b0e39d286a8, 0x0d35b3f77ceb020f, 0xb95ab4c6bc5f6d6e
        .quad   0x4783548eb72f66da, 0xd87d4142d81a4c7c, 0x7050f156dd5f23b2, 0x267a7e3b921faa22
        .quad   0xcade3d8f238f551f, 0xa14161ea71cb97fe, 0xfb6ae8b46db2edf6, 0x0cc71c53bc307f06
        .quad   0x92cbd44e2fb424a0, 0xcba37253cf7e5a7d, 0x839fe7146e2b47f3, 0xa4c24306369f3a71
        .quad   0xc40db64787b4b379, 0x5f4abf743b7da95c, 0x0c160f1100f6d4a3, 0x8128cfe254116241
        .quad   0xa0949570ed40bdd3, 0xa7b7bb4dba9f4338, 0x40eb74589c8653f1, 0x33d20773f4c18c7f
        .quad   0x148d98691e17b074, 0x02a298529f1bb323, 0x6e04860d8f173021, 0xb0a57ca29ab1f118
        .quad   0xe7e26a86ef840ae4, 0x9edee3fa52f0e2e2, 0xc72bdd8049db67c3, 0x3efc75dd2a7165b8
        .quad   0x48d6b246bf1947d8, 0x590db00c4415e5c0, 0x154f38336c868939, 0x27d078ff65851eec
        .quad   0x38b14c3384daef88, 0xd1bd6f9d1fdfc180, 0x6a35cd8850ec0c90, 0xe721b9dfa13ad0a1
        .quad   0xadb00d1bea8b919e, 0x80f7ca72b14cde2b, 0xbabc9899f5317138, 0xe7314d5e920b35e8
        .quad   0x1fc86ae22abce4f1, 0xa1f9bf4386aa7e1b, 0x02fb6d0c5e7f90fd, 0x79867dddb6f143a2
        .quad   0xd5699b1f7c7cc720, 0xf377067780674e3c, 0xf158c1f5f09a88e9, 0xf638a0755b5e1b33
        .quad   0x73c3ff9fd8eace0e, 0x8e0ca0684b2649e9, 0xc9feb25c462dbf70, 0x27aeadb91d8e76c6
        .quad   0x7ea1954a3dbfcb15, 0x9729c68990cb8451, 0x5f8d360329449c16, 0x62e08c1d95ace708
        .quad   0xd9c39a3c81b3f0ef, 0x8a6d9f518f5cb983, 0xf8fdac55ea5a4389, 0xd5d88eedf684d1bd
        .quad   0x7e1a9dabf5df0d31, 0x37cefdef0ab0213f, 0xaf1a3c07ddaaf5c5, 0x7c794b7f278b318e
        .quad   0x333dcd167601c199, 0x5d4144bc3b7b3c15, 0x173ddfa866c7922c, 0x2019067c860afe6a
        .quad   0xf5585c0cb91b56e3, 0x616575d14a7803cc, 0xc9c0199a5104d811, 0x96083fb122b47e63
        .quad   0x9b53c8ff484724b0, 0x5424f66f93288b09, 0x62ab3c9cc0cc47e2, 0x951158ad429fd624
        .quad   0xd2046f823f9a89e8, 0x0d4ed997d69eea5a, 0x03aff8bcb39d202a, 0x3d571fde7b47746f
        .quad   0x6fe6506c51a1efaf, 0x561bf9cc18a82d28, 0xdfb4cb516c31eeff, 0xbcc09c6c2e4827d4
        .quad   0xb921fbf5fc17672a, 0xf966b2d863977c83, 0xf4d139b5a4b172f4, 0xe01c7021514b238d
        .quad   0x82e12ed58622a55f, 0xf9262fcd84b34159, 0xc6e52cd4f0577d38, 0xe2b44ce7cae6f749
        .quad   0x923958fac3d04048, 0xf52651dbe0485899, 0x23703faaaa625828, 0xd208144dd1c92cf0
        .quad   0x3071d57b1486969f, 0x39cb8a483c980fa9, 0x237b78b63b4e59ae, 0x3de7db21f94fec9a
        .quad   0x4d189fa9046d81c5, 0xda085e978a4f8260, 0x48ec9b03b189de24, 0xf8272f7bd464ff1a
        .quad   0x32fca32e4c8032eb, 0xa95176b64a327163, 0x48f676ab29a954f6, 0xc1ada64865fa0494
        .quad   0xdb6b201400e0176f, 0x3ebc384bd489e6ff, 0x3045583cddeace86, 0x136b46abbfd2a50a
        .quad   0xf1b2f125567a88b0, 0x91df3b80a116248b, 0x20ba8754550359ab, 0x120aea7c520eb8cd
        .quad   0x85423ab12c0c198e, 0x4fa2eef03fb6ed14, 0x1292d9a2fe1ae969, 0x2b4b11dfa659b475
        .quad   0x646f730467bb5a12, 0xe799d1e8fe416646, 0x072bff7fa81cdfb7, 0x40c168da1c49dd41
        .quad   0xe62ec49c51f2e9f2, 0x76400d958dd9bef0, 0x5516b5d73a7e3464, 0x346315ac9db75e5b
        .quad   0x873ce331b82f3f24, 0x0d029db2b33699dc, 0x3632f8d8627fb81e, 0x31770db306ce6886
        .quad   0x782077f095b0ca79, 0x11b7c17d1a42c85c, 0x0d15d81f136c97b4, 0x70d6eb167e5af7d6
        .quad   0xba5522819663ddf7, 0xb60f0afc9187c25f, 0xdf2b13d801bfa865, 0xd004380fcface77f
        .quad   0xe359971b8c4d59a8, 0x3371cd67718d7c59, 0x1191733169f393c2, 0x95379bcb8c0a7405
        .quad   0x784b0a149d2bc70f, 0xbbcffd5244b645ab, 0x47ce102f11243cf0, 0xaa0696f6cfdf98aa
        .quad   0xdfa9ca9af44ebe7d, 0xffd5aaae16bb4012, 0xbad30035824414f4, 0x9f216b855379bb01
        .quad   0x7a8fb18981c5c4d3, 0xc993d29a34ad3b0b, 0x4971cc0630e32190, 0x5a05888fe9038522
        .quad   0xd1fe5d6461af8edb, 0x807f5142a9cc5ef9, 0x309341e17bf1f0a4, 0x5fa29bb48fef57d6
        .quad   0x166e91011fa9670d, 0xc27e99f548db11ae, 0x3e43c1a149736014, 0x02bddc346faf1331
        .quad   0xff9e7fb6ae783a5f, 0x95284b562c794c6f, 0xb9ed3c54b371b1f8, 0x7c9fdb7401cad35a
        .quad   0xc2955541c21aa917, 0x38d80fd04e1ee0c7, 0x88e78ae22f1c7379, 0xe291bf99a636d8c2
        .quad   0x7a2afd462c6342f6, 0x778700571c32a512, 0x7ceea7d346b94c33, 0xf88e96d825591b67
        .quad   0xc004fe76285a7c28, 0x97bdfb0976a38b24, 0x1964736c1f321006, 0x39bbe4aec8eb3e94
        .quad   0x6d8519dacbb0c343, 0x05985805f34f3100, 0x0ac7a36f81b07a5d, 0x43d2b5e8ac07b0c4
        .quad   0x6b647903bf91b3c0, 0x2574f587605e2253, 0xc97a32f6e8d7bb9c, 0x28ac3ed56f751055
        .quad   0x182afe1adaf8eb04, 0x76854b249877117d, 0x20b5c76313fe6d7a, 0x86a11ef5de391849
        .quad   0xa8538bf611f7e041, 0x05be0d2b16badd46, 0x1d83609ea4558f2f, 0x5874da50123f3caf
        .quad   0x0a9e41e3dc3c4156, 0xba83942adc713c96, 0x95f163ee4329ef8f, 0xba03693895f3dedd
        .quad   0x5e7b3dfc541dcd56, 0xa6fd4ab4680052b2, 0xf6376a6d6d450d30, 0x49def97857720ee3
        .quad   0x349e89b3b243660e, 0x95fb15b287e06774, 0x67375a00fc1a055f, 0x550293e06518ca5a
        .quad   0x698b42035ee0e936, 0xcc714600c2225e02, 0x0bc7a0742f8bc517, 0xc5b44c935c82ab28
        .quad   0x7725a168bd405082, 0x135ccdf7bbc0225e, 0xf7a0396a9da407c4, 0x5585eb5a31e6bb46
        .quad   0x62ba096b13daba30, 0x829d5ad4ac307522, 0xb8d8bf10579bf31a, 0x51400893bb995917
        .quad   0x4724466e27b29c26, 0xe5dfb0ba056e980f, 0x792f90a7d8facc52, 0x5e8d6d23e2ac0e5d
        .quad   0x4ae1e905a9aeb3c3, 0x075e85aa8602e94b, 0x076e23909564d5c5, 0xd286dcd67bc68d78
        .quad   0xd8a9a95a45dcf56f, 0xb67286f32eb40d49, 0xa0110b1ad7d3ae57, 0x1c42ca840e7b19bf
        .quad   0x9e5f60147cfec8fe, 0x758171c62ffd18f0, 0x6a35f43c41e76de7, 0x60712909e411a9c1
        .quad   0x3e3a4134e21af3f3, 0x0d8b61c677ce282b, 0x4d326b519eda3a4c, 0x6b43a1ec56e0bd80
        .quad   0x256257aa949a5870, 0x331552b2674212a2, 0x7cffeac9e3557585, 0x1463e8ba11d800fc
        .quad   0xb9de112d18247636, 0x0146c905b7586e51, 0x286150c3a5533815, 0x84194afb04f46186
        .quad   0x3617e58d4ca60683, 0x06dd85be822cf726, 0xaccbbb34b20f4ef6, 0xf7a81501e7c72760
        .quad   0xdb1fe882d2174bf6, 0xae0b0dd556a1db76, 0x6c7b2c0fa000b340, 0xb7af26508125a242
        .quad   0x8df3472a5549de65, 0x0491d8385f5a3ab8, 0x7417386dde7f3b4b, 0x0ea528abb150ae09
        .quad   0x946c1216a56553ae, 0x6b454ad7894bdd11, 0xd0127559c38bcbeb, 0x4746396399386d74
        .quad   0xee5ed7d7708f1291, 0xc8228f9cd531e17f, 0xf1323268161b78c6, 0x71eee64de90aee53
        .quad   0x28e31382aca24295, 0x8a2ed9d7aeaec8d4, 0xa57d77263dc324aa, 0x250b244c16cedcc2
        .quad   0xbc38a94e26f8c331, 0xdfe59664a2be20b6, 0x3a1dad645fee88e9, 0x789c5251b415a532
        .quad   0x47d8b7a9b66e63cf, 0x3d327f616d1d9259, 0xbca5ea4bb9e7a792, 0x65c3e36a582e7c7f
        .quad   0x2b997df9704817e9, 0xf16ca005a551f15b, 0x7ebaec33c745d368, 0x05f210f595cae9a6
        .quad   0xb17d15e7e0ef4bb3, 0x913f218f2610e8c9, 0x85ba5fffaa2fde82, 0xed815221ba768d29
        .quad   0x75e009a650bb1250, 0x9ffe8fea45f3e5fb, 0x53025a006689173d, 0xfb34624bf4fd6769
        .quad   0x3674a3d8b2dc59f2, 0x8255027a704075e1, 0xc43eb46981706aab, 0x721f65eb18924108
        .quad   0xed7454bdbff9e763, 0xc37f4a9e2b8261e4, 0x2e742e77a557f237, 0xa23801148d1e2d78
        .quad   0x0d1d7c6520293cb7, 0xd4118a9212a9a09f, 0xd87bab6155726654, 0xdf7cd038918a4470
        .quad   0x9260214394e19d4c, 0x392f62b0154bd6ae, 0xee9b071015791983, 0xa8aeb420f9dfd7a8
        .quad   0xde61ee976b975040, 0xdf50f270feb4f698, 0x9ae898884ddafc7b, 0xea3304827d23579f
        .quad   0xc8a5c0a6f3e5d71b, 0x24197447e5f3af4e, 0xe1436c03e630a279, 0xff0617fc27ddeaca
        .quad   0x58bf452ea7e67f6b, 0x1534203d383a1068, 0x7f2d38f5150082dc, 0xdb73a779f64429b9
        .quad   0xfa6b62ae49d7d746, 0xbce9a084b4a93e6f, 0x2578aa64e9f87cff, 0xd9d2da40062801c2
        .quad   0xe8adeebdd4276997, 0x658ad8d24cb20f69, 0x367501cae6a622be, 0x315afc13d75e9cb6
        .quad   0xacec6212f1734840, 0x8655b2ba498e7bb8, 0xf31be6119db5b002, 0x2ccf9e6b5ee44fff
        .quad   0x0247d247b5ae6ad7, 0x75ce62d28653d4b2, 0xd12ebd068e44c214, 0x7fa4d8f689d130cf
        .quad   0x5965e7f13040cced, 0xe9e7e83d3b27dc88, 0x29b19417644bef8f, 0x052afc9155fe7fcf
        .quad   0x78d035e872a84071, 0xddc7c5eddf4ec0ed, 0xc9b42bc900f86928, 0x32de665aa29cc70c
        .quad   0xb289af5cd7dd4d60, 0x3162f8adac49c22e, 0x6c66a51392c0dde6, 0x92c5e3fe28228b5e
        .quad   0x476f5e8e0369db41, 0x5f077c5ee32c7895, 0xe6fbced69489d75f, 0x47cd24050306feda
        .quad   0x5b567c942f3231de, 0xbcec0b45a775ae6b, 0xb5541565ec3f0a1e, 0xfd6bb583f57a323c
        .quad   0x1964b19213beb77a, 0xa6138cf1d050cdb8, 0x800ae1ef54fe5ec1, 0x4a6d90225e5d5a22
        .quad   0x36a5cebb7b3b3599, 0x5571517c7b5add9a, 0xa248eec0eb9d1f49, 0xa7fca8159b099023
        .quad   0xad0fce576435ea7f, 0xf1960654940df443, 0x8a0cdcf73a40d3c0, 0xd6610a5dfa7e162b
        .quad   0x5b3d4dd51b4911d3, 0x970ee08ae2d2e322, 0x375a7dae7823c3f4, 0x780c6a48e63cfdd7
        .quad   0xecf2359b220b9341, 0x5ac556ebeafc9def, 0xfb08532b518d1fb8, 0x07fad82c7d6105ee
        .quad   0x615a8113c775a5e1, 0xf0afd91d3ed8fd7a, 0xe6ce017f2cfabdb2, 0xc94826e17b7eae71
        .quad   0xdb113b5c288b62aa, 0x928ad26448503298, 0xb88fc61f6b244bec, 0x3ba036344b666b4e
        .quad   0xad58c56d566297a2, 0x905fb57b18459de6, 0x70d1b249d3f4630d, 0xf43533e3324ed2a0
        .quad   0xa5b9531a3fe1f09e, 0x5a7596c8102192fb, 0x0010bd487edc0236, 0x63e5e41668efd310
        .quad   0x155087b39eb07e3c, 0x46a69847bbdd5037, 0x3fac18f11edffc60, 0xb8668082d81b8b84
        .quad   0x94a852333daf9bf9, 0x0d0aeca0cf16090d, 0xcb8b7a35c77a9c48, 0xbd60aaaebda2c13b
        .quad   0x609fa9296b0438f6, 0xc5a2ec5d9bd9eacf, 0x3ac78b17e5ea7e39, 0xe257eddc981161c9
        .quad   0x4d05cb627f50176f, 0x512522a737720f60, 0xad4ee854b23da5f9, 0x070ca792f111d204
        .quad   0x81b456e30fc42989, 0xcdab179d20139424, 0xe71732c78bb788bf, 0x872cf0f12bf125cc
        .quad   0x3423183553ccd44b, 0x028f790328e24c68, 0x29ce73bcc88c85f0, 0xdfdd2f470766480b
        .quad   0x44f24e4960890cf1, 0xff26a4bd16c8f923, 0x4bd46e4041a25bb2, 0x10c17a5b53f7ffb2
        .quad   0x86c212bebcd730e5, 0x088b3a98d6c68331, 0x1da78d13711f0ec6, 0x2540785af5440529
        .quad   0x5dd133eda8134400, 0x762046c9c5b6d030, 0x2111ab2d1b008789, 0xa10373696df86d32
        .quad   0xbf26ad5f4ffed0de, 0xefcc84e13024c2b4, 0xa855a349a23f571b, 0x4f7dd53a4accf3f2
        .quad   0x08f0a7965b66c5d1, 0x27315d40f090b690, 0xe1c05b7bd5ee07d1, 0x7003c9e97da4b40c
        .quad   0x14ba3aaad73cc783, 0x38b1b8d126d5ac84, 0x6f5f9a929086985b, 0xcc13a445545ca87c
        .quad   0xe134617615a6271d, 0x5e25a47a283db321, 0xb0cfa3df1821dd17, 0xa5c57c9e63facc1f
        .quad   0x5a53b04532aa30f7, 0x62f64abb19c58c07, 0x1c88a3c1856c092d, 0xe06482019ace76f3
        .quad   0x55cdeba1cf4f1642, 0x4371610aa9ef548f, 0x6fed633af20ba3b6, 0x4a3fb57a911f67ca
        .quad   0xce7ddc534b3e4d18, 0x5905e5dc933d1299, 0x14e93776fb3eb481, 0xc42723ad286bc6e7
        .quad   0x2d1e913154b582e8, 0x364a1469a6b0831d, 0x85b6cd6acd72f830, 0x2d232a69afe60a8a
        .quad   0x0fdbdafe5a4c3542, 0x1a482a4c176d181e, 0xdcfb059507a9b7b6, 0xe8dd333bf154c87a
        .quad   0xf9cd1bcc12e56a36, 0xb9f98cb204ad8000, 0xcb15d97c4da06dab, 0x62f81bc6cd030d03
        .quad   0x0a5a5adb4378cb08, 0x95396e596f4b2476, 0x911f05de5bff8d5b, 0xfb1a1b054b745fb6
        .quad   0x90945a8aaa63f764, 0x430a6431bbb8c5cb, 0x736733a0ac19cbf0, 0xfa2f68f59a941583
        .quad   0x09d9ea1d0d975da5, 0x93eb74e4d679ff61, 0xe7af9bc0fa2559bb, 0x73d83b70c59ef5f1
        .quad   0xc375b4e824d278dc, 0xe3f771d63a77ea76, 0x79d6f9743e66c042, 0xe4449d6f230d4b60
        .quad   0xac4ffa8fa802ea27, 0x3fee9e9062a60f37, 0xaf581b87a02baa7a, 0x5d0f6de40e2c5284
        .quad   0x0814af09c1c72634, 0xca71218db72c7ebe, 0xa90160798f374ccd, 0xfcd917142c7031f7
        .quad   0x354149ec3ef3bf01, 0x7f7b9d4a2d16b005, 0x209de7c17120f874, 0xffc91dd0c20ff35b
        .quad   0xec0d34b8110e119e, 0x99733c2f6241573d, 0x60c4f5cede00c9fa, 0x301a4571b180ece3
        .quad   0x4f58eb6028de339e, 0x7a9ddf26fb8eb0ff, 0x6e65961003562327, 0xae9f187d6daf6509
        .quad   0x6ce84b0cb35dd513, 0x9fa8d8e3ff741f9f, 0x7c20c361810b63fc, 0xc9d99db2cf3f9f62
        .quad   0xd60c5a67163e3e49, 0x8872af682d5fa0f2, 0xa7069e40fc92d126, 0xbc095ecd3cb80bd2
        .quad   0x6e67d6d16611f8b1, 0x1bd935174ed32759, 0xbed9d55eb5ada40a, 0x59eb88e494e4b3d0
        .quad   0x9b74c371a319050f, 0xb0ac6575c145746e, 0x67935a4f945aa0d1, 0xadd03f67e3663a75
        .quad   0xb91744897c4a9dd3, 0x571a985f247ee71a, 0x98a289b87e5e727f, 0x4182079cb3ae958a
        .quad   0x246a9d18168ae293, 0x15fdfeb99ef68dfd, 0x7e0d7cd4fb883d1b, 0x6b8c60e3fb4b0752
        .quad   0x76ffe14bf85c668d, 0xe1944992645cae0f, 0xda836a4912e5dfbf, 0xf444777a29897abb
        .quad   0xb452763232d05392, 0xc670ebb0444de63a, 0xb24e721e7a340e01, 0x30ead46d21ba7801
        .quad   0xe904e29d87a9fe97, 0x3437768e8f5d50f6, 0xbd38b033cd509776, 0x1433b593a94805da
        .quad   0x1b2bc5d477c12f54, 0x47dcfd79ef198a28, 0x124ff6e4c927ba37, 0x94377b7497d116b4
        .quad   0x8102afa3f43335f4, 0xf46a4a1c69a53c9a, 0xfd12a6130f5d6a7e, 0x1f2a0473c6c47d4e
        .quad   0x5e4984f57245f629, 0x3d1b9440ecf726b6, 0x579a4b092d8ad2f5, 0x8dd24e8cb566e9f1
        .quad   0x2c7a8006a5a2a553, 0xb8226abc263fd29a, 0x9fb46702d1c7bf60, 0xbe5c389363d854a5
        .quad   0x5937e81643bd36d7, 0x497bfcff792814c4, 0xda947618c2f9754d, 0xd26a1e523a16491f
        .quad   0x969e83d4c9c4a7f5, 0x1b6f1ead6ffdc35f, 0x7d84a0a6f5feeff4, 0x59d8ecc197038fb5
        .quad   0x827142bc4a70be8e, 0x0595d4f8209340c7, 0x6bfc55dc63122ac3, 0x91855ee2fe573866
        .quad   0x63fa041db3b4e898, 0x04131ed53fe84c9a, 0x03a5ea41f4f8b751, 0xa54c47476fe9cf76
        .quad   0x3a16c9d12a188211, 0x13134f26370ab581, 0x35ef12ab8e5e56ea, 0x7c29e02d6c92a4e8
        .quad   0x435dcaa15513db74, 0x5a0ecd57f08c848a, 0x6fb7c9360de8316d, 0x8186cccf885f2639
        .quad   0x5d7e47fb34310140, 0x9b4671d872841ee2, 0x141b0061828986cf, 0x1f95e2ff3a2f54c1
        .quad   0x0a8cb856294fa458, 0x69c0e17c6d5934ec, 0xd0ba89f90ddb0c8d, 0x84993ad5a1b69832
        .quad   0x829a754755e4429f, 0xb4bece613a74afc0, 0x0a8df6417656fc73, 0xc7efb899263e1f00
        .quad   0x6001740f46c05224, 0xc45632cf807e5285, 0x45339057f2b35221, 0x3330363ece4fcc7c
        .quad   0x83f19b4cdf042f78, 0xdecbd186950b2921, 0x749350662437369d, 0x4c3fd2d910127d23
        .quad   0xc7e3e58f5020059d, 0x7b342aaf38144349, 0x6019957884e1bb1f, 0x092ac3214e5f4486
        .quad   0xcae1c56ad6ac7f80, 0x9ed69d1d3cc82c2f, 0xcfe5b7c79bb091c0, 0x5e440153e63ecda5
        .quad   0x4bee1935206912b1, 0x3b456a6045177ff9, 0xf7f151335516639b, 0x99e309e997704fc7
        .quad   0xb1ca4329e4fdefd6, 0x5c398fd89a185884, 0xb3fc5ba23ccb37c2, 0xc7c27ce73f161678
        .quad   0x908ecce96dadf120, 0x1fc22a5320655f30, 0xe00c53cbe901e6ee, 0xd120610c55850d97
        .quad   0xeb39a8c146ccff1d, 0x06097da4d3c28673, 0xce961b2408ecdaaa, 0x4656405d14f35aea
        .quad   0xe8730ba7c7d695d0, 0x934561ea5e19a685, 0xd724b8f45e041896, 0xd83705c916622a48
        .quad   0xde9884d7c31ff004, 0xe5d94b42526ba6a5, 0x4357249b50fbcc2f, 0x96e3593badabf86d
        .quad   0x45e5ff995b5dc9b6, 0x14ad732a8cf043c4, 0xd1caa45ab1b801e5, 0xa55637aa909692d8
        .quad   0xf3490c02986a17d8, 0xf50ba795191a632b, 0x9b7027227eb4aee6, 0xada2d2f451b60954
        .quad   0xfcc9be8451d43180, 0xc6712607b64b4309, 0x53bcfcadda30c4f6, 0x9925be0079afe89c
        .quad   0x4f523f77466cf46b, 0x0f9e932e7dabcb06, 0xb2c530e3ee1f39c6, 0x094025604205fb90
        .quad   0x95bfc1c9158ef8b4, 0x35448ab6fc5436dc, 0xf4fbc07861f81f47, 0xdded5d974b1b4106
        .quad   0xfc57dec7e7d04ae2, 0xfe778f3d813375d3, 0xe1290e3ed3226b75, 0x66bc1312b945059b
        .quad   0x50019e71aabfd9ba, 0x9e3f620b52b452c2, 0xc4bd18cf3b9c4e83, 0x7404aeaf72b26037
        .quad   0x12fc9a23b5fe0559, 0x51052018b591df0f, 0x40575e0f56d26e34, 0x846876448002ccd7
        .quad   0x25209d91b076bd68, 0xc9f9ddb925311d54, 0xaf05c760f291e75a, 0x807472310309d839
        .quad   0x4f12950f3ab3a73a, 0x4e5417a04aadea53, 0x43a42c6ab545868b, 0xf4f60fa423b8d0ca
        .quad   0x7937f33668373c05, 0x52b49ca73aa784a7, 0x101d788bfa96c738, 0xd62e7a1103409b81
        .quad   0xf158494c4fdd2cb8, 0x44b70b1952334dac, 0xfa707b60e674e0a8, 0xbfbf29bfb3706b51
        .quad   0x374680850a551161, 0xd0366da7d7a39300, 0x382966620465cc03, 0xcbe2130ff8d9003d
        .quad   0xb309bc2fb6ef8901, 0x65f99dfac09810be, 0xd440212cbdfec918, 0x28a60b0927622cee
        .quad   0x1503775738ec9732, 0xe1f5e0eef5298b4f, 0xd8869cc295daa37a, 0x52b6c7e5adccb805
        .quad   0xa8487df0497f463f, 0xeed79b5af0b4442d, 0x353fbb702e807ed7, 0x224a4c0899d5e5aa
        .quad   0x5fb8ac729bed5dde, 0xe9e8bd93d1103bb4, 0x420ead95282bf67d, 0xb87d51426b836031
        .quad   0x5fb9fa5e3e949ecf, 0x7b501f26b695b0c2, 0x516a628a0c30040a, 0xb0d83dce7e469ba9
        .quad   0x45b5b8df9cd95c29, 0x2ee5213addaeb6fd, 0xd24a34462fefbfe2, 0x3fd219a7cccb080f
        .quad   0xddbd7a9fab72286c, 0x96a121e0bed3cb74, 0x8e6e1390525f05b8, 0x9da134a7e71ed187
        .quad   0x4a61da375d1bffa9, 0x580d18521d972083, 0x46f02e2fd5d271fd, 0xc58d83e0d8f1482f
        .quad   0xe7b4a2f5125a579e, 0x2ee094a9621f1414, 0xe6671336abbf342a, 0xf1b289f96ddde067
        .quad   0x9ca07db803b59e7f, 0x0dca54f871cd295e, 0x54b64dd2863ead6a, 0x6b4fd0c099c780ff
        .quad   0xa61175097ed9a189, 0x90bac4723f61e025, 0xa376d603b10720cd, 0x24838d1af9df5d54
        .quad   0x39f38c46240f11dc, 0x82a625ff9faf634d, 0x6dd3dc7c0b15a4c2, 0x27522f5ce45797ec
        .quad   0xd153f2f462cd54e9, 0x76a41a2f6a657428, 0x4b631c48d9b3ad07, 0x292a90207022923e
        .quad   0xd0911df9b6748dcc, 0x8c36dd4321e6c04b, 0x1096e510e4891525, 0x20f5ac2c49cdffc5
        .quad   0x761e681c4f9b6725, 0xd9d09ff366e4553f, 0xf9ff518cf2612a40, 0xe4527fd3c2aa56e7
        .quad   0x5fe690afe6c399c2, 0x2e5003f6862a7ed6, 0x0802774e66db923d, 0x0032e20bb2937f53
        .quad   0xe5c39c4e9877daea, 0xbe686ad7120d2685, 0xa70847a6ddfa4613, 0xc97e9bb246acf5ba
        .quad   0xd2801bd637e124cd, 0x20602e1e352ad074, 0xbac75dc3eb90ca56, 0x4d888adbd773f034
        .quad   0xb71b841a9c7e9aed, 0x2a96bc5fa522ba27, 0x415198547a891266, 0x8b6099a139b8c249
        .quad   0x20dab1c5589b662f, 0x0a8b25dddc29abcf, 0x20135f12e217ed15, 0x9175bbfaedf0849e
        .quad   0x6877d449be486f23, 0x21ee999582eff0e7, 0x75d5be0ac4dd0b69, 0x9d3fcc4ffdd941c1
        .quad   0xf8c873aa47f66460, 0xe453080bdb85a22b, 0xc484973cd9799ec6, 0xf4fa612c58dc0e1d
        .quad   0xcea7b73d2f2295e9, 0xeb64ebb149afacf9, 0x0a567d6ed263977f, 0x309bf44ba12a8e18
        .quad   0x502fffa560afe4d5, 0x20368d44f5bbbea6, 0x9b1caf84d5f20582, 0x873b3196e6239b4e
        .quad   0x6d2f107c2c308f04, 0xcff81f76c250eb57, 0x9b2fe8473299984c, 0xa9be0f1b2b159419
        .quad   0xb6c53f92fbcae5c9, 0xfa8e9a3a73775d27, 0xd599530812bec9a3, 0x9852207055d8e230
        .quad   0xaf755ced266067c6, 0x72c1361f586c0af3, 0xffaaa1c1697d2b9e, 0xdc1c470be8de8bd2
        .quad   0xe0f1704030b609fe, 0xc8fb9716bca8fbda, 0x0e6180e09e8727e9, 0xce5ea11ad9abb4ef
        .quad   0x6c9b973f7048e7ee, 0x0aa8b6d4779cbad9, 0x07e836c957920d1b, 0xe48a68dd7d2d555b
        .quad   0xb4459a1399070a11, 0x37f65edcd5e0b160, 0x1ebe934b6f95380e, 0x7610f1966fe0cd73
        .quad   0xab55b7916b1a8b51, 0x0f77a56a4486ff6f, 0xe7149c4e32c2ced5, 0x21143a755b5c4176
        .quad   0x111ae002b486a49f, 0x6ade4cc1f756312b, 0x528d88d1f9bdf103, 0x5445a8827b2f240d
        .quad   0xb6b8edc34e9105b0, 0x7835add6c80263fb, 0xea38578fce45190b, 0x2ce134b459f1a41e

// Block 3
        .quad   0xcfb9a92d23bb42aa, 0x07d6a77af3e5c9e0, 0xbbd21ddd0a2541c6, 0x3cd155f23a641a8b
        .quad   0xe75fa7a919e1a6c3, 0x161a64e6f0405310, 0x33c36b012576dd13, 0x2fca3bd822f00d45
        .quad   0xc9d7347f4aa1128d, 0x34b72ca7108eeb3a, 0xe79373ecdf7cb7a4, 0xb7bb6101f6ac8907
        .quad   0xdb1c4ba748e05794, 0x501c112b45a4f946, 0x84b3a90ea23d2712, 0xdee561e3f66bd464
        .quad   0x29818e02ffbd1a15, 0x03de3ed531d4cef1, 0xe91dac27d035fbfa, 0x0416227ac4e1c3f1
        .quad   0x051174fbde26a953, 0x42fc37aeb64d4549, 0xb8effcc0456f45c3, 0xc9a4c40e8035a956
        .quad   0x27df22c383391e5b, 0x2f6fb1287ce1cec0, 0x7e3e93b6bc93ab08, 0x95f217f7456f3aa9
        .quad   0x8823eba205628c53, 0x11c6145d41c907a8, 0x4a4395fa2d149be2, 0xb9c3d5819bb56ac7
        .quad   0x6f93c1889de2a2b7, 0x052ff5949f9a8419, 0xe358ec32e908749e, 0x50fb543fd94a3276
        .quad   0xb694474faa05ef6b, 0x7b66fd475f086418, 0xc6214cd780dff7b4, 0xef095450b8b01ee0
        .quad   0xf0e2cfbfbc473d50, 0x4beb121dee2d1592, 0xd599e9f035e42677, 0xf03bc1d6a313b254
        .quad   0xf8955f65957db1fb, 0xc2474c8360fdf9eb, 0xb3e78b324ac62dac, 0x0fb10e5a7f28e536
        .quad   0xe5d0154a77bfc8bb, 0x5e3b2dce96935695, 0x615072285e41f88c, 0x07a8f89fd23f5cb2
        .quad   0x912b9d99d75b4037, 0x21072f5d9b3f0b9d, 0xb503855e0a239e18, 0x5507e087d7331a38
        .quad   0x73c835e927d06ae4, 0x1721e0d94b3fcc4c, 0x66284638d36ca9a7, 0x1139a6dc56db23d3
        .quad   0x0659788fa5f661a0, 0xcc1ac75094c22b03, 0x8a911d3fe14a4faf, 0x3721a1261054df96
        .quad   0x1fd61cc5922e2862, 0x9bf117c09a3bc4af, 0xd67c0e2acd037b18, 0x34e781281c33dfef
        .quad   0x31638a54564ad37e, 0xc84e736f715aaeea, 0x306a1bf4568d6b8e, 0xa432bb2b7e21a0c9
        .quad   0x99ee65cfcf8e0e7c, 0xd76a342b09a7a9d7, 0x81637b7dd11b8a6d, 0xb2d4f685e671f044
        .quad   0xb31f9c83df5822e9, 0x8b377654ac819e22, 0x64bea93105affd3f, 0x0920484949641636
        .quad   0x031ecb521f8db17c, 0xcec08e1e620c1d84, 0xefe1739dc47317f9, 0x137d5ef5be0793d2
        .quad   0x59685df9f79a643c, 0x6b3f9692629a7b14, 0xc74675f6d57ea4c1, 0x3e890f58521a6c73
        .quad   0x33555c2d1460d44f, 0x9caa581bc2e3578b, 0xd76e35f30b0d2897, 0xe36f4c12fbbfd0aa
        .quad   0x28dd3c53f111a190, 0xaa6782b4d6194664, 0xd85ab9e77764066b, 0xe25c5bf8c09ab6f5
        .quad   0x91f2a0c1f6f2e980, 0x8dcc9888e7c63f56, 0xb6450f5d0d08e016, 0x34004f8c72d98fa7
        .quad   0x527c0256004dbc7e, 0xb0100485dea9044f, 0x0251c03d032ae1be, 0x2571eafb3733e7bd
        .quad   0xe984ebe3ac64e261, 0x230232cd4a89dc45, 0x9586ed22d2781bf3, 0x1b72a016f30093f9
        .quad   0x6d68d3be2c7bdc66, 0x72b08f15085623c7, 0x9c0b23f349c61a44, 0x827f1683af999e96
        .quad   0x74af79d205f9e697, 0xfd03305b07e74a0b, 0x20d5560442f33a24, 0x03e3084743084111
        .quad   0x9e8396ca3fdc878a, 0x91f70aca83e7c6fa, 0xcc63e8453cff1fd7, 0x864ef393443f9464
        .quad   0x49bb5efcc8f163e1, 0x3a5745b1c47f251f, 0xc5174a11bdff859b, 0xbae8c178c1b73ac4
        .quad   0x27a3e4bdf96b10f7, 0xe893a4276dd81576, 0xf8b6d035d2463b8c, 0x724e45336e07591c
        .quad   0xbd0495c74b860e3b, 0x325b2875da1fc9da, 0x0c6d304e39604e1e, 0x20c29b2cf4e8040d
        .quad   0x4a52a521a96cdf40, 0x87bbfbd792490664, 0x6dac08fc97f0ff68, 0x05b20f25b1bc1efa
        .quad   0xae7a185414867106, 0x7573c4914de48922, 0x61c8961f4a5dadee, 0x225a0cf9cd3ecaa1
        .quad   0x97af5053db6d2625, 0x02b13551b6a6ad71, 0x6a882ea678062e93, 0xecf6b2c22edec202
        .quad   0x3f6f2274586e4638, 0xae50bf90883fd81f, 0xed545326ff809efc, 0xfcb2f8d6d25c0e1e
        .quad   0xd0a583689fc2d75b, 0xc6154e52f00df51c, 0xe01e222336993126, 0x63b7bb03dfe88ea5
        .quad   0x96189f994a90ba3e, 0x6a4bb39c4ab2b71f, 0x09f2c04391fed134, 0x4f251595de8057b1
        .quad   0x6f826ba5ea76cefc, 0x756e6c9f6f21991a, 0x031767110e218b28, 0xfa222caae3c2de65
        .quad   0x6dc7a3928af56144, 0x9767800015a630e8, 0x04fc3f7ea5273c43, 0x94d1ca56c43229e8
        .quad   0x682555bb642fe8e1, 0x8ad84d1a7787f8be, 0xcad6d80c735bcd68, 0xc1daf1c82558ddbb
        .quad   0x5678b5c61fb90748, 0xc83fc622846bf417, 0x24a7dd8c250373f2, 0xb51fc61b3f16edfc
        .quad   0x97f3e77552e17059, 0xee52248411b5d8f2, 0xd814f5de2334cf47, 0x6aa4fd999d69530e
        .quad   0xc4c3b81ed7b541aa, 0x68b455be3e317eda, 0x7233e1fff1951088, 0xc451389fd3b6f112
        .quad   0xcee80be152795925, 0x38f523a4ad27a6a7, 0x7a3d651f6fc8c6b3, 0x2455b2022f09b2dd
        .quad   0x34b14f6c6e9720d6, 0x477016f5a1a0f379, 0x4a243938dc8d3fd0, 0x0fa5aad6863d97ae
        .quad   0x5fc5c91b0311d078, 0xe712665b61161167, 0x2d47e02a9b26eba4, 0xe31f544f8dda9551
        .quad   0x7a0c1601848b0445, 0x0932f7b85e137323, 0x25f74f3d1d1f7e4f, 0xcd2430e05386badd
        .quad   0xea4c7fb2ded90562, 0x2228ac16312cad7a, 0x4e635dcd6429c2e6, 0x6a0956b61e021344
        .quad   0x57c661ca82239948, 0x132ae2b2eaa3509b, 0xd32fbc1829edf9c6, 0xa7abc7e1e0316f33
        .quad   0x305d931fed19c7fa, 0xb866234954f65c02, 0x5ca260f198b95517, 0x6c206ddd13a68799
        .quad   0xfe48027176041925, 0xfa333dd775b34b10, 0xef3f986349ffbed0, 0x7a851667d951f6b5
        .quad   0x61a62c5cf5b55458, 0xe0e4d15c2593c220, 0x756fa2f649a7eb05, 0x3f18834d2559feea
        .quad   0xffac52e77c13def0, 0xbaa13959fb371c06, 0x209583505e9a9c0b, 0x0c45a25d8cb00d49
        .quad   0xd6d2987c7e95a531, 0x82d495f19820272e, 0xba6d3a6c9cf3a2c1, 0x776821803589e9bb
        .quad   0xe1f247fcc443452b, 0x71cc03f14d48c4dc, 0x1deb2cc69b04e62c, 0x26f8c49aab1e3564
        .quad   0xb7bbf162a20fb271, 0x07c27fa5720e95c5, 0xf5f2546f5d260be7, 0xeb3e0c2aa69c6dd1
        .quad   0xd644fb89cabf0b56, 0x48c991e8149057c5, 0x655b31b4c71b6c79, 0x179edb960f78d60d
        .quad   0xd2d4f5cdaddd5cf1, 0x89a4eac679492b17, 0x73822489eb8778e5, 0xfd25fd5bed2b888c
        .quad   0x7608605c8a6d6d09, 0x985318189807df1e, 0x742cc05612cd8dc6, 0x56d82e625026020d
        .quad   0xb4200a6b2ed783db, 0xfee814e2cf8c613d, 0xb0198fa2bc3153ad, 0x4fcb3b53ad931ca2
        .quad   0x54fb622ad105d18a, 0x545af5806a64070a, 0x60e1229329832121, 0x1182dbbc36be50fd
        .quad   0x255ba934a4892bfd, 0x844199f45eecde4d, 0x2b6752d4fd8ccaa2, 0xc2de1163850f0888
        .quad   0xd0c0f70f204f930c, 0x834b2ee0b81a4e73, 0xade34877fbbdcb72, 0x7c65dade2b8381c2
        .quad   0xaf8d6d777dcc3558, 0x7a1071c731ed5475, 0x9b21b93e5d8ed992, 0xccdd99d3b967777a
        .quad   0x459e73f5c5f73686, 0x4e75652a816e279a, 0xd1b3058f51c5238c, 0x71c8eead10ebb26b
        .quad   0x7356856c9ee07a01, 0x231b2a8541f92409, 0x8c14f6412015d50d, 0xde0e6ffab562b863
        .quad   0x01f0688c4840cb36, 0x0dcac65b1446d7a9, 0xd9f45e5ef5d61764, 0x45968ef6540bdb5f
        .quad   0x72882984e657e098, 0x867fe7c2da074e14, 0xfd22cc159bffbfd3, 0xafa09ae9fe2d65dc
        .quad   0x1217db3ad8f491c3, 0xa88fdc9c73a46003, 0x74d3f4684936472d, 0x2acabe31b173b3b6
        .quad   0x60da729c8868c563, 0xbb9da54c59a12361, 0xd760d108efa8f66e, 0x5a7af862b99b57a2
        .quad   0x49f3fe7915417c3d, 0x287340c4a4360387, 0x2ae924d8488d9bd5, 0xecd8796b12dc8463
        .quad   0xcea5a971c43c78e2, 0x409c19aac3afb3e5, 0x947e0b7778faf2be, 0xed98ea57f64ecd79
        .quad   0x395eecb0d20ed1e6, 0x0f0f9a174fca790f, 0xa00d15ce3258f82b, 0xb8606dd78b1ced03
        .quad   0xac3e959673e72a5c, 0xd8bb8f0b4a91cf79, 0x47f6baca5ff98218, 0x1144195d18e5c7e7
        .quad   0x1eaf8228a185596d, 0x258d47515c6d8c6a, 0x94ec6eb02048c655, 0x1e812f6c3256e7b3
        .quad   0x4a2312ea7f7da658, 0x9c152046816a07dd, 0x3d62c5ad227be0b4, 0x296e3c2c3d54e1ca
        .quad   0x5bee4d4c0d261f70, 0xd1ca74a8086b4e97, 0x61573b63b5b633ae, 0xe46adb02be011494
        .quad   0x8167b724f75d6d81, 0x9b5def63f2c708d8, 0x32ec9ecb1f2e7d32, 0x4d0cb305275ec7b1
        .quad   0x4b97123384072418, 0xc359e127c824f47d, 0xb359e981b3d6e1e0, 0x4b10086f0815dbac
        .quad   0x61e8f6dcb34db238, 0xfdf554406bdef78a, 0x7a491fb776c84f20, 0x4b37d8ab21d8db93
        .quad   0x4daa02f560281ab3, 0xdf87452026663bfb, 0x6103252f58764c2b, 0x4fa284af259f29b0
        .quad   0x4f0c437ce2b3efbb, 0xdca239283d284d2e, 0x1d19013f5a99e95d, 0x192ee9edbec97112
        .quad   0x101fd585cb601cd8, 0x8e3384fe5d653f0b, 0x00fc317dcee98124, 0x98e403657e32fa50
        .quad   0xcfc67d45a60b00a1, 0x9d14bfd2c9589275, 0x995b397da8ba4e43, 0x872ac63844d0b496
        .quad   0xc44727bee1840187, 0x0168901b6341010c, 0x979fca48a6a7bfbf, 0x90d6aec8b8f41af0
        .quad   0x1eef106d393da390, 0x8780c73f49b02d20, 0xaa7bb6244165b10f, 0x82a2762f10c9eed4
        .quad   0x048cacc62772dd19, 0xebd10470f5fdd392, 0x96babb10e149aad5, 0xce1a9873a86e11e7
        .quad   0x4f5042ffd7df8c2c, 0xf239675fd32dedf1, 0xcb1b61ec4add0f9a, 0xa47c0aad2ccb7033
        .quad   0xd71d88471baa9e50, 0xe826ceedaf2fde9b, 0xe5585974e549b3f1, 0x04d49a93fd847eb3
        .quad   0x2d80c2d4f049deac, 0x67423bfec7aeaf3a, 0x13482860f150059e, 0xc32f13bcdaf04e86
        .quad   0xdad1e3ce209fdb1c, 0x326079604ae54b86, 0xda523e2e2d042df1, 0x60cfde55c2b07e9f
        .quad   0x882ab184877c6867, 0x7f65b00531a990e5, 0x59731acda1b8a028, 0x955cfa22cb568f82
        .quad   0x8e6990dedac1d4d2, 0x023ae4cfad0e4432, 0xf060da12d7df35c3, 0x275a34da6777db0b
        .quad   0xb2417732d13a9dd6, 0xebcd688ee33d33c7, 0xf0df57253b856e25, 0xc543156dff42f181
        .quad   0xd3a0630a5ca88ef4, 0xf328435e8edf4a97, 0x186d7c92bd42a54b, 0xf998bbc8dafabbe2
        .quad   0xdfceea80626dcf5d, 0x0296b83884c7e80c, 0xea2e9889489af622, 0x742111a5afd534bd
        .quad   0xde441ab774ce91dc, 0x3516a8c7475506ec, 0x7480dd29e8c9a79d, 0x2b2b004b7a2c3c2f
        .quad   0xb499bb5eaaa7218d, 0xbbd4cd9f3654127a, 0x686989b218fb0792, 0xb5f2798d2de85b06
        .quad   0x67dc03d632aa9174, 0xa7e456cf1eb979e9, 0xa56af6a551860142, 0xb025bc7745d9fc8c
        .quad   0xf7796b522e3ae8a9, 0x9d9e3b926a02c035, 0x60f1554e028f8378, 0x9e2c21bc2db8fee4
        .quad   0xef5594acec65351a, 0xf584f4ed09ef30af, 0xb97f45491a1a4f90, 0xcf04d52c57e38d1e
        .quad   0x2ecc440cf5588a6e, 0x3ab13dc74e9f7055, 0xe2ebad564d828635, 0x2897a852e8ba1cda
        .quad   0xd5288d6665702cb2, 0xbb182bcf57a1dc93, 0x1774d1d6f3a5fb1c, 0xca3510bce5c60cd2
        .quad   0x0f869cc9a3da8e6a, 0xd53997a0ef6d0572, 0xb8c3dbc40c7fafb6, 0xc132f509b648e74f
        .quad   0xfafccae240420d75, 0x6f075cba8e32fd8e, 0xf80be61ff3f7182a, 0xe9481d24fe70a192
        .quad   0xcca6d89a81f19bfc, 0x7febee8f5db37a3d, 0x87a0a5147db44a05, 0xc32fed8d36c59413
        .quad   0x3251cf82a56a4636, 0x49980df43d3a4d61, 0xd7483553964bf80d, 0x4b9fd22ac6467773
        .quad   0xbb57e802bf447c80, 0xeb327ed9ac30069e, 0x4e98de55193ca370, 0xf01539a9bf8df89e
        .quad   0x6ce6950f243de9aa, 0x50b3cd94e99aaa77, 0x7a91c88698139db3, 0x713eaf5381b53741
        .quad   0x9ac879db7605c3bd, 0x774daeb7b2bd1796, 0x4e55a0a409972fad, 0x63007edca86ebd13
        .quad   0x453e76589b294de8, 0x36482cf0811ed8c8, 0x3ff067b0380fbe68, 0x1a64b5f5572a92ac
        .quad   0x746c76a485098e4c, 0x401d409fe4a5aa70, 0x56f30f2ebb6a763f, 0xe4206099f7269444
        .quad   0xca9dce12651d2572, 0x1999cdbc02bdd41f, 0xe8f6e03832fcdc44, 0x8efd254993ed9d0e
        .quad   0x168ba7cbb9b2bbb7, 0x7ebc9e34a905a06e, 0x5275b89254cea9bf, 0x5d28b6e02b9533fb
        .quad   0xf4b81be217f5dd8e, 0x2b4702fc9bd9993d, 0x8de2c643d6512bcc, 0x9179dc03f1c4b5cc
        .quad   0xa0571a15f17234c2, 0xda94ce96433166ec, 0xb8b8eb6dcdbe683a, 0x1d96aa1f052772da
        .quad   0xafc4bb4d5a7ab92b, 0xe8becb1bedab0e87, 0x7730ef48f666d0b3, 0xcf5bd909504b5f49
        .quad   0xa40b7d4aad9c82c8, 0xe55d45dd6a0227c1, 0x4c7d351bc96f7028, 0x2107153264f76e3c
        .quad   0xaeb0f0f6a9810041, 0xbda531558a785082, 0x2c9a6d38418cb453, 0xcd40a60fd4542b9b
        .quad   0x20e32c705bfc80e6, 0xfcef3ec97663819d, 0x59636b9dbb28f168, 0xe9540530ac2caa2c
        .quad   0x876d746dac1a8b86, 0x16d62d2bb73494a5, 0xf4d4aeb68ee69b9e, 0xb97d44c49b29b6d1
        .quad   0x943254147b38598d, 0x8b9e43fe9f1ca2bc, 0xdb10e308a6ef5089, 0xbd38761adc9e22df
        .quad   0x28449c08380f996a, 0xd87073ea89e94a57, 0x74a9ed41509eb9ec, 0xb3797ac745ebbc58
        .quad   0x3d4677f921f98bf4, 0x3ef2233917f96f97, 0xf4e8b6941a56f6b6, 0xe2d66625797c481b
        .quad   0x91eb8009c8074393, 0x106a76f51c6f8168, 0x9303c1cbf6d29c5c, 0x424d7a322a55bcf1
        .quad   0xb3872825515639c3, 0x849ff785aeafe14f, 0x94f8520a070629c0, 0xa7b0d66c7b5fa5b0
        .quad   0xb20d59f1304c8813, 0x7ff64ff34d61e5c2, 0x74d565c3d9cb101e, 0xde1cb29587be548b
        .quad   0xf38ff94ffb0fb7d3, 0x5e35bc7b3e1fd13c, 0x25ac0a47d4d07c5e, 0x64bef2a764469a04
        .quad   0xca0090b0872b4f6d, 0x82feb7ce9ad24606, 0xc87807f0cd2628fe, 0xd644e2a376204f7b
        .quad   0xb65463304950ff35, 0x94b00af2092aa92e, 0xeaaa72d4b04fc9d5, 0x9d0d644e3f194aae
        .quad   0x7e0942a7db975e2d, 0x7a0b940e4ecfc45d, 0x72fb6d0328da062f, 0x832b3afaa23b093f
        .quad   0x32bcdf2d67d2b2ce, 0x7a8f9fd8e0204c6f, 0x8f8cbef4cbb99e7c, 0xbda5ee6c23081f69
        .quad   0x88e93875d07e3aa3, 0xa8b9614a1a9b8cc0, 0xace877316af5f624, 0x4929c57e58676c5c
        .quad   0xe960b076041ce423, 0xd856241144414c0b, 0xac315c4d387a5a8b, 0x903801449aa7d1f9
        .quad   0x72cec686dabefcef, 0x7e668f361dda1735, 0xd6b226648eed12d8, 0x881ce35d1edb45f4
        .quad   0x5765cf4db5d4496b, 0x490213d1a84d81ca, 0x97348e18bff1b39c, 0x57cbf1760cc5c9e8
        .quad   0x1dff0dd0e2703f8a, 0xaad4de876d546d6e, 0xc18eae7da9ff5e00, 0x57f6f000c2c14492
        .quad   0xd923cf97c5d59741, 0x3009366f493deff9, 0x0c2125a34aa02a0b, 0xad1fb393cda94340
        .quad   0x90ce248b814d289b, 0xcce855981085f6b9, 0x2875a0431f9e83df, 0x782cd2c2250e5dae
        .quad   0xad6ab74a2e8c693f, 0xb03c5b7ec55c890e, 0x945f85e920480b0c, 0xe6de19cb7b20632e
        .quad   0x25df4d0cbb66808a, 0x0f60e4611e807f91, 0xf3f6d3d6b135f532, 0xd02c2ee8f352fd0e
        .quad   0x96ce39eeabff7678, 0x25033e29673c23cd, 0x4c78c0ceff70229e, 0xa5d3ac25b6520d97
        .quad   0xad835d38664725e8, 0x4e7a5f3b97d7c221, 0xf4ddb5d39019584c, 0xd32a7522ebdc09d5
        .quad   0x2bdf6130e61692ea, 0x1cea856dd6932a06, 0x0c67b206cdfae405, 0x70307d666b02c8b2
        .quad   0x3fc78c6b7bf71aaa, 0x842521a0fa19d282, 0x5fa979337de1b3dc, 0xf41e17e7c1678526
        .quad   0xfe5c314af78bbeda, 0x07ef6702da836050, 0x4c4cad86d1eb13e0, 0x6a92efc393c8ee6b
        .quad   0xc68024e828b12ce0, 0x7706e758ab5f9a23, 0x72d82d32d82240cc, 0xe762e3840dfceddd
        .quad   0xceb0cbd8c9131bf0, 0x62617a0f600e384e, 0xdc8f6349dd2f780e, 0x612283633ef7d98b
        .quad   0x92928bfa98b9f63b, 0x79f96d935d14b57a, 0x07a1a3c9055fd164, 0xbcc520b492a04229
        .quad   0x9b86c3a32c505c44, 0x400c2ab67cff467b, 0x8093742b7a055a5a, 0x0ed1c6aef32ee562
        .quad   0x151a0c3e8a02b444, 0x1b656744724a4670, 0x8c3677ef10361bd4, 0xdc84833a02b5fe92
        .quad   0x017a03c804d4bd8d, 0x8378d8bf5f2f0a37, 0xed2ac9b3f8d33cd0, 0x2c4ad15240d7b3c1
        .quad   0xb98324e39ca69339, 0x51eb8304d4a27c47, 0xa52df88e4045a138, 0x06906ac24b5fa863
        .quad   0xcc4e9de15d32b353, 0x3cae5ae181af400e, 0x6afc6c0e70979b23, 0x08eaf956c4b1151a
        .quad   0xc45d819cd3b8eb14, 0xedf3087238713732, 0x4e96af24189c2c55, 0x7c3bd375ad845497
        .quad   0x1fcd7788ce93d83e, 0x8e699b9857fd058a, 0x52dc871ec72ad198, 0x05d0cc0e061122b4
        .quad   0x87695594585ede3c, 0xb7a4880e1017d7ab, 0xd92b614679246217, 0xf96c647299b2283b
        .quad   0x675b030d08ebcd3e, 0x53ad5aef536d1d69, 0xd78914a7e531f187, 0xa30b78b4f3f9bf29
        .quad   0xc4ee599bf9ab50eb, 0x6edd024c662ffbb4, 0xbc4f6329faa16c44, 0xc028f6a69525b3d4
        .quad   0xe6b60e92c6593fc2, 0x7442840c4942a8ae, 0x8a232f9360d15a0e, 0x0925de079ae27cc6
        .quad   0xa9ab1a48740a1d62, 0xa16aa3e58722b959, 0x7893e6bb8205ab78, 0x03b607aa60f6cd18
        .quad   0x8cee9d761a656b21, 0xaec4c570d84aa9a3, 0xc7b97ba475899f32, 0x338040ee3382c578
        .quad   0x66b1433f2093796c, 0x19e2f2b89cddbfa2, 0x5834f42baa691a97, 0x1b9dd119b387b6d1
        .quad   0x0a4b922eb38c66c2, 0x8f0a99bff8bfc4e3, 0x1de7e18d996a0691, 0x077c4137edf43c88
        .quad   0x3b779e9e74edcfca, 0x440467ae0be8c16f, 0xd11df4ee0681be09, 0xc3c08b4a536502f6
        .quad   0x8447631fd0829357, 0xd8e37ec4d1a23ad3, 0x6694e5563d829fed, 0x397a9d5081a5a5d4
        .quad   0x7236428ac14deb89, 0x3d896c7a3ca4fd8f, 0x93ec4caa178381f7, 0x7b6d6bc8ad0f647a
        .quad   0xe90d45dd7cdb59ef, 0xcea647a71065ff51, 0x7af4207df09c1ee3, 0x5a88bcc2add5e162
        .quad   0x8fc621e2928716a3, 0xa78df72ebc32e0d2, 0xc0a7e78ceb0f0aa1, 0x72c93bce538684a3
        .quad   0x7cdfb7654a26af16, 0xa15752c3a8b5a1ce, 0xfb4cbb41ff13283e, 0xdc564330bc28d5e6
        .quad   0x6bdd4523b54ffeac, 0xf56b62c2f18ddb30, 0x683550d0e0b4384a, 0x43ce9becd2bd4efa
        .quad   0xe2456e6988d9e77f, 0x15cc6ed1c7a8a145, 0x909d0f7887f7de8e, 0x43868a95c59e66a1
        .quad   0x9ee474c0eece6625, 0x28c68a97430dcf91, 0x90cadcdbe2d9d3e9, 0x03faa4dad857193d
        .quad   0xa3b51ad9b90731c4, 0xb1b68139b5be11b4, 0xe0f19d1272ee5e18, 0x0e5c38a968463c70
        .quad   0x358f4337abc5f939, 0x7be57a925c684b2b, 0xd91b1139c308a3d9, 0x284ed6b61905b96a
        .quad   0xe04213213816d443, 0x1d95d447ca8cd88d, 0xb31584548b2ccaaf, 0xae92e817f85a6c4e
        .quad   0xda2feea2f1aa2a6b, 0x5845d792290d768f, 0xa48a71f413276c7c, 0x492d7099bb677272
        .quad   0xaa2abd90cefe1cec, 0x1ee3d989459c0f89, 0x77e25e3e7359e569, 0x17e8913af403f84d
        .quad   0x095e5ffa9d3f078e, 0x6b73fd05bb6edefa, 0xd0809fe885ba1b7f, 0x49824a32eb59e401
        .quad   0x9ea1c48bbba0d01b, 0x5c755dcddf70b7ab, 0x4fb443410cf030c2, 0x920719138757a10e
        .quad   0x77f90d008663cca7, 0xfd5478b08c8649da, 0x7a98cbf818cca9e1, 0x584408bc0aefae00
        .quad   0x97673e122223ceb4, 0x2c2f4ec4c73c20ca, 0x66483e1350a82536, 0x7c13269f81cf31ec
        .quad   0x7f572ac847cd2734, 0xa6eb163eedad3907, 0xf5d3b3888dcfd4f7, 0x2c5dd675ee0b0301
        .quad   0xf8854581eb5fc2ef, 0x95a92a9204ebf079, 0x0d785495c7d70b6b, 0x8d26a87c741816cd
        .quad   0x7d053aa885161082, 0xf9d9a72113729050, 0xa12deef6020a609b, 0x4b6243649e3be127
        .quad   0x9560891784682807, 0x44f930f58edfac13, 0x1e7b16066be8ea4b, 0x24d1ddbc8e1fa953
        .quad   0x6879d5e49bb95cfd, 0x400bc25f20b48fdc, 0x58f3f53ae7e5af59, 0x442a919eb3292a8c
        .quad   0xe330be6035836e62, 0x6d5c0fe1bba791c7, 0xd45d3ccff405e871, 0x087b6d6f6e64e9d8
        .quad   0xc09aa5a131e2370d, 0xc4bf9418a5a59a3f, 0xb6545bdab961719a, 0xf0aba76504988161
        .quad   0x97fb747a37634309, 0x6779abe7d9301137, 0x36e98b483e2cc95c, 0xa2eca0a60b43e183
        .quad   0x8ffad9257011f908, 0x32b5c24dea39816e, 0x2b1276d65272213c, 0xdb75429d1cc96884
        .quad   0x701c1548a50ab2b1, 0xac53457c6085cb81, 0xf3a2392607a2c08d, 0x6ca2296a0e3fbfc3
        .quad   0x6ca437fc7b5307e4, 0x0af7e5dde64d3832, 0xdc959d4faa4c2f8c, 0x59d1caeff7dd5f09
        .quad   0x3bf6662b2f5df234, 0x077b0b0ebaceca63, 0x3ef04bb4c09fb3fc, 0x4406f4d9308153fe
        .quad   0xbc5a639c042490e4, 0x0fc511b12a6b1420, 0xbd8e2a29015cf895, 0xabd24e30beaa7e97
        .quad   0x803dc076847a7e6e, 0xd4bce044ee56c470, 0x130bcbcfb38df026, 0x85954851f993fe1d
        .quad   0x08e04bfcca27d0ca, 0x6342819fd53919f7, 0xe200d932fffefaef, 0xb97abf22b9d526ec
        .quad   0x7374985d26ff64a9, 0x43981917efa1b29c, 0xe52b86336f8011fe, 0xac0b105441045461
        .quad   0xd0d36b87d8fbf956, 0xd6fbf529977cff7d, 0x11aba8fcafaad2ed, 0x7479d548943f98bb
        .quad   0xf6509fdae88c5c50, 0x06ff5d277cf19e3d, 0xd03d85d9148488dc, 0x6a8bcc8a9a013e59
        .quad   0x91169ee9721be9ac, 0xab8b2b2568cceae0, 0x9d03c4c2b386496c, 0xdf0d92fa28ef5807
        .quad   0xc977cba6bbf182c8, 0x4d14b9fb01c2e20f, 0xfce67fbbca2b6e95, 0x2b905037b20463d6
        .quad   0xc0018e06e441841f, 0x8cfcabcb845e8e1e, 0x309a4a68a06c213c, 0x651215a08d75cb92
        .quad   0xb36022db8da0edc9, 0x8291cc1ddbabef2b, 0x2980200f0dc19e6d, 0x5aa1b404fc5d6da0
        .quad   0xda53e0148f174eca, 0x603bdfbf7682a69a, 0x9b475147b17bd06a, 0x06c4eda966ffb329
        .quad   0x5e979fe72f46e71c, 0x18856e2d09328789, 0xe6b0cdfb7e13d877, 0x5336621236177bf3
        .quad   0x651d927639e5a0c7, 0xf6187f30c869080c, 0x2a69f848bdc2e8ab, 0x4bdba7e139cbae82
        .quad   0x8d6918f0a49aeb41, 0xb0eb0be15bd747a7, 0xac3543f92406918b, 0x5961d17e6fea8b86
        .quad   0xbea4915a25a4c6a9, 0xaeb2424433edd041, 0x29954347fb6a176f, 0xca3f8d1f657b771d
        .quad   0x2494f6538bd30ad9, 0x4387090de081b496, 0xedb6e92783645ba1, 0x0fd2f390ab9f8570
        .quad   0x89c5ab3a6c6ec418, 0xb0b6a1d9e98e7150, 0xc71bb31aaf92a20e, 0x93c7b373c3ecf985
        .quad   0x0927f2c21e79eac3, 0xf163f6f04e2d2e61, 0xa2584d3974a73dfe, 0x5e0986fa7cc1175b
        .quad   0x1f89d1ecf934f00e, 0x9af4c3c86119d257, 0x010ddc7ae8bf6494, 0x1964d344acca8756
        .quad   0x26c07af015f8dfc7, 0x4c8eceec920fa623, 0x239591e04b8eaa5f, 0xdf07b0a4135a408b
        .quad   0xf004150c4c10b16f, 0xbec816d631817184, 0x4d3e45db6ab672df, 0xf0d449c3bfd9eba2
        .quad   0xab59747df08d3fd8, 0x5bd40542aefb76d8, 0xf891be6a1dd06fc9, 0x308ce580eab84cf9
        .quad   0x4596676bd5b084b4, 0x1a9f091873d7397d, 0x45cdd88edd7815ca, 0xf998e10002d0a8cf
        .quad   0xfbd587c2ef8eed6a, 0x456e320b37c43b32, 0x27d7a147e93d8f29, 0xfe31815d50c70eef
        .quad   0x5d408d51576088cd, 0x0ce85f414ba5f863, 0xf1fc5c244ccf41be, 0xe2bf8bf41cbc9396
        .quad   0xceee77e0f08645d6, 0xdbd47a71a294528b, 0x453b923f599f477a, 0xd3418e90eb63e8a9
        .quad   0xdb70fa88ec1e3552, 0xf202e98deec5a64b, 0xfc0f792fe2a1d243, 0xfde03a64a55cab14
        .quad   0x609b696681155d5d, 0x62f084224ef02a09, 0x7154eda80c2516be, 0xbd6a326b3eac6bcb
        .quad   0xeaedf6a3f53e0dd6, 0x831c03596c1770f0, 0x8902dab4fe4e6ff2, 0x0c90b2d49371b8cf
        .quad   0xb028cc0e03d0391b, 0x78eef3fb16827dea, 0x89078d7ce59a2a37, 0x72627a0fa83c2639
        .quad   0x66241a5312acdbd8, 0x4304c6886856a88e, 0xea9189a148dc8359, 0x85b178d06cc8cd7d
        .quad   0xc76e9402fd0c9242, 0xb518cf9d3fb77cb0, 0xb8738abd98f0d5a6, 0xea62ab2fc897efbf
        .quad   0xf2841646c02cc4ff, 0x74eb66f94045b5f9, 0x7fe91172bf0b8e25, 0xb43bfc60fa45bc35
        .quad   0xd44b6113dabf7b9f, 0x095d1332bd292209, 0xa75b049517c4da6d, 0xbd28c784f626fa0b
        .quad   0x7daa19c51d8953a7, 0xbc1861df81606b4e, 0x225cc416b4060e11, 0xa6091fdd409308c0
        .quad   0xde7094dabd0b63ea, 0x21c19edfd207d508, 0x5bc6dcc330300d89, 0xce83024d1dbf4fd1
        .quad   0xcf18c29ad0fd331e, 0xbc8b4296025b93c5, 0xee383bec34d85228, 0x5bf0e9d5520783b0
        .quad   0xf5fbd56ffae0f840, 0xa756fde8d7d3ab78, 0x9439da0fee8f234c, 0xe07714daec408d80
        .quad   0xefbaf2153044fc17, 0x5ea157e0392fd0e9, 0x09bfb3c824b77fc4, 0x98fe1434942c6ef7
        .quad   0xb167e68b6e0f8430, 0xe51ae76619700c12, 0x7543db296fed2c53, 0x4b8d8cc05ecef96c
        .quad   0xa40c640b49ae751a, 0x68ada8966e624060, 0x973de6254b8d4020, 0x861ab872de61ec21
        .quad   0x08e5a8bedb0da3d3, 0xaa6191c3eefbcf3b, 0x8de6fec7321898df, 0x3d248744a659b3d3
        .quad   0x5d9685dbb12999ee, 0x527115574379c417, 0x248d8340b3593a3d, 0x6f186a0ec4f01803
        .quad   0x856756d1c3442c5a, 0xbc36096691771a99, 0xabebb0301bf9192b, 0xc824c0c2249d910f
        .quad   0x496612867fdb3940, 0xb999f43a8621fbd4, 0xdfd6acf909cff67b, 0x4efdeb4c6ba66b3e
        .quad   0x14b3602eed370749, 0x64903945dd43fbcc, 0x3bd91e7c12c16480, 0x230b5afe6dac28a3
        .quad   0xb267df900456b2b1, 0x01ba2c6280d0bf4a, 0x50e62b43914b4c3b, 0x4835111492f764e5
        .quad   0x793ccde34b77d5de, 0x836d359a23903714, 0x1408e12e7b97c5d0, 0xdff1b20724701d91
        .quad   0x49498248d8755817, 0x2fe533c7e0ebb4bb, 0xef66700bdb42d564, 0xa3c991764aca5110
        .quad   0x5548abb4e7740ee6, 0xdbb9e06577e54244, 0x3c54f7a75bfaab94, 0x945d7f8ad446c73b
        .quad   0x1941957935f11258, 0xb82d3888ee0ba9d6, 0xcbdf173d200728ce, 0x4fcee95255dbc2c6
        .quad   0xca033f4690951e28, 0x2cb6561fa11c2cbf, 0x3b44b59b5d04fdf5, 0x2cb0234f3e39aa40
        .quad   0x88781d9a26dd3aa1, 0x1d941ecf0e2d6239, 0x55e8ed4e03746d20, 0x2b7ae6ac6e2cf3c4
        .quad   0x8a6df974dfd1f034, 0x9267bc0f1944b4d7, 0x791224019928a2d8, 0x4683b2238d2d5c29
        .quad   0xfe1d40de69447b06, 0xf54e7147aa58fc1c, 0x966c7c9892031797, 0xcf6a2e0c3cde7e65
        .quad   0x28df7a325d136006, 0xf6223327c8cc36b8, 0xf9b6bd0e8f321831, 0x987a9fa38b3aa148
        .quad   0x3ead3aa8ecd70241, 0x0e05bd36a3b5d984, 0xa5beeb38cb0ead4d, 0xb68803bee3ec66c2
        .quad   0x1ac6d5e593e8a588, 0x2c2806f818d0c57a, 0x31c489b295e5c4af, 0xacf832b8b6e710f8
        .quad   0x6196fcf4816e0554, 0x8e2f51ef2a3603ea, 0xad7e087447021c76, 0xb5f19d7a7bf367fc
        .quad   0xf089bb69c5fd5137, 0x527164d00e6e8064, 0x2a1a4e1c2e956ce0, 0xcb88e854c970b9ec
        .quad   0x5ca9077089dff305, 0xeb87db5b68980b07, 0xcc9faf0c09ba3bd1, 0x54e895229aa8a13a
        .quad   0x1151cdf77159678c, 0xe08f0a812347a861, 0x0bc4c0734d1d1be2, 0x6fe56d0f2ae6f515
        .quad   0x059694a826f47856, 0x47faa9880d3ab94d, 0xb9cc38590cc35f4a, 0x14f1a705eaa8aabf
        .quad   0x55f4ca078d186a6b, 0xbd99de631d56cc80, 0xab92f43e445b3376, 0xbb4d14204c7a4c88
        .quad   0xbff1757811f21e81, 0xcdf5ef03dbefdd0a, 0x2a72a9d5632841d5, 0x48f53ff089137f2a
        .quad   0x430f7ac56a199433, 0x39270391afaa6732, 0x9e2f1e8483a86328, 0x1db63abfa10486e8
        .quad   0xb2d75979d6e9e112, 0xb67e6378cf3cc3e3, 0x48cf98ad31f8e4a8, 0xe8fb477e85a3d7e3
        .quad   0x89db5f1e39142d9b, 0x065d4813460a7d9f, 0xe28ce18c34024f9e, 0x58e3bd437223def3
        .quad   0xf2b174e7256e07d1, 0x2644e4ca6a0fdfa9, 0xf9f88ba7decd216e, 0xc04391e719bf6e85
        .quad   0x71e7b84dddead444, 0x6334a8e777a9c7af, 0x4b3fe6e70d1ea213, 0x72e95975c3cf2322
        .quad   0xdedba0ecbc66b2dc, 0x5e94dc27f647a0e2, 0x16c4f207aa66ae07, 0xf48c45656fc97b92
        .quad   0x53ce6398ae3f971c, 0xb5e992743737083e, 0x6926c5b92b4f6f55, 0x859f191822278722
        .quad   0x1d56c101f69514ef, 0x9024eb6f9c31541c, 0x7fa581f96cd6e165, 0x58fdb67a74ef1c40
        .quad   0x3ae564027fe27e29, 0x1311bcc502024351, 0x335a2bb9fe026726, 0x4ad86bd1c05b3c15
        .quad   0x25e3aa6321468698, 0x9adc5a4d77353547, 0xc5bf894d5684c979, 0x6ba26eda3850ec9f
        .quad   0xaf5a2e04565c4a94, 0xb7cdb6a2ef41635a, 0xa34d9e6766da686b, 0xe21c7b8a7fbf0b43
        .quad   0xf372ba8965ff68eb, 0x21aa43eedcbead41, 0x87ebbc209150a697, 0x93750a7c22576903
        .quad   0x1a00396a54a88019, 0xf8f7a6710224c27d, 0xeb1510d01fc9628b, 0x4cdf38a56520b659
        .quad   0x9da7cf2ee0782d94, 0xe72ca278e3891c74, 0xebe30f832d87eca2, 0x8d47ddf6dced43db
        .quad   0x3ccaf5e340f5eea0, 0x9dce591191f1c2e5, 0x070344f6155eb725, 0x2d14eec226885a34
        .quad   0xc74c19aedd7ee5f9, 0xc1413c642ea93f74, 0x32a4ec852c250f7e, 0x2e2797a6ac747fcc
        .quad   0x55f4c68e253db2f0, 0x7cbbdcc89ccb358f, 0x02f466274fa47af8, 0x953a34731620b6b4
        .quad   0xea44f6083e943690, 0x9a34f42c4de763a8, 0x4f11bc8f91fd9c7e, 0x2453529da3d36af6
        .quad   0xa9e188d2bce57e32, 0xead5eddeeb3eb80c, 0x415270963efa986e, 0x6a4f1da721d4c989
        .quad   0xb8846c6c46f6fd31, 0x75df2443ec326b16, 0xde3370fa63720abf, 0x59e1955c5820334b
        .quad   0x38fa314afa3c8bc7, 0xc97689fbf58d4c9e, 0x6cbb73b26d2d4e83, 0xe6d5273f8f682067
        .quad   0x83c971eb0c2808b3, 0x5be89da7877891f2, 0x798a7e472b9865f8, 0x1ef33b85c1cde3c2
        .quad   0x76226971e69246c3, 0x82215a567667e89a, 0x3316b634c8c6378d, 0x161ff774d8409530
        .quad   0xe733fbd7844920a4, 0x8c639ab4342bfa5a, 0xf88d77116b482417, 0xbf0dcd7d11f5d88b
        .quad   0x0ca0b2bbbf54069e, 0xdbcc3efceb6dbeb1, 0x996f5316e9a6d39f, 0x8c22493135108b41
        .quad   0x496ad672a10ebcac, 0x1f56df21b5e8eb7f, 0xc8e70f718947f294, 0x790071b4e499c32a
        .quad   0x961bef3df7f380d4, 0x22f13f48b414576c, 0x37a065347a735665, 0x47871b2e9ebf39f9
        .quad   0x1a580517b5442ca7, 0xd1703e31131d31d5, 0x3bb96112a79d4315, 0x2b99cc8b27c22717
        .quad   0x177e9ee8bd07349d, 0xc921d239e00f6117, 0x08291a78d526c470, 0xcb2a1506d2a3d661
        .quad   0xd97ed8a2cbfa0994, 0x12d6ee175f53ec2e, 0x6a83e0c6fe0903dc, 0xc0823a3063ea91a0
        .quad   0x32d2cddc41a8a4fb, 0xe38634fc8ef59de1, 0x5686b91fb2e60039, 0x4161fad352f2a4a2
        .quad   0xd3839163fd8141a8, 0x5f7663d940557edf, 0x134fa90344520573, 0xebf29ab5a8dfc4a1
        .quad   0x39f06fcc3d448fc4, 0xf3fa6ca0172e77bc, 0x7034b371d9ee3a10, 0x3eb9453994577827
        .quad   0x969a6b483e9f792e, 0x67fed410920176ab, 0x259503e3db908631, 0x6e770871fbc95490
        .quad   0x615ddb56fdbdb84c, 0x7137bfb92cbb8b2e, 0x715d530f3dea5db7, 0x604d7eda68a03f18
        .quad   0xfadc38093a31f6a0, 0xe2538df43309d573, 0xe841e74a6904372c, 0xcdabf6ea8423085b
        .quad   0x9486ea7838cd1893, 0xa2adcbce1442325d, 0x20e96dd6cb870299, 0x879deca620784dc8
        .quad   0xc3794d124a043bc1, 0xa622d712bafdc268, 0x5b7f7fe6e4880e10, 0x90ea0f131c88954a
        .quad   0x1ae2b392a3b30353, 0x095505b15b9f3898, 0x2fed4f0f87ce0000, 0x687ab831413a26af
        .quad   0xdcb07a2d35aebd06, 0x95762f6b1e5df626, 0x6c48c1b827513e56, 0x7ab7e9e704b04e4b
        .quad   0x3e52d8da4a3a602d, 0x4ac2a6d3bbff81bd, 0xc97568b931bdade9, 0xacd0c0c7038e986d
        .quad   0x28839f9ae40bffbc, 0x623877ada819632f, 0x5c408924fcd29cb9, 0x7a39623c6df464b5
        .quad   0xb8eee27081e3d58e, 0x9fc9c21a0e0d2709, 0x6d481ddc175bd1ce, 0xec34fa79d4d3e3c1
        .quad   0xe02ad1306ed7d0c7, 0x850155f748a7ddc7, 0xc58084dd1b768762, 0x55d148cae7edfb71
        .quad   0x2ff253710f3109e6, 0x08ab5da96350d78b, 0xef0edd90e9d97964, 0x1e5778f648597176
        .quad   0xec347e5ec85aa244, 0x5983c43b27650645, 0xfb465526a796837b, 0xdf3b11e0c63d29f4
        .quad   0x8866b58904db016e, 0xc4db7e7c2627a579, 0x8a85bbe39f969dd4, 0x90c1f86e060ce749
        .quad   0x41c0779af7febdd5, 0x5d18c70035929da2, 0x9f6e82a589fcd0a1, 0xc43e24e666096f5a
        .quad   0x3e08808970369696, 0x9e5bc30624e06b1a, 0x2720d57fbc4b9dc6, 0x3c22e2fbc8759144
        .quad   0xfc4791ecddb4c03d, 0xf0f2c124e67ff2d1, 0x2663b0cb803a0a26, 0x8df02633ac50746a
        .quad   0x24cde984dafc040c, 0x6d098970a375f4d2, 0xe8bcf4ab312f37f1, 0x7beb29de1d285c7e
        .quad   0x524d02fd3d57c8b6, 0x06c2d03b0733d872, 0x3e7dc4ea24e56938, 0x5370d06c09e71862
        .quad   0x81d85bf8633553b0, 0x11a0c5e14931b5c9, 0x2aa3be8eeb728360, 0x65534e59a0a75acb
        .quad   0x730b4231f181780d, 0x24c4732e873ccdd8, 0x8fa438b61d4243aa, 0x8aa1f06ac479736b
        .quad   0x802c87358d226932, 0x6621eea5284af247, 0x0c7c83f7cff935fa, 0x0731e6ca358c2287
        .quad   0x6c550f18114cbcbb, 0x0bbd3c154e0b7af4, 0xaf5847f098254c36, 0x77f157d1141e2070
        .quad   0xd4d3fb934a32709a, 0xab15e8cf05b47342, 0x9dccd4e5bb2f91f1, 0xc444f4626b639336
        .quad   0x5c9fb33968eb53f3, 0xd285143b05b4eb4c, 0xb828b8e4caf57dd3, 0x5fadecf5c053c978
        .quad   0xf5a1eb9bb0c8428c, 0xbf1d25a79946ddd0, 0x22c6923a732be935, 0xe9289111ee3ef8e8
        .quad   0x389a518101dae526, 0x8ccd4c8691bee5ad, 0x40cf8a8e582dd77b, 0x8292577eed0f1832
        .quad   0x83bf01331a5c313c, 0xc4a93d48409f3b82, 0x2cfa68492212b32b, 0x487ef51547ceac33
        .quad   0xaa56ab8712e5fd54, 0x2c7a96fbf079d4d6, 0xfb648a3ff2a06d61, 0x4286f4d9574cc1e1
        .quad   0xe00cf96847e98fac, 0xe8f1eb5c9e56410d, 0x1d491a1564202b92, 0x1f436f9b072b4f50
        .quad   0xa90bfc10120bb564, 0xc1360241f129d55d, 0x2bbe78ef440e9685, 0x56a875d3d35e9a5c
        .quad   0x0f5c318f2961aa8f, 0x36a691f2e243f7fe, 0x4c7818bb668daf58, 0x9b915c188702465f
        .quad   0x4fda21200ce848ed, 0xc226a8aba99403c9, 0x3832247adc87d73d, 0x8b3b50f2a9b268a8
        .quad   0xfba1ba2a7c12a3f6, 0xdec2873856dd2535, 0xef2d144dbc5f3096, 0x33ea5744547726fe
        .quad   0x0723909f3361c482, 0x1cc34671052d3026, 0xee7b6a9ae2b9593f, 0xa97bbbe3ed8b2cb0
        .quad   0xd190a9704a645a70, 0x689fa86e198002b1, 0x92e2bbe8d14c81a4, 0xac256bea7a503338
        .quad   0xe4df635870cf88dd, 0x68cd884edc8bb966, 0x7b8765854927d04f, 0xe0fd3e020500d400
        .quad   0x08cd77f4652d137b, 0x65c80b172ce0140b, 0x3972932b1aa46461, 0x6e55d55f39c31191
        .quad   0x5cec750083e01e5e, 0xee380838e4c207c1, 0xd10ab0767b2515ef, 0x2cae46cb4aaacb2f
        .quad   0xf3a13884f6975822, 0xb43ef7c58b4967cd, 0x71795ede59f61015, 0x6086af78c90fc97e
        .quad   0xdb92fabf2e085d73, 0xfe327a4aa866f7f6, 0x1d762e8657ede437, 0x536002f134601000
        .quad   0x22b8e8ff9d794f7c, 0xa6c895ec3d3b3685, 0x2165b749e1e72145, 0x03107ca3a041cc1a
        .quad   0x18a1cedb5e2c224b, 0x896b529cfff7741f, 0xbd1531a0e4da6c01, 0x3f39193cdb931323
        .quad   0xa413a575157df833, 0x7ecbc4637e40030f, 0x5dbe496c3474561c, 0x50ff5bb7bf30c381
        .quad   0x9c05614914a6a8c7, 0x57e734998b167a90, 0x76c628e62b5280a5, 0x11cc5ae223faac00
        .quad   0x0389baf3e6e45d4e, 0x4a74df2436ac9f1e, 0x305e84d5e545a865, 0xf2d05de9630f8eb6
        .quad   0xbe941ba81b4bb243, 0x4809bcb8831ce2fd, 0x3271ea229f14459b, 0x62625f2aacc12e1a
        .quad   0x28efeb6feca8f4ba, 0x332096cf2fba3dc6, 0xea0624d8d684f440, 0xd2a49622f3e141f8
        .quad   0xe6b642d5d941e2bd, 0x52ee65fe6917d1bf, 0x0471e4b24cbf8a38, 0xbc514374b52e64a8
        .quad   0x63d52e884dc36037, 0xb8a5f30bfee6bde7, 0x0f9bfec04a0ed17f, 0x3e6d124e11be9c28
        .quad   0x4eb284a1b6964d9a, 0x95f4886a2c9fa61f, 0xee4c6daaaf33e2fc, 0x93abd3d7ee807822
        .quad   0x5a5603583481264c, 0x743a12920fea1802, 0x74f3869c9a2b7f73, 0x51d1d60ac9e8dc9d
        .quad   0x6d9066b78cf7ea61, 0xada921fc41a749d6, 0x4f3f6b7dc3120001, 0x4ba66e3819770e40
        .quad   0xb523e92cb021eef3, 0xc9c39b46c01f2daf, 0xee20f17b69641e4a, 0x4908c85309d47001
        .quad   0x1953724db7a3de49, 0xce0357ccd135c7a7, 0xa4a4fae462a9c4e4, 0xd139516799eac6e1
        .quad   0x807fe22fd136f433, 0x2af8f730f0fed867, 0x43cd7bc6eb433961, 0xda441a98640ad6b8
        .quad   0x5ee064ad50c0fe5f, 0x410280ab5e04fc6d, 0x629c2dc660415d81, 0xab33c43a68beaf75
        .quad   0x46c30115617ffd56, 0x1a91e29a98c9582d, 0x09ea5ba495168f9a, 0xbbf1a5f0e05218c0
        .quad   0x9b98f43c01f2de9f, 0x3b8ec8b45a703205, 0xac01dea41a9e0b14, 0x0b61758829857e31
        .quad   0xf633470d8a2cef56, 0x3b7f3490e1044c21, 0xcac8229a733b3b2f, 0x03a89d11810c7be5
        .quad   0x649fbb57370afcf3, 0xbab72f9705ce93c7, 0x1a9004972fa27aab, 0xda379871c0d3899e
        .quad   0xdfd1b3a06809b7d8, 0xb25d712895e00008, 0x129babab93ad1aeb, 0x89d63d62bf453bf8
        .quad   0x1e210f56cd6fa791, 0x8d83413cf4d2ecc2, 0xabd38c0ad71297c8, 0x1cbce2912d9affc8
        .quad   0xe2a1f020bb7bfc32, 0x8680a37daa6425e3, 0x25e25b128ef0b0f4, 0x5b111e8a390bee6f
        .quad   0xa0c22bb1075d652a, 0xa0130b3cef5d9f78, 0x74d55f6a58a64519, 0x948c17b5e3f4406a
        .quad   0x47c08c7d9618f1e6, 0xf76389bf857d555c, 0xf9389129afd16f2c, 0xf5e07a61b6a764a7
        .quad   0x1c9556d5a59f5cc8, 0x64ec602612a9e8e6, 0x4abb351e18c9f8fd, 0xcef7da7332ae7576
        .quad   0xcf708d85a9cf5e73, 0xdcae04b0aac00d6c, 0x79edf2a35ffcbc97, 0x7f6a877cb5b5734f
        .quad   0x3f5977a5c5953773, 0x532a8f347fbce559, 0xf7957679ccdedb18, 0xbbdfbe736bfc73e0
        .quad   0x084629edef705c52, 0x2829f87d9fcd5d37, 0xb53bb5413585a449, 0xc1316d9dee828b49
        .quad   0x6da240af2a65a08a, 0x0a07ad8e0dcea227, 0x67e593a3b1abba02, 0x5a9aca450f407269
        .quad   0x6c41afe43587d339, 0xc7738d6f950be0b9, 0x283d86f7ccd93844, 0x0d9b7067615e84a9
        .quad   0x37983d3783b41582, 0x2bab212fb4264baf, 0x6a49093a32d1e2e5, 0x99a2681b66ce03d9
        .quad   0xa3719f16252f3a16, 0x5114e9f1e34a3e93, 0x3d8e76e95c2b3695, 0xab52f97a0604f0e2
        .quad   0xcca47011163061b6, 0x8ea7f1c3e774093c, 0x4083c09eb2d04679, 0x2ee67dde3e3ab42a
        .quad   0x947936db87b6a7f7, 0xd438b16035c8e4ec, 0xeb5b34fc0307ed5a, 0x8b94d71f831d6c9b
        .quad   0xbea8fbcc0d937905, 0xa06ffc6cf36c10bf, 0xebc473b40fedc3d6, 0xbe7780091c272f5b
        .quad   0x23f42df583bc9892, 0x00ad43ace4c75b79, 0xbf9fe04cc4090184, 0x1689711d2212c0f8
        .quad   0xe2168c772d5115b3, 0xb0f8d4c58f3d8723, 0xf933e090af58cfd6, 0xb2fb56367cb347a0
        .quad   0x23de9dc04930d02e, 0x0082b1f7bc82f341, 0x5c1e42f4db411252, 0x0783e4f909101bc7
        .quad   0xf84b33a95004cf61, 0x2bd78aa62c9e7c3e, 0xce093938cb2aebe1, 0xe7f60fc44497eff1
        .quad   0x978a3d9e45170bfe, 0xd7cd5498187f6afe, 0x49842a9ef42a512e, 0x045ff9a23d747904
        .quad   0xe46accb469044515, 0x2c58f5da00907cfb, 0x21f68aeb3ad3eed0, 0x9975ea6cf5e3b58d
        .quad   0x095772b499dc20ba, 0x65ee64ae336c3325, 0x1057af3ef52d5a41, 0x48c7067e935fb16e
        .quad   0x69055a8a8a690a28, 0xf7dfe5594023ab98, 0xf413ec03fdd67c65, 0xacbfaff8e4227014
        .quad   0x31969832fea42120, 0x542eb191d8374d96, 0xbad8d021b56f1c5d, 0x4237c2278b3fbf97
        .quad   0x772a82518487510c, 0xb53efcdc1d970fdd, 0xdbd4bbe1ce1d2c63, 0x5a6c64bb6da25029
        .quad   0x72f1753c47e6472c, 0x538ef9ee1d83f40c, 0x90210beafddfccd7, 0x50bff3221ef8e6b8
        .quad   0x9819ad2d836b21b3, 0xf442de4bee0068da, 0xa5ede9f314379c98, 0x82cc64db939f9d83
        .quad   0x9f69f9524c343e40, 0xd29543288feed35e, 0xd3d49c4405738b73, 0x766e79ccdb6353cb
        .quad   0x2973fb7e20d68d79, 0xbdaa0a9a287d74ff, 0x69bd7fb5522f2abe, 0xfdccb01e3014956b
        .quad   0x799aa919aa9a08d1, 0x13d50690ec4ca1ba, 0xa8dee6d68f00e73e, 0xe37dca8dac8e7602
        .quad   0x662affd649097580, 0xf9267b32c78a3b88, 0xc2c8afb5a51b3379, 0x7876a9af559d599a
        .quad   0x73d96ed1d8160d36, 0x203d57efd98fa817, 0x3dba4920aaba8d26, 0x4e2605c50fbd8b7c
        .quad   0x08f40893f722474a, 0x153bc64981e081c3, 0x6289c1e2ac5a94e2, 0x023e55e330d7db28
        .quad   0x45d16001d7b5cb04, 0x0cd592cd736a43cb, 0x1e60002da6de6d1d, 0x6b9656161ea526de
        .quad   0xe680c875c40c3650, 0xf06bda64383a4127, 0x8ef33be83ee87678, 0xaeb423dfd3d82d93
        .quad   0x7e3f182b0ac0a2a8, 0xae5e62429d0250dc, 0xa6c8abbd6e10c218, 0x7458e7f4e0e43523
        .quad   0x5b259f6a6f9a108f, 0x1cdfc6f3a0af6d76, 0xd1869ea8a1b971f7, 0x9103826b54b8454c
        .quad   0x2a32ae69572eb89c, 0x7c48cf969901ed50, 0xe47346d6c1d3ba30, 0x3efe5dc785285672
        .quad   0xe21607e467130800, 0x1a253b1ad8f3d369, 0x7144d28d6ea3bdcc, 0x5dcd7da10667bc5c
        .quad   0x08384e16768bd646, 0x6dca4f5bbc2b9e69, 0xf960c4a93ef61a14, 0xf418f31f56c21504
        .quad   0xe50d13825c114f93, 0xfb30ded1527df202, 0xab1c8b490a083442, 0x145959313c894203
        .quad   0x3484c75e8efb4b7e, 0x8c4cec27bf3b6ba9, 0xc1f8249929f33357, 0x6ab9202b9e23c479
        .quad   0x3c8e8f7bb1956875, 0x38722dd4017b5054, 0x267aa6f4967e1794, 0x186c9137c9c37b5e
        .quad   0x90e18eaa67a593f2, 0x3a1548611e8735a4, 0x0ab76c9ba1c0b644, 0x219ab31c1a51258e
        .quad   0x32b1c5922a338aeb, 0xe39141c74428e2cc, 0xeebeb38720f8eaf8, 0x0ff5af3fbf47460d
        .quad   0x94fc50437318234d, 0x68da84812cd93577, 0x947963d0323fb208, 0x63e2f2adb92e65e5
        .quad   0x1d7ebe9f71e2ae8f, 0x341a9ee7be8d1520, 0xd57af95ebd59cb37, 0xbf80edc21dffe025
        .quad   0xdcffd42fbaa4bd44, 0xfd1a2d5ad96dbc49, 0x6a3718c40e1cc4fd, 0x9423d274518b9548
        .quad   0x94d515a2fb62cbfe, 0x6615f1a8fbfe5013, 0x944ab8ba76137823, 0x344aaa9fb6addab8
        .quad   0x9c2760a7094f78f6, 0xf9df3006990ea960, 0xd46d7a50c8eeddb1, 0xe76d2a15c755d064
        .quad   0x43a14866cb8bc061, 0xd306fa71a9446d36, 0x3f29d298cce8e231, 0xbedbb21e0cdeac92
        .quad   0x53894ca0d7dfc26f, 0xcfdb3772820c313a, 0x21e1bd4f9297defd, 0x9d673a4234486d6b
        .quad   0x85d556dc03ccd766, 0x4e40e4f8f866feb8, 0x1de5ec937f848440, 0x838b434abeb5d11a
        .quad   0x1c651a8a41b63cdc, 0x8b8861aeb903c2c4, 0xbd10caa9f14beb96, 0xac565b2cff39422b
        .quad   0x1e58aab749946dd7, 0xdcd778fb127bd896, 0xfff3b60c547edb45, 0xe66d690c5029480f
        .quad   0x9c4fa005859a4a63, 0x6300f2371a65b83c, 0x1869ceae6ba85f55, 0x7bc630c01fa8b1b7
        .quad   0x7f4bcc8016df0c4f, 0x2e6e82f5e7dfe37d, 0x8c302114d38956fd, 0x8d6f1bb91b31c9b5
        .quad   0xf664deb0a69dbfc9, 0xd659030883c27e50, 0xbed1768cf7ace429, 0x659089416ce96a33
        .quad   0x31e5ec392f2f2282, 0x2ad9b7b81ad47bc3, 0xe6b23576bf7f6959, 0x96b37a3ba6e218ef
        .quad   0x03201d4c4de14d7d, 0xb8dce602ed26b6d6, 0xbcbcce84aae70871, 0x4604479d30707b2a
        .quad   0x25e13a1cc94eb3f3, 0x1e7c2a2d495ef1c9, 0xb1dee61d63f4be78, 0x9851aeab3d27284c
        .quad   0xade14d623b7c7e58, 0xc123d166ab0c977d, 0x5161007fff59f552, 0xe0fc74e2bb522e99
        .quad   0xf3b94ae54585d19c, 0xd4240de9856c8bcc, 0xece1bfd223ccac47, 0x703201275ca26455
        .quad   0xa9cda8dc4ddfe4b8, 0x2bad8cca2393d698, 0x819ad80f6379d38e, 0xa0c615dbff7fb510
        .quad   0x482ccf43c5200280, 0xfc56ec48c826c1ce, 0x93511248a81dfeb5, 0xbc6c95ed0e3875b5
        .quad   0xe2dbd62f5681db23, 0x42eee8ec6d63eb55, 0x62d8d23a5edf3a8e, 0x7902064df5d2f528
        .quad   0xf01817f49fdb0caf, 0xfbd49a87d01e21d8, 0x8ae58027dd185345, 0x2c6e4414f4ace7a5
        .quad   0x9f536ce1c6c77ddb, 0x34fa996a6fe8074d, 0x41b2fbb26fcaef68, 0xab3846a16b6b11a7
        .quad   0x9c2c58c6fb7bcf68, 0xc02243ab11fa11ee, 0x38bfdb89f5f842cc, 0xca87dc0959f780c4
        .quad   0x34b273d5a232ff34, 0x6b4739e94f276ed4, 0x54551315ea3479a1, 0x6ce31f103a539abc
        .quad   0xfd658e69e017640d, 0xce06b90185ea4c3e, 0xcce9e5a393f691d9, 0xa6acb1f391aa16d1
        .quad   0x7cca04a2feaab80d, 0x42f7ad2f06bda416, 0xc8371c41aadfde48, 0xf9614bd8c6257be4
        .quad   0x9de3dcdc2cede8e4, 0x59026aa6b707d428, 0x3c1d9e553b99199e, 0x3e89ea8e8247a4cb
        .quad   0xe0028b9d0111f5a0, 0xcff175e777bc857f, 0x6966572dd79a5e52, 0x22f62f7b2376a192
        .quad   0x2d4e5956f94950d0, 0xfb983f63cb1f395a, 0xb2106dc0692b57ef, 0xcc6243cd72db41bd
        .quad   0x1ece4b77af5ff708, 0xfa43dc5a6d5b378a, 0x7c1aee1bfd62425d, 0xacfcbf2701be82a7
        .quad   0x544cb680b08b8607, 0xaf0ec1ad8c87ad2d, 0x17c592a190a0faaf, 0xd54e923845496948
        .quad   0xbe519c41b28d9839, 0xdf736574e2941887, 0xd7eeb4422bac63ef, 0xbf834e36079706ea
        .quad   0x066661dffe85578a, 0x8858e06209b8eb8c, 0xeca69b36dfb30f17, 0x4ddc539e26cadd48
        .quad   0x63ba6e6089171a07, 0x45a6d90c6c63cbfc, 0xf7ca86ed51408ede, 0xf635dfc449be404a
        .quad   0x66a242ad8e2f7ba4, 0x773805b6652f46eb, 0xbda39d37ecbc1659, 0xb9d459e78a66d8f4
        .quad   0x9fed8876b9d96da1, 0x0957072601ad1bad, 0x82f5d757d70b67a1, 0x018d0b623332a96f
        .quad   0x3b527309d9bab413, 0xd0306a0278f5bfaa, 0x305e3e8bf791a26b, 0x6fd600dd61ca1c08
        .quad   0x65c1feffb5c2541f, 0x3921712166b5f212, 0x3907673988cc8c73, 0xc09198649e6cd13c
        .quad   0xf917da989017416e, 0xb1115cf7eaf5e30d, 0xb2c220449a8336ad, 0xb17313934fd5efb7
        .quad   0x0b070b3e89350c55, 0xcc52bf4646419a38, 0x69bde1d08674ede1, 0xbdedf7f36dd53da7
        .quad   0x3fc042b88afafcb6, 0xf1d2cbe45cf124bc, 0x878c64056786a7f6, 0xbc36796f7d6c871f
        .quad   0x7e3fcadd02f2835c, 0x8efa4048f973613c, 0x774975384c8f1d78, 0xa4e932169c3167e1
        .quad   0xa6f7b5775b2ec1d7, 0x54ae776c50792f6e, 0x14182ae9f7740118, 0x925bfde00bce87d7
        .quad   0xc2d1417f191d7a2b, 0x69f9ce42fcfb7ffd, 0x5633cc900a728c51, 0x46e2caa9c13225d4
        .quad   0x19e4a667e2fbf9dc, 0x24786fedd6efa650, 0xae8dbda61bac8ab1, 0xc4d0a6413fdb79aa
        .quad   0x9b1f1c9d50824cf3, 0x4afa8f0984df9aca, 0xe1f317f0604d2efd, 0xa9893454547cd5b8
        .quad   0x49ec0114000433a0, 0x1550fac607e4ea94, 0xdccb75944bacdb3c, 0xf948f56ba36b36bd
        .quad   0x36fb95c53f67a429, 0x034bea3a415f379c, 0xa9d10e862c43ddda, 0xe5c88e2709841fef
        .quad   0x375fd46f4d7ffc40, 0xcff469633f6f6f20, 0x712651a98614ce85, 0xa84a93943bba32d1
        .quad   0x5a6a489e91d0b8e4, 0x29139b935924665f, 0x5c1e09efc5270609, 0xd253cb259a226ae9
        .quad   0xfe293bebe567a3d1, 0xbb373c8616d3aa64, 0xc7f518eafbd0eaed, 0x7aeed2c862a0a122
        .quad   0x8cfdadd33c6e2e4c, 0xec5266e3b11df470, 0xf9761aeca4f6a001, 0x99f69bbd22a7cc1f
        .quad   0xc6a309c11d7a8a85, 0xe803a61e80440bdc, 0xea95244f1805998e, 0xb46297aca80ef5a4
        .quad   0x5e806d38f1d3a09f, 0xea1822ee7bcf005f, 0xa293c014c8eff057, 0x335099a1a60f1bb5
        .quad   0x8aebc00b94342dab, 0x7084cc8b39cff946, 0xbec0f6023e0b2e68, 0x4663f40702c77c49
        .quad   0x0539e4db9407d26a, 0x1eecaa37c0c4cf32, 0x26cd2262004cf799, 0xb1d501b58f068a7f
        .quad   0xe38ff2198eb31aa9, 0x5dcf47c26c01c0f0, 0xc08e31a678cd28a2, 0x4b4babf945933651
        .quad   0xbfe216a9f973ae53, 0xde7c1dcb0081a780, 0x131788025082a8bc, 0x304a36fbe90b0ca0
        .quad   0x2a6f7ab213129cdf, 0xde3022e34692237b, 0xc2fe2850914f2c67, 0xcaf07295750f3c83
        .quad   0xb1ff368beaecb42a, 0x892b65e60b87cce9, 0xf8e41d4b625ce3da, 0xa001245c176876c3
        .quad   0xae4a55bf58e2495d, 0xa1b8bbb0fa963113, 0x1ac52eecd3d5200e, 0x595dc5d74e3446e9
        .quad   0x42529deed63a5d24, 0xf7c8f1edd81f287f, 0xef2aef39ba383a0b, 0xf21396a6027fa393
        .quad   0x4dd3ea66a7a898a2, 0xb2608c0c16ccc859, 0x1ce67eb50dd96232, 0xddf8c32a24cd41e6
        .quad   0xd66e2879c79af595, 0xd37d35f517c4c71e, 0x7bda8ecbbb33ed66, 0xf3e89e2512dedfe0
        .quad   0xd72dabb15b72ce0d, 0x2592f1e8018834dc, 0x7f34987ade5978ce, 0x0517e088d8ddf52d
        .quad   0x87ae975647fb4ce0, 0xb1e9e711575a09cc, 0x7cffeb1b9aa2e464, 0x65dd4e0b0a95b7bf
        .quad   0x641ee35c138f1338, 0x3cacb635e1410339, 0x2e70983cca821d95, 0xcc60ab821d8f36e6
        .quad   0xc783fe6e34b74b24, 0xb45db0b4244fdc3d, 0xffa8e121529b7409, 0xdd4ab195f7a1b236
        .quad   0x05486d21d76ea965, 0xd3664035f5e3adbf, 0xbef98a11843dbf97, 0xc25964eabe83e902
        .quad   0xcdfd4ceae30be3c6, 0x99ce0eb5279c9d58, 0x6c188959ca4d6e19, 0x2baf1723408ab5fc
        .quad   0x01135e011fa651fc, 0x8045ba46ac60c399, 0xefb9e7e166fdabbe, 0xca156855c6cf2a39
        .quad   0x34179568dd7fe014, 0xd4b1421e92ad7fd7, 0xa11f1edf90173231, 0x35dcb0e94365cb7b
        .quad   0x857c3edce6af477e, 0x6907096fc4bff08f, 0xbebbf015413f9275, 0xa05e3f29edd7e082
        .quad   0xa765cfc099a59365, 0xb824bbdccd27c703, 0x938f26e423f58798, 0x2d4b646807c2546e
        .quad   0x3d21c3d3e281809e, 0x3cdb72d72891cd74, 0xc72d052cbf767d95, 0x2f0313a498918b31
        .quad   0xd9cbf3b360d4a938, 0xa15c96119bd533a4, 0x91759b2014b8a3f6, 0x8e3e8cc6017f9bd9
        .quad   0xf0e0800a9e2f0cc6, 0xde9ccbb6a2d592d6, 0xd45d7317459b4516, 0x377dbb512f001e40
        .quad   0x9461b694eb78dc65, 0xb63a01eaebae46cd, 0x5d28408fe8b684b6, 0xa38e31c6d253c99c
        .quad   0x035c6033dc084a83, 0xda103392dd2b28af, 0x5807f04483248309, 0x6d1d3a0b3d3b9c42
        .quad   0x6e71789cb97d7abc, 0x8ce1b276d4fcac57, 0xa52a31ae6f7ac8c3, 0x584123e9d473e4ed
        .quad   0xf0ccb2fb642e3085, 0x888fb4900411403c, 0xeda4e552e82f81e5, 0xa1e495df432a00d0
        .quad   0x48eabe5d819a04eb, 0xe08761fc92021f69, 0x4b64f9b76557c4aa, 0x3d19aade6b557fb4
        .quad   0x6a6de5816756b0b6, 0x2cc613afe83609ee, 0xc8b6c4343d8bf453, 0x0898ad7f441f00a7
        .quad   0x94fd3ed24e8d6e22, 0x17f4e7db3e6f207b, 0x3f3006fe9a3fd99f, 0x6dc39800bfd8aa8d
        .quad   0x34462572cc7f1725, 0x8951617e7e3c532d, 0x5ce93de1df0bd89a, 0x3613655aa0fb861f
        .quad   0x7e47c2fb44503dae, 0x8028299726a34ac7, 0xdd05276230cbb700, 0xc5dd8b790ca8bf2b
        .quad   0x6638ed1cb460ae43, 0x4755d6c9cbda5ee8, 0x978168347b891b2c, 0xb72b10e0fa4012db
        .quad   0xe3fd557113eeb5e4, 0x2ab87d890d5138f5, 0x04ef00dd0ab590d4, 0xed90da6e5c0f4f28
        .quad   0x41780eb046186275, 0xcc50ff8ec17e3e50, 0x3991cd94ac11437f, 0xcfdae784e5e15461
        .quad   0xe3f60269f43a85ad, 0x9d3371725e97539a, 0xa0678fb2287a1ae7, 0x35bbce1a9390cac4
        .quad   0x7873abc038968bfb, 0x83cb8d3535ed5c0a, 0x05b3c436874be752, 0x4df239239ae515c9
        .quad   0x39148b3fce75587e, 0xd524bf476a603fb6, 0x266a9e5b78c10674, 0x31c143e8048c998c
        .quad   0x3fcbb92262d5f7c3, 0xc7263d52d35ef1c4, 0x06238716c7494f84, 0xbee2f30f126cc31e
        .quad   0x61fe99432454d413, 0xf2297bf36b8a120f, 0xdb79fbfca0d80dd7, 0xa724e1a12d4d5e17
        .quad   0x14c87cac7bcc3701, 0x99d48de108e7f157, 0x7b21bbce2a4fe7cb, 0x5882c321a056cea1
        .quad   0xe02b1d5bb0f31cba, 0x244eee4ea10467e2, 0x960efae540c07309, 0x3294af917dfccd61
        .quad   0x6bec1fac3dfad4dd, 0x0b2e7327569692d4, 0xdafb249305910f59, 0x9a9d00e60b738269
        .quad   0x51e9109079ae9e48, 0x23469b43c41ef2fe, 0x0013caee0dfeedc2, 0x1834aa8a9471022e
        .quad   0x7bde99ec35a99e5c, 0xa4b2b373874e9a94, 0x7bc8808157d2b421, 0xd070eeea8d775497
        .quad   0x2295150c2fd71302, 0x66a2a7f30289bab8, 0xcf61e81567f88193, 0x4354da92a1970d2e
        .quad   0x9d2a53cb8e748f64, 0x46e496e6da4f0f70, 0x5b61ccc0aaad8510, 0x95e17937dbcedbab
        .quad   0xef8404e4b9426f1d, 0x316b6a14386effbe, 0xdcd9fac4a287fd1e, 0x7644b78fb8d4fbbc
        .quad   0x6293bfefcafe8e24, 0x906533516e41e47d, 0x8a65fae26750cb77, 0x0669e1807490aab4
        .quad   0x9b675f0d0ab3443c, 0x07ad2a3ec6910fde, 0x594d68dfff445a43, 0xe13f092dac8fb33c
        .quad   0xa9736a9b0bbcc5e9, 0x11ab0f97c4d136ce, 0xf2e977182f26e3d9, 0x38d4da605f96db1d
        .quad   0x95e0d60da511bfeb, 0xc389046a44659699, 0xd762b513ab9cec8b, 0x4a7d5bcaeb716236
        .quad   0xa803d48038b7bf59, 0xee2563276f3da832, 0x52fb5d8730ad27b4, 0x8db46212b3db49a2
        .quad   0x79116a9013954152, 0x585a3c48d7073da8, 0xbd71be5237f06fb7, 0x6a80557250fbcec8
        .quad   0x4628a084a04a223c, 0x244f9f9441f41ba1, 0x3f6a70d492669a55, 0xfc4ce7ef257d6b21
        .quad   0x403eae928741e661, 0x9081a9f8df761b59, 0x4b23195fe609bf3b, 0x4775d07fc2a5facc
        .quad   0xbc0695ff0308ddc0, 0x74b911bc8985751b, 0x8892c96975b87228, 0x9ac3e23c16c04a17
        .quad   0xfc8e76991b40ac4e, 0xaf583da8a2ec7033, 0x72e3815fc0042948, 0x891b523772bb8060
        .quad   0xb58949eba41eab4d, 0x642bc011bf0d18ba, 0x8558dfa3dd7dd0b6, 0x569488782e2dc72a
        .quad   0x1063acab30b46276, 0x3c1d0c09ed235f1a, 0x3cc57c97f425e3a9, 0xead2f8869a559704
        .quad   0x3426b1e3810f8484, 0x6b8cd7a7d37ab13d, 0xd57b21dd8229d723, 0x1220157ec855f076
        .quad   0xd592428baa94f519, 0x6c9f1d1f024ce6cb, 0x7f26f96c7b63d633, 0xdca7059d107fb460
        .quad   0x02ad270aa2ac4b97, 0x225bc06f191d3d31, 0x40b04514a1a1965a, 0x4e8e0bd5fb8cca2a
        .quad   0x060b346b198bc551, 0x42a113857e365bd4, 0x3758dfeee354879e, 0xae0692b55603f22f
        .quad   0xcee7cb92116489fe, 0x1a9b6bbc4ba68142, 0x9dafb62fdae07f34, 0xa76959e98a0b6931
        .quad   0x8de01e908c31ec5a, 0x3dc9bfa304d2cb66, 0x6f0e7fb77e5dc4c7, 0x048c6b71bfc3188f
        .quad   0x30adca2070d3077e, 0x806c8bfda667bf4d, 0x7408095280ed2507, 0x948c5822e09426b7
        .quad   0x049e7339cda88f63, 0xb57407f7666a95aa, 0x535e38020bb0d8d0, 0x02b4ec80cfbbe953
        .quad   0xad7f074d71146ad0, 0xbf8c4e82d66da8ce, 0xf57272651bb32a07, 0x514cf96d24c83d6c
        .quad   0x567255f8bc814c9b, 0x9f9d999d88da4fae, 0x4ae32f55cd113197, 0x1239b49fdaec7949
        .quad   0x02e2c904cb965fbc, 0x2feb1deca0294205, 0xc01740f14a008b5d, 0xf64e8c0d4d3e1c63
        .quad   0x490ca673544ae749, 0x446828e95287222a, 0x02bd3e061220d448, 0x5309838ef09c0d4c
        .quad   0x19e22e8a6a63adb9, 0x5bde095232e2ab50, 0x8f3edef36504778a, 0xff4b77b59fbb121c
        .quad   0x7a25ed06cc653734, 0x581a13e7df2e0f34, 0x8b47f2288b8edeb8, 0x7cef5de74996bf59
        .quad   0xbe6c5f52e5ff791d, 0xc30ae507ff2b0bec, 0x1048146ac0f497b4, 0xad554acd58d68944
        .quad   0xc7963bf25fd7e0a9, 0xc66058022735489b, 0x8cc22ca07b1c5967, 0x80f7657736ac5ffe
        .quad   0x42db8192ceeff638, 0xacdb7042e9cb4877, 0xd3409ed1fc8cf438, 0x02b4c109ebfc8caf
        .quad   0x7ad20f60ea0de6f1, 0x3372157622efe750, 0x3689e2fdd0a4b26d, 0xb937cc04bb85e6fd
        .quad   0xc8229a4b73280695, 0x169c11e801e7dffe, 0xcff64b24601d2b61, 0x371dc4f608e1bde7
        .quad   0x8f4471724173b1c1, 0x12c48174e31058bd, 0x969ded8abe1c6cba, 0x46a2fb1648667a38
        .quad   0xdd0695b8fac6004c, 0x8f04a5ddd1c5bdb1, 0x11a92f5b87b401c7, 0x5a232f98b0dfb1ab
        .quad   0x34aad116cd717a6d, 0xc927a0402a37d9d6, 0xfbd4cf31f99c9a4b, 0x06d53abeb74d2a8c
        .quad   0xb2054f0ae706a8b9, 0xa414cb080674814c, 0x39fa90c5f22fb776, 0xc5d2a2a0dd0f125e
        .quad   0xc6d82138b4eb16b1, 0xfb487bb0c8ece90b, 0x875b8e34f8d98878, 0x3d761713703427a1
        .quad   0xc9c0de6ba48879db, 0x33b550cf12e99479, 0x9131d3df948121e2, 0xb072bf50270fa003
        .quad   0xfc9a3b1ac6724ae8, 0x9d4c834bc7c68266, 0xd5d57443a2cb271a, 0x9589802c23fedbec
        .quad   0x2610ea8f2631a753, 0x6e11f52587bec8c1, 0x8a0dc8bee501eb1d, 0xb553a59616dc488f
        .quad   0x9c180769e6179550, 0xb78355007373844d, 0xa75f4918b22dec66, 0x2e7d53228fc2fd53
        .quad   0xfa6e6fd7c6fb233f, 0x15010ee150c443f0, 0x17ae8490d414cde5, 0x6b52b9a1d0e16b42
        .quad   0xd44bcfc503f150f1, 0xf2721dca3d1390bd, 0x5c81b756369efec6, 0x09c1b0d3fb440332
        .quad   0xfd6d2b79c6306c5f, 0x9ef08681ea174601, 0x07509d14580ac43d, 0xf9126803f9d7dc5b
        .quad   0xeb09b3f860290038, 0xc521929c2656575d, 0xa95b5d5d6615402d, 0xa4fd241ef6988cd0
        .quad   0xb750bdb8e00002fd, 0xbb5735744ea35709, 0x50edfa8d1cb509cb, 0xbbfa9d2c3bb18ad1
        .quad   0xd37412b6a4c3f6bf, 0xedf3960c1cc6e26d, 0x8c25579d6c5d78b0, 0xfcab1a1a310fd65f
        .quad   0x3a1aed3c9445cacd, 0xb501899fcab756e1, 0x6135206111b66ff5, 0x270386e03a0e192d
        .quad   0x4a00f4466a82199d, 0xf8878558c8394363, 0xc765f6bf225f0d25, 0x2764643f7f3637ce
        .quad   0xfc255e5633aabade, 0xf95a3d8b38e6b343, 0x8fea200110536340, 0xd1051d2cc1d01e2a
        .quad   0x3d647e40918451f0, 0x2d9e801caef0e794, 0x4d9a155f1e352731, 0xffccdf11116fa34e
        .quad   0x7407d96da8c53376, 0x5246a335dbba5331, 0x75d7118453daba2c, 0xd17f34bd8dcf9f91
        .quad   0xd49097c13e4d7634, 0xcc855093ceef5a2b, 0x8a822bcab266b62f, 0xdf8817e9609ff723
        .quad   0xe8e388395234e0f9, 0xac3d4fadf0e3f606, 0x3d37f3f9f1a34089, 0x9f75ffab7290aea9
        .quad   0x55398e28261b0ba8, 0x5a047bdbffc1497d, 0xb41a54d3066c580a, 0x9947ed50c592b59a
        .quad   0x3565eb4d8f342441, 0x074b543a31e68338, 0x2356e1d88aa88234, 0xe98cf03424b17da9
        .quad   0xe68d48adaf578919, 0x829d33f4b48c0a3d, 0x56d21ae926b87db3, 0xe04029b8c257fa71
        .quad   0x1bba6bdf29597a21, 0x1fddb1b4937753f2, 0x7a920ebdcbbb0c52, 0x4932236dd6be3ac6
        .quad   0x1a82f84924320df0, 0x75b457ace76d4972, 0x03184dcd7d7d1b21, 0xb8b741d967294211
        .quad   0x58832bf271da6f3d, 0x70fc05514b094021, 0xa3148d13fc86d2db, 0xa4038b0e37c33b25
        .quad   0x7adfde954ad09970, 0x9f28fb3aabaf756c, 0xdd165b61da275e02, 0x85eecb896e51cfe8
        .quad   0xddc319d4189eb508, 0xbd997c6f614a7b4b, 0x81e07babf428ff0c, 0x439c0c6963fe10e1
        .quad   0x5c2a989b1177d460, 0x1a48f3e7ff5d2202, 0x5c3857a3a54ae5f6, 0x10aefabd2d2d03ef
        .quad   0x1e2032ba5dd5676d, 0x44aaaed1f11a1d83, 0x22e63809c5c55fe4, 0xdeae3745c0921355
        .quad   0xbf78f87ae0fffdf5, 0xa3145460cececd50, 0x64b6023337471672, 0xb15a1b77b64488ba
        .quad   0x573bc696cf2c815f, 0x80269b349954c7d5, 0x70a37b4cc61b7e7c, 0xe594221c0ca799e5
        .quad   0x283559194f2606c4, 0xf27003e32b12cda3, 0x17a1f8587407e044, 0x918d461bd2bc479d
        .quad   0x15fac51d697512cb, 0x561f6116359c77be, 0x85790300ec046774, 0x42bbc9b8ccfab0fb
        .quad   0x700e1eba6aa3bd64, 0x54c3ab1836165c19, 0x39ec79e23152ab36, 0xf05eacb02c158d14
        .quad   0x29c78d9791ac02dc, 0x718dcc082de79742, 0x47d6ea93eb4bbcd1, 0xb2a01d0df804a813
        .quad   0xdf47254ad65a583c, 0x8cbbcd59248e3de1, 0x22f750c1cfddbd39, 0x1838164bc2eb91fd
        .quad   0x77a270c6bbf1723b, 0x57b0e04f0a2ce470, 0xe52ba8f0977b2d77, 0x31bdf44fbf98a581
        .quad   0x654c35d71705f0b4, 0xe47d20cdf8d6f601, 0x6e042d67cfc48ae9, 0xd693496635e850c5
        .quad   0xe376e3333a204330, 0xea68642fc7744083, 0xaf0fbd9146598dad, 0x895f0630fcc24cc3
        .quad   0x35d24ea7518c7120, 0x77831cd1936553e3, 0xf9d35451b5c4c12d, 0xc40997e82061199a
        .quad   0x4abaebb2edcb09b1, 0x92ea5016d384f1fe, 0x0c59f5d2d93b6eae, 0x9321642dbcc76e08
        .quad   0xac79f5d76402c6a1, 0xc840b83371b7c04b, 0x25b3ad7571524187, 0x6dbca5d0eb7c09a1
        .quad   0xb141f8a70090e33c, 0x3b25346ddae1fac7, 0x46a94543cc6de5c7, 0x9ce4c687ee28844f
        .quad   0x66728634c8f4f717, 0xbe90711a2bd94540, 0x3511186c933e9823, 0xf80f5a0549d52a89
        .quad   0xd7ddaef09c8603d6, 0xee5013227491df3a, 0x2ba5130c97ce6bca, 0xd7f98c52f7ba2ed2
        .quad   0x0cf2308867842f2f, 0x03f3b1a48ae3da2a, 0x8e2cc728f13cd744, 0x19df19e325fecde9
        .quad   0xfb6d31744f360da1, 0xd1587b37149acffe, 0x590b429b377454d6, 0xbd77d0bc7e7b9935
        .quad   0xc5e5f115d8fa68b6, 0x8088ca8a15010f49, 0x7b780f39f4c0c761, 0x829973a0afc68ced
        .quad   0xeea6b592c932dccf, 0x8562fb02e29c0136, 0xa9c67596e0d74878, 0xc709c7c32eed68c4
        .quad   0x3ffc875e3a54e67e, 0x047ba054b60ed29d, 0xef963d72c54d8367, 0x6bd627b687befa1d
        .quad   0x65178d1ecc1b6652, 0x833cf101a44aca38, 0x0882b4a4dd3020cd, 0x780d0f51ae9c77e5
        .quad   0x381baed80f8b94d6, 0xf3ac4125107be34e, 0x2e986e86a1c92a39, 0xa025c1617b07e1cf
        .quad   0x3db0a5479d3cf30d, 0x73e1b9194259f8e7, 0x74f213473297c111, 0xfcb129c8efb12710
        .quad   0xeb2d03435a2fed2e, 0xd87331ad86d834b4, 0xadc4433d63026660, 0xbc83f203ec5fe56f
        .quad   0x1f402e1f11e8de29, 0xc002e0da3938db89, 0x3f297f3fdd9131c4, 0xa5dc4882bbc85469
        .quad   0xb4fb18b827f34b53, 0x5eddde880a27f522, 0x20aaef13df305d33, 0x10ed0b9aeddae720
        .quad   0x57266a82c78d4f52, 0x5c4544e3bfde81d5, 0x54e9d86b6258f908, 0x1ec9ed648bce0d57
        .quad   0xb2f38d08f2dea1d7, 0xdfa5867e5d8a6bbb, 0x85e94f1421fbd9da, 0xbbf740321015c520
        .quad   0x046c032d0cc4825b, 0x422f29c731592436, 0x39cecbbf744e83f3, 0xdd0f338833c05273
        .quad   0xe47990670481c36e, 0x7dc92218d7b89b4c, 0x46202da37ecd5c57, 0x99d19189cf68ea2b
        .quad   0xc5958b41b96a9bea, 0x72c822bf3123a607, 0x71584d009e55b7a4, 0x89ab8204ba0bc355
        .quad   0xcc79c74444903324, 0x90ba772a06f8e35d, 0x30135c7c85b939db, 0xab817eddc1f9824e
        .quad   0x48234d6d00463347, 0xac5e68b77af4fe8c, 0xa7658ebcff700e8f, 0x8f571251741e7653
        .quad   0x4d7c7ca4d3216c21, 0x26a925f3bcc5970e, 0x3af4e238102253da, 0x370ac922a402627f
        .quad   0x874fc43baa03bee5, 0x71a1a96f051e7478, 0xa2cd8dd12e558c9e, 0x8b3b76218b611056
        .quad   0xbe09f2ece0806e11, 0x8c481fe0131cde76, 0xdde9deb0f54827f5, 0x2825685123d3db56
        .quad   0x6aae0d50187f1edd, 0x595af5a62e20709a, 0x74b1a7c67c61e445, 0x4aea497331fa3116
        .quad   0x0e6ec85bf971ff1e, 0xf29a74a698bb5773, 0x5037fc9f6666a83f, 0x204a3593269c9d32
        .quad   0x648445a9551e5fc5, 0x39ec4579ddb22391, 0xf81561db434b331c, 0x6f5fc7bbe746ddfd
        .quad   0xb21eb4a230d4f9f0, 0x2b0d8768bd46801f, 0xd1f0410e9985ff7c, 0x125fd579046fc8aa
        .quad   0xd93518bbfd9aa949, 0xa7b6c795ce4c3006, 0x73e69f3793820ba0, 0xa917268996466ef1
        .quad   0x609f2582118e3f9a, 0x2819e687d0f7b7e9, 0x053a41b1100ee2d3, 0x3bb46e5de0f742ee
        .quad   0x7a3e8822da270121, 0xa9e21b9d1e4cf2fc, 0x24bc977c98625c10, 0xcfbf4dd007b6c776
        .quad   0x1c64535e1b99230c, 0xf718ef82485ed5ed, 0x12ddc6add3d0a741, 0xa1826f91309ce112
        .quad   0x8d87fed07053ec7e, 0x96d74fe0679eb7dd, 0x1cf4a3120be2b4d1, 0x6f046d7bcfc7a103
        .quad   0xd03ad65c37a0f636, 0xac2a3b6a455e5c83, 0x36b3c1b11c4ac0b2, 0x967b5dc00c2a7343
        .quad   0x1ec79c259d380ddd, 0xe2a06e1cde2f5474, 0x62cb4434db03a38f, 0x09b7c74475bda822
        .quad   0xcc0db14189f06541, 0x513386825135c327, 0x71462d4b53c88577, 0x002d4c6829085094
        .quad   0x65db7bc0a146a95f, 0x559073b1c6d0820b, 0xd7654f1c10391803, 0x333db625cff42355
        .quad   0x0b1cb5ec836fdb44, 0x041ae6c8e1d4f1d0, 0x9ab0a7b4ca5ccbd6, 0xa9dbeba755e52d3b
        .quad   0x5cc760ccf2ffd7fe, 0x1a2f10a901252afb, 0x985b8bed264c8962, 0x37e48779baba9ebd
        .quad   0x36783c59bd5bbbb0, 0x2d7b80a2e2ccf94f, 0x633da17e44c62058, 0x993f3a30db4acc34
        .quad   0x68e6896c5cd46cdc, 0x7e9fba42e1cf5329, 0x1bcdb98ea1d3c0a4, 0xf8d1193680c76583
        .quad   0x08b4188014323fbf, 0x82ea8c13b7885315, 0x77e453cb6708b96e, 0xfe5d259becbe3cd7
        .quad   0x63e67006f9ac26eb, 0x07d30bc1bb4b3b8f, 0xdb37bda17897b22e, 0x8705739d09fe3b7e
        .quad   0x7d225e95e390893f, 0xcf279bd9f519199d, 0x7c9ffe746c2ac1d8, 0x4df7caefa7c93a3c
        .quad   0xe5e92eed322947c1, 0x67c7a1e6156c07c1, 0x611cf98a48c490ed, 0xcad85c20c8447ded
        .quad   0xbfd343bd98d5ccc5, 0xb42800572a4bef38, 0x3d042048ef42f278, 0x00e31460ab003036
        .quad   0xb726f9c7d43fa86e, 0x4461964547050499, 0xca1c5d7289ce5808, 0xb7ff311be37e4a29
        .quad   0x60551b249bbe5bf4, 0x18da2284331e58e8, 0x5025d658cf640981, 0xcf386eeb6b3009db
        .quad   0x2ebceba159c98d16, 0x46342601324ae09d, 0x12c8cda2b54be4f7, 0x4c938e8f2c13fda6
        .quad   0x8158dae40f9349e5, 0x5c620e9f4ea555ec, 0x2ce26813ca8e3a19, 0x27ed047b1eb35918
        .quad   0xac6fd6e1c896c59a, 0x25b037cb6f60b53b, 0x4c9ae0cc89712b90, 0xa903ea85ace89f94
        .quad   0x2749162cf420e7be, 0x5bd4b8693aa3227b, 0x1f1aedee37de75b8, 0xafdb38510013debe
        .quad   0xc3656e89e9a60769, 0x005b4fd190bc3518, 0xcf80b221130b07c3, 0x72bd511aab4f7fbd
        .quad   0xba0e77eb87180dbb, 0xc52e19b00c8cb41a, 0xe1237a420fad327e, 0x6fe9c96a145cebb9
        .quad   0x098d001329c5194c, 0xe19ee3839ff3c3dc, 0x4bd472b59f7a3871, 0x9082a556a20ec8b5
        .quad   0xa81e1e5c3218614c, 0x7779c0ca6de52566, 0xf41669bf7d6db179, 0x0b1a5bd9c86f0f4e
        .quad   0xf055f936b3cc2ef5, 0xb358af448ecbd650, 0x6036333ceb3d9069, 0x9df36aff1c520f2d
        .quad   0x53fa43785149a156, 0xc1ce14b39c1d20cf, 0x71c503e87ec3b8f6, 0xb76f663e8825f680
        .quad   0x848bd64140510bea, 0x4dca0726a87fc90e, 0xab0f616d76f387f6, 0x4558229f6878225e
        .quad   0x0d9866bef9a14da7, 0x70e0acd7e291969c, 0x125973e547401c28, 0x609f89b3ca403930
        .quad   0x6e4dc305c06c0090, 0x59f02473f0ee008e, 0xd4b740f0bbd4ba9e, 0x12a2b595824d5ddb
        .quad   0x8223ae6a248b38f3, 0xe7f5326f5a18560b, 0x58673f6752f87735, 0x4fc0c93c1bb57b71
        .quad   0xa361da400d1b177a, 0x5c6104a65d24a205, 0x38d9348ba64787d7, 0xcca3e54c7e5a8635
        .quad   0x4e1aeaa75f12c52c, 0x3810f15ce7d761b7, 0x53f4831cd7e37306, 0x5ce1d90c64bde608
        .quad   0x19989835cb3869c0, 0x891488573ea54201, 0xc9de189ad52307f7, 0x3ba7c32d78fd776a
        .quad   0x9aacd7e1cb6aa23c, 0xb6c099ab1ddf6b73, 0x822f1bd1a5dc67d5, 0x1855fa78dfc7e725
        .quad   0x17b81e8ff1de59bb, 0x67e87dfbc0aab8d7, 0xbab0372c77809eb5, 0x5e1135d49973d392
        .quad   0x28ebbb4fe5ff5edd, 0x016c61e21f4c4ee4, 0xd7a54c1a0446822f, 0x68c5fda2a812511b
        .quad   0x9ed573c601311944, 0xac148ec3fcec9644, 0x2d6fb8b4f4a8e662, 0x2d0d08648323b8af
        .quad   0xf1c4a5a897703218, 0x27679cbfb82fd276, 0xb734b4b5d7dce6d5, 0x88eab6ce3ef4c256
        .quad   0x0b99d148ec978d73, 0x5dba0b1f632304ea, 0xab52614a2d1544cb, 0xd84137e832f8e426
        .quad   0x4bb6ea4e20db8154, 0x68d9f61f925d6967, 0x47ff905c4afc3004, 0x0fd929efc2fbfb22
        .quad   0x177391dede186c85, 0x3ced9e55d855c907, 0x6eeba5fb247fc982, 0xcaefaa8594ad1bc0
        .quad   0x9f947e04bcc73884, 0xee3980550766b594, 0x612a12386f17dab3, 0x233709c7c1a62274
        .quad   0x4e452dfbecde5147, 0x1ccf072d886e6379, 0x0bb91db274bb1254, 0xa1b0b10b4b0804ce
        .quad   0xca60ba4e48d54d2e, 0x1adf85362397019b, 0xb68213b68c49aae5, 0x1d7f52d21e7a3722
        .quad   0xc17c0bdf7321e2b8, 0x7bd6a94ad307a6f2, 0xddcad32c82fa676d, 0xfb27112e3491a0fa
        .quad   0xefc5e6250c039989, 0x96097a5ebdf76b1f, 0x40d5ad27f552940e, 0x374f2c61665266d5
        .quad   0xad7e7772bc43e4e3, 0x8245370445bd4879, 0x9c2d9115efbd324c, 0xbb1ac71e41732094
        .quad   0xd4a70f3d59693932, 0x1558b91f78ad4f19, 0x957d13710d6f0acb, 0x972413a576124f41
        .quad   0x0e864bdc035dd598, 0x80c5a2b6743e9a0e, 0xac0c6ef7d1a0b4b9, 0x13a1e84748ce1078
        .quad   0xc41d0ed2b9e67e36, 0xf8b7d4e75d8f03f6, 0x9bfeb047c99ebfcf, 0x1ebae2972f397a3c
        .quad   0xf7610b8aa02ffd9c, 0x17bd749cb966831a, 0x5dd61e174fc0bf77, 0x19e35924294ea1ac
        .quad   0x926dd47fce0486bc, 0xf7335d9cb0219160, 0x86656198aa9d79b8, 0x8cf74202b2295b61
        .quad   0x4752492a33d283d7, 0x1ffd362b3e564780, 0xdbd317010214f06c, 0x70b6c2683541a677
        .quad   0x432c3c30ad4437fb, 0x5f93e15b08abf8a1, 0x8d4637f364da46e7, 0x93fecfa2079ff326
        .quad   0x6b1f9c4a17a6c0cb, 0x2d3fceaa63c79315, 0xf89890ceb2475c34, 0x9fbe5deb5117b191
        .quad   0x184586804260d63c, 0x69c36dc2363ec5b8, 0x19d4b4d4db63f21a, 0x5002ccac867e0618
        .quad   0x5afb529d092d7556, 0x4ad887ade204fbdc, 0x93b8a1836210ca1f, 0xb66ae11d370b3b41
        .quad   0xc25652b5621fa34e, 0x4dac8c74b82ea56f, 0x190ee0a544dadafc, 0x89cc680ca77d1afe
        .quad   0xdbc0614a03a3f72f, 0x94cbd34daa9d83a5, 0x9b4ff41bd6125ca4, 0xf11470ad8dac4212
        .quad   0x7c3da5cc0555ae45, 0xf445774d1fed94e6, 0x3a3955bed702a715, 0xf67f38369832fbc7

// Constants of the lookup passes
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x1010101010101010, 0x1010101010101010, 0x1010101010101010, 0x1010101010101010
        .quad   0x2020202020202020, 0x2020202020202020, 0x2020202020202020, 0x2020202020202020
        .quad   0x3030303030303030, 0x3030303030303030, 0x3030303030303030, 0x3030303030303030
        .quad   0x4040404040404040, 0x4040404040404040, 0x4040404040404040, 0x4040404040404040
        .quad   0x5050505050505050, 0x5050505050505050, 0x5050505050505050, 0x5050505050505050
        .quad   0x6060606060606060, 0x6060606060606060, 0x6060606060606060, 0x6060606060606060
        .quad   0x7070707070707070, 0x7070707070707070, 0x7070707070707070, 0x7070707070707070
        .quad   0x7070707070707070, 0x7070707070707070, 0x7070707070707070, 0x7070707070707070
        .quad   0x0d0905010c080400, 0x0f0b07030e0a0602, 0x0d0905010c080400, 0x0f0b07030e0a0602
