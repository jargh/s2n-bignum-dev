// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// The x448 function for curve448
// Inputs scalar[7], point[7]; output res[7]
//
// extern void curve448_x448
//   (uint64_t res[static 7],const uint64_t scalar[static 7],
//    const uint64_t point[static 7]);
//
// Given a scalar n and the X coordinate of an input point P = (X,Y) on
// curve448 (Y can live in any extension field of characteristic p_448),
// this returns the X coordinate of n * P = (X, Y), or 0 when n * P is the
// point at infinity. Both n and X inputs are first slightly modified/mangled
// as specified in the relevant RFC (https://www.rfc-editor.org/rfc/rfc7748);
// in particular the lower two bits of n are set to zero and bit 447 is set,
// and X is implicitly reduced modulo p_448. Does not implement the zero-check
// specified in Section 6.2.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar, RDX = point
// Microsoft x64 ABI:   RCX = res, RDX = scalar, R8 = point
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(curve448_x448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(curve448_x448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(curve448_x448)
        .text
        .balign 32

// Size of individual field elements

#define NUMSIZE 56

// Stable homes for the input result argument during the whole body
// and other variables that are only needed prior to the modular inverse.

#define res  11*NUMSIZE(%rsp)
#define i  11*NUMSIZE+8(%rsp)
#define swap  11*NUMSIZE+16(%rsp)

// Pointer-offset pairs for temporaries on stack with some aliasing.
// The inlined modular inverse uses the first 336 bytes of the frame for
// its own temporaries, so xn, zn and res need to lie beyond that.
// Uppercase syntactic variants make x86_att version simpler to generate.

#define scalar (0*NUMSIZE)(%rsp)

#define pointx (1*NUMSIZE)(%rsp)

#define dm (2*NUMSIZE)(%rsp)

#define zm (3*NUMSIZE)(%rsp)
#define sm (3*NUMSIZE)(%rsp)
#define dpro (3*NUMSIZE)(%rsp)

#define sn (4*NUMSIZE)(%rsp)

#define dn (5*NUMSIZE)(%rsp)
#define e (5*NUMSIZE)(%rsp)

#define dmsn (6*NUMSIZE)(%rsp)
#define p (6*NUMSIZE)(%rsp)

#define ZN (7*NUMSIZE)
#define zn (7*NUMSIZE)(%rsp)

#define xm (8*NUMSIZE)(%rsp)
#define dnsm (8*NUMSIZE)(%rsp)
#define spro (8*NUMSIZE)(%rsp)

#define XN (9*NUMSIZE)
#define xn (9*NUMSIZE)(%rsp)
#define s (9*NUMSIZE)(%rsp)

#define d (10*NUMSIZE)(%rsp)

// Total size to reserve on the stack
// This includes space for the 3 other variables above
// and rounds up to a multiple of 16

#define NSPACE (11*NUMSIZE+24)

// Macros wrapping up calls to the local field multiplication and
// squaring. These are versions of bignum_mul_p448 and
// bignum_sqr_p448 that only guarantee a 7-word result congruent to
// the true one modulo p_448, not a reduced one, but accept any 7-word
// inputs, so all intermediate results need only be weakly reduced.

#define mul_p448(P0,P1,P2)                      \
        leaq    P0, %rdi ;                      \
        leaq    P1, %rsi ;                      \
        leaq    P2, %rdx ;                      \
        CFI_CALL(Lcurve448_x448_mul_p448)

#define sqr_p448(P0,P1)                         \
        leaq    P0, %rdi ;                      \
        leaq    P1, %rsi ;                      \
        CFI_CALL(Lcurve448_x448_sqr_p448)

// Weak modular addition z := x + y (mod p_448) for any 7-word inputs,
// giving a 7-word but not necessarily reduced result. If the sum is
// 2^448 * c + s, since 2^448 == 2^224 + 1 (mod p_448) we add the carry
// c * (2^224 + 1) back in. If that carries out again, the low part is
// now < 2^224 + 1 and adding (2^224 + 1) once more only affects the
// low four words and cannot carry out. Here and below the value
// 2^32 * CF for the word containing bit 224 is formed by "cmovc" from
// the constant 2^32 without changing CF, which is used directly for
// the lowest word.

#define add_p448w(P0,P1,P2)                     \
        xorl    %eax, %eax ;                       \
        xorl    %ecx, %ecx ;                       \
        movq    $0x100000000, %rbx ;               \
        movq    P1, %r8 ;                       \
        addq    P2, %r8 ;                       \
        movq    8+P1, %r9 ;                     \
        adcq    8+P2, %r9 ;                     \
        movq    16+P1, %r10 ;                   \
        adcq    16+P2, %r10 ;                   \
        movq    24+P1, %r11 ;                   \
        adcq    24+P2, %r11 ;                   \
        movq    32+P1, %r12 ;                   \
        adcq    32+P2, %r12 ;                   \
        movq    40+P1, %r13 ;                   \
        adcq    40+P2, %r13 ;                   \
        movq    48+P1, %r14 ;                   \
        adcq    48+P2, %r14 ;                   \
        cmovcq  %rbx, %rax ;                       \
        adcq    $0, %r8 ;                          \
        adcq    $0, %r9 ;                          \
        adcq    $0, %r10 ;                         \
        adcq    %rax, %r11 ;                       \
        adcq    $0, %r12 ;                         \
        adcq    $0, %r13 ;                         \
        adcq    $0, %r14 ;                         \
        cmovcq  %rbx, %rcx ;                       \
        adcq    $0, %r8 ;                          \
        adcq    $0, %r9 ;                          \
        adcq    $0, %r10 ;                         \
        adcq    %rcx, %r11 ;                       \
        movq    %r8, P0 ;                       \
        movq    %r9, 8+P0 ;                     \
        movq    %r10, 16+P0 ;                   \
        movq    %r11, 24+P0 ;                   \
        movq    %r12, 32+P0 ;                   \
        movq    %r13, 40+P0 ;                   \
        movq    %r14, 48+P0

// Weak modular subtraction z := x - y (mod p_448) for any 7-word inputs,
// giving a 7-word but not necessarily reduced result. If the difference
// borrows, subtract (2^224 + 1) to compensate; if that borrows again
// the low four words are big enough to subtract (2^224 + 1) once more
// without any further borrow.

#define sub_p448w(P0,P1,P2)                     \
        xorl    %eax, %eax ;                       \
        xorl    %ecx, %ecx ;                       \
        movq    $0x100000000, %rbx ;               \
        movq    P1, %r8 ;                       \
        subq    P2, %r8 ;                       \
        movq    8+P1, %r9 ;                     \
        sbbq    8+P2, %r9 ;                     \
        movq    16+P1, %r10 ;                   \
        sbbq    16+P2, %r10 ;                   \
        movq    24+P1, %r11 ;                   \
        sbbq    24+P2, %r11 ;                   \
        movq    32+P1, %r12 ;                   \
        sbbq    32+P2, %r12 ;                   \
        movq    40+P1, %r13 ;                   \
        sbbq    40+P2, %r13 ;                   \
        movq    48+P1, %r14 ;                   \
        sbbq    48+P2, %r14 ;                   \
        cmovcq  %rbx, %rax ;                       \
        sbbq    $0, %r8 ;                          \
        sbbq    $0, %r9 ;                          \
        sbbq    $0, %r10 ;                         \
        sbbq    %rax, %r11 ;                       \
        sbbq    $0, %r12 ;                         \
        sbbq    $0, %r13 ;                         \
        sbbq    $0, %r14 ;                         \
        cmovcq  %rbx, %rcx ;                       \
        sbbq    $0, %r8 ;                          \
        sbbq    $0, %r9 ;                          \
        sbbq    $0, %r10 ;                         \
        sbbq    %rcx, %r11 ;                       \
        movq    %r8, P0 ;                       \
        movq    %r9, 8+P0 ;                     \
        movq    %r10, 16+P0 ;                   \
        movq    %r11, 24+P0 ;                   \
        movq    %r12, 32+P0 ;                   \
        movq    %r13, 40+P0 ;                   \
        movq    %r14, 48+P0

// Combined weak z := c * x + y (mod p_448) for any 7-word x and y and a
// small constant c < 2^32, so that the top word h of c * x + y is < 2^32
// and h * (2^224 + 1) can be added back in as h and h * 2^32, followed
// by the same second fold as for addition.

#define cmadd_p448w(P0,C1,P2,P3)                \
        movl    $C1, %edx ;                        \
        mulxq   P2, %r8, %r9 ;                   \
        mulxq   8+P2, %rax, %r10 ;               \
        addq    %rax, %r9 ;                        \
        mulxq   16+P2, %rax, %r11 ;              \
        adcq    %rax, %r10 ;                       \
        mulxq   24+P2, %rax, %r12 ;              \
        adcq    %rax, %r11 ;                       \
        mulxq   32+P2, %rax, %r13 ;              \
        adcq    %rax, %r12 ;                       \
        mulxq   40+P2, %rax, %r14 ;              \
        adcq    %rax, %r13 ;                       \
        mulxq   48+P2, %rax, %r15 ;              \
        adcq    %rax, %r14 ;                       \
        adcq    $0, %r15 ;                         \
        addq    P3, %r8 ;                       \
        adcq    8+P3, %r9 ;                     \
        adcq    16+P3, %r10 ;                   \
        adcq    24+P3, %r11 ;                   \
        adcq    32+P3, %r12 ;                   \
        adcq    40+P3, %r13 ;                   \
        adcq    48+P3, %r14 ;                   \
        adcq    $0, %r15 ;                         \
        movq    %r15, %rax ;                       \
        shlq    $32, %rax ;                        \
        xorl    %ecx, %ecx ;                       \
        movq    $0x100000000, %rbx ;               \
        addq    %r15, %r8 ;                        \
        adcq    $0, %r9 ;                          \
        adcq    $0, %r10 ;                         \
        adcq    %rax, %r11 ;                       \
        adcq    $0, %r12 ;                         \
        adcq    $0, %r13 ;                         \
        adcq    $0, %r14 ;                         \
        cmovcq  %rbx, %rcx ;                       \
        adcq    $0, %r8 ;                          \
        adcq    $0, %r9 ;                          \
        adcq    $0, %r10 ;                         \
        adcq    %rcx, %r11 ;                       \
        movq    %r8, P0 ;                       \
        movq    %r9, 8+P0 ;                     \
        movq    %r10, 16+P0 ;                   \
        movq    %r11, 24+P0 ;                   \
        movq    %r12, 32+P0 ;                   \
        movq    %r13, 40+P0 ;                   \
        movq    %r14, 48+P0

// Multiplex: z := if NZ then x else y

#define mux_7(P0,P1,P2)                         \
        movq    P1, %rax ;                      \
        cmovzq  P2, %rax ;                      \
        movq    %rax, P0 ;                      \
        movq    8+P1, %rax ;                    \
        cmovzq  8+P2, %rax ;                    \
        movq    %rax, 8+P0 ;                    \
        movq    16+P1, %rax ;                   \
        cmovzq  16+P2, %rax ;                   \
        movq    %rax, 16+P0 ;                   \
        movq    24+P1, %rax ;                   \
        cmovzq  24+P2, %rax ;                   \
        movq    %rax, 24+P0 ;                   \
        movq    32+P1, %rax ;                   \
        cmovzq  32+P2, %rax ;                   \
        movq    %rax, 32+P0 ;                   \
        movq    40+P1, %rax ;                   \
        cmovzq  40+P2, %rax ;                   \
        movq    %rax, 40+P0 ;                   \
        movq    48+P1, %rax ;                   \
        cmovzq  48+P2, %rax ;                   \
        movq    %rax, 48+P0

// mulpadd(high,low,m) adds %rdx * m to a register-pair (high,low)
// maintaining consistent double-carrying with adcx and adox,
// using %rax and %rbx as temporaries.

#define mulpadd(high,low,m)                     \
        mulxq   m, %rax, %rbx ;                    \
        adcxq   %rax, low ;                       \
        adoxq   %rbx, high

// mulpade(high,low,m) adds %rdx * m to a register-pair (high,low)
// maintaining consistent double-carrying with adcx and adox,
// using %rax as a temporary, assuming high created from scratch
// and that %rbp has value zero.

#define mulpade(high,low,m)                     \
        mulxq   m, %rax, high ;                   \
        adcxq   %rax, low ;                       \
        adoxq   %rbp, high

S2N_BN_SYMBOL(curve448_x448):
        CFI_START
        _CET_ENDBR

// The Windows version literally calls the standard ABI version.
// This simplifies the proofs since subroutine offsets are fixed.

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        movq    %r8, %rdx
        CFI_CALL(Lcurve448_x448_standard)
        CFI_POP(%rsi)
        CFI_POP(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(curve448_x448)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lcurve448_x448_standard)

Lcurve448_x448_standard:
        CFI_START
#endif

// Save registers, make room for temps, preserve input arguments.

        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(NSPACE)

// Move the output pointer to a stable place

        movq    %rdi, res

// Copy the inputs to the local variables with no mangling:
//
//  - The scalar is in principle turned into 1xxx...xxx00 but
//    in the structure below the special handling of these bits is
//    explicit in the main computation; the scalar is just copied.
//
//  - The point x coord is not reduced at all, since in the main loop
//    all values are only weakly reduced, i.e. any 7-word values.

        movq    (%rsi), %rax
        movq    %rax, (%rsp)
        movq    8(%rsi), %rax
        movq    %rax, 8(%rsp)
        movq    16(%rsi), %rax
        movq    %rax, 16(%rsp)
        movq    24(%rsi), %rax
        movq    %rax, 24(%rsp)
        movq    32(%rsi), %rax
        movq    %rax, 32(%rsp)
        movq    40(%rsi), %rax
        movq    %rax, 40(%rsp)
        movq    48(%rsi), %rax
        movq    %rax, 48(%rsp)

        movq    (%rdx), %r8
        movq    8(%rdx), %r9
        movq    16(%rdx), %r10
        movq    24(%rdx), %r11
        movq    32(%rdx), %r12
        movq    40(%rdx), %r13
        movq    48(%rdx), %r14
        movq    %r8, 56(%rsp)
        movq    %r9, 64(%rsp)
        movq    %r10, 72(%rsp)
        movq    %r11, 80(%rsp)
        movq    %r12, 88(%rsp)
        movq    %r13, 96(%rsp)
        movq    %r14, 104(%rsp)

// Initialize with explicit doubling in order to handle set bit 447.
// Set swap = 1 and (xm,zm) = (x,1) then double as (xn,zn) = 2 * (x,1).
// We use the fact that the point x coordinate is still in registers.
// Since zm = 1 we could do the doubling with an operation count of
// 2 * S + M instead of 2 * S + 2 * M, but it does not seem worth
// the slight complication arising from a different linear combination.

        movl    $1, %eax
        movq    %rax, swap
        movq    %rax, 168(%rsp)
        movq    %r8, 448(%rsp)
        movq    %r9, 456(%rsp)
        movq    %r10, 464(%rsp)
        movq    %r11, 472(%rsp)
        movq    %r12, 480(%rsp)
        movq    %r13, 488(%rsp)
        movq    %r14, 496(%rsp)
        xorl    %eax, %eax
        movq    %rax, 176(%rsp)
        movq    %rax, 184(%rsp)
        movq    %rax, 192(%rsp)
        movq    %rax, 200(%rsp)
        movq    %rax, 208(%rsp)
        movq    %rax, 216(%rsp)

        sub_p448w(d,xm,zm)
        add_p448w(s,xm,zm)
        sqr_p448(d,d)
        sqr_p448(s,s)
        sub_p448w(p,s,d)
        cmadd_p448w(e,0x98aa,p,d)
        mul_p448(xn,s,d)
        mul_p448(zn,p,e)

// The main loop over unmodified bits from i = 446, ..., i = 2 (inclusive).
// This is a classic Montgomery ladder, with all values only weakly
// reduced, i.e. any 7-word values congruent to the right ones mod p_448.

        movl    $446, %eax
        movq    %rax, i

Lcurve448_x448_scalarloop:

// sm = xm + zm; sn = xn + zn; dm = xm - zm; dn = xn - zn

        sub_p448w(dm,xm,zm)
        add_p448w(sn,xn,zn)
        sub_p448w(dn,xn,zn)
        add_p448w(sm,xm,zm)

// DOUBLING: mux d = xt - zt and s = xt + zt for appropriate choice of (xt,zt)

        movq    i, %rdx
        movq    %rdx, %rcx
        shrq    $6, %rdx
        movq    (%rsp,%rdx,8), %rdx
        shrq    %cl, %rdx
        andq    $1, %rdx
        cmpq    swap, %rdx
        movq    %rdx, swap

        mux_7(d,dm,dn)
        mux_7(s,sm,sn)

// ADDING: dmsn = dm * sn; dnsm = sm * dn

        mul_p448(dnsm,sm,dn)
        mul_p448(dmsn,sn,dm)

// DOUBLING: d = (xt - zt)^2

        sqr_p448(d,d)

// ADDING: dpro = (dmsn - dnsm)^2, spro = (dmsn + dnsm)^2
// DOUBLING: s = (xt + zt)^2

        sub_p448w(dpro,dmsn,dnsm)
        add_p448w(spro,dmsn,dnsm)
        sqr_p448(s,s)
        sqr_p448(dpro,dpro)

// DOUBLING: p = 4 * xt * zt = s - d

        sub_p448w(p,s,d)

// ADDING: xm' = (dmsn + dnsm)^2

        sqr_p448(xm,spro)

// DOUBLING: e = 39082 * p + d

        cmadd_p448w(e,0x98aa,p,d)

// DOUBLING: xn' = (xt + zt)^2 * (xt - zt)^2 = s * d

        mul_p448(xn,s,d)

// DOUBLING: zn' = (4 * xt * zt) * ((xt - zt)^2 + 39082 * (4 * xt * zt))
//               = p * (d + 39082 * p)

        mul_p448(zn,p,e)

// ADDING: zm' = x * (dmsn - dnsm)^2

        mul_p448(zm,dpro,pointx)

// Loop down as far as 2 (inclusive)

        movq    i, %rax
        subq    $1, %rax
        movq    %rax, i
        cmpq    $2, %rax
        jnc     Lcurve448_x448_scalarloop

// Multiplex directly into (xn,zn) then do two pure doubling steps;
// this accounts for the implicit zeroing of the two lowest bits
// of the scalar.

        movq    swap, %rdx
        testq   %rdx, %rdx
        mux_7(xn,xm,xn)
        mux_7(zn,zm,zn)

        sub_p448w(d,xn,zn)
        add_p448w(s,xn,zn)
        sqr_p448(d,d)
        sqr_p448(s,s)
        sub_p448w(p,s,d)
        cmadd_p448w(e,0x98aa,p,d)
        mul_p448(xn,s,d)
        mul_p448(zn,p,e)

        sub_p448w(d,xn,zn)
        add_p448w(s,xn,zn)
        sqr_p448(d,d)
        sqr_p448(s,s)
        sub_p448w(p,s,d)
        cmadd_p448w(e,0x98aa,p,d)
        mul_p448(xn,s,d)
        mul_p448(zn,p,e)

// The projective result of the scalar multiplication is now (xn,zn).
// Prepare to call the modular inverse function to get zn' = 1/zn

        leaq    ZN(%rsp), %rdi
        leaq    ZN(%rsp), %rsi

// Inline copy of bignum_inv_p448, identical except for stripping out
// the prologue and epilogue saving and restoring registers and making
// and reclaiming room on the stack. For more details and explanations see
// "x86/curve448/bignum_inv_p448.S". Note that the stack it uses for
// its own temporaries is 336 bytes, so it has no effect on variables
// that are needed in the rest of our computation here: res, xn and zn.

        movq    %rdi, 0x140(%rsp)
        xorl    %ebp, %ebp
        leaq    -0x1(%rbp), %rax
        movq    %rax, (%rsp)
        movq    %rax, 0x8(%rsp)
        movq    %rax, 0x10(%rsp)
        movabsq $0xfffffffeffffffff, %rbx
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
        cmovbq  (%rsi), %r8
        cmovbq  0x8(%rsi), %r9
        cmovbq  0x10(%rsi), %r10
        cmovbq  0x18(%rsi), %r11
        cmovbq  0x20(%rsi), %r12
        cmovbq  0x28(%rsi), %r13
        cmovbq  0x30(%rsi), %r14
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
        movq    $0x12,  0x110(%rsp)
        movq    $0x1,  0x118(%rsp)
        jmp     Lcurve448_x448_midloop
Lcurve448_x448_inverseloop:
        movq    %r8, %r9
        sarq    $0x3f, %r9
        xorq    %r9, %r8
        subq    %r9, %r8
        movq    %r10, %r11
        sarq    $0x3f, %r11
        xorq    %r11, %r10
        subq    %r11, %r10
        movq    %r12, %r13
        sarq    $0x3f, %r13
        xorq    %r13, %r12
        subq    %r13, %r12
        movq    %r14, %r15
        sarq    $0x3f, %r15
        xorq    %r15, %r14
        subq    %r15, %r14
        movq    %r8, %rax
        andq    %r9, %rax
        movq    %r10, %rdi
        andq    %r11, %rdi
        addq    %rax, %rdi
        movq    %rdi, 0x100(%rsp)
        movq    %r12, %rax
        andq    %r13, %rax
        movq    %r14, %rsi
        andq    %r15, %rsi
        addq    %rax, %rsi
        movq    %rsi, 0x108(%rsp)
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
        shrdq   $0x3b, %rbx, %rdi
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
        shrdq   $0x3b, %rbp, %rsi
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
        shrdq   $0x3b, %rcx, %rbx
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
        shrdq   $0x3b, %rdi, %rbp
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
        shrdq   $0x3b, %rsi, %rcx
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
        shrdq   $0x3b, %rbx, %rdi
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
        shrdq   $0x3b, %rbp, %rsi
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
        shrdq   $0x3b, %rcx, %rbx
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
        shrdq   $0x3b, %rdi, %rbp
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
        shrdq   $0x3b, %rsi, %rcx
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
        shrdq   $0x3b, %rbx, %rdi
        movq    %rdi, 0x28(%rsp)
        shrdq   $0x3b, %rcx, %rbx
        sarq    $0x3b, %rcx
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
        shrdq   $0x3b, %rbp, %rsi
        movq    %rsi, 0x68(%rsp)
        shrdq   $0x3b, %rbx, %rbp
        movq    %rbp, 0x70(%rsp)
        sarq    $0x3b, %rbx
        movq    %rbx, 0x78(%rsp)
        movq    0x100(%rsp), %rbx
        movq    0x108(%rsp), %rbp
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
        sarq    $0x3f, %rcx
        movq    0x80(%rsp), %rbx
        movq    %rbx, %rax
        shlq    $0x20, %rax
        movq    %rbx, %rdx
        shrq    $0x20, %rdx
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rcx
        addq    %rbx, %r14
        adcq    $0x0, %rcx
        movq    %rcx, %rdx
        sarq    $0x3f, %rdx
        movq    %rcx, %rax
        shlq    $0x20, %rax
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
        sarq    $0x3f, %rcx
        movq    0xc0(%rsp), %rbx
        movq    %rbx, %rax
        shlq    $0x20, %rax
        movq    %rbx, %rdx
        shrq    $0x20, %rdx
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rcx
        addq    %rbx, %r14
        adcq    $0x0, %rcx
        movq    %rcx, %rdx
        sarq    $0x3f, %rdx
        movq    %rcx, %rax
        shlq    $0x20, %rax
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
Lcurve448_x448_midloop:
        movq    0x118(%rsp), %rsi
        movq    (%rsp), %rdx
        movq    0x40(%rsp), %rcx
        movq    %rdx, %rbx
        andq    $0xfffff, %rbx
        movabsq $0xfffffe0000000000, %rax
        orq     %rax, %rbx
        andq    $0xfffff, %rcx
        movabsq $0xc000000000000000, %rax
        orq     %rax, %rcx
        movq    $0xfffffffffffffffe, %rax
        xorl    %ebp, %ebp
        movl    $0x2, %edx
        movq    %rbx, %rdi
        movq    %rax, %r8
        testq   %rsi, %rsi
        cmovs   %rbp, %r8
        testq   $0x1, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        sarq    $1, %rcx
        movl    $0x100000, %eax
        leaq    (%rbx,%rax), %rdx
        leaq    (%rcx,%rax), %rdi
        shlq    $0x16, %rdx
        shlq    $0x16, %rdi
        sarq    $0x2b, %rdx
        sarq    $0x2b, %rdi
        movabsq $0x20000100000, %rax
        leaq    (%rbx,%rax), %rbx
        leaq    (%rcx,%rax), %rcx
        sarq    $0x2a, %rbx
        sarq    $0x2a, %rcx
        movq    %rdx, 0x120(%rsp)
        movq    %rbx, 0x128(%rsp)
        movq    %rdi, 0x130(%rsp)
        movq    %rcx, 0x138(%rsp)
        movq    (%rsp), %r12
        imulq   %r12, %rdi
        imulq   %rdx, %r12
        movq    0x40(%rsp), %r13
        imulq   %r13, %rbx
        imulq   %rcx, %r13
        addq    %rbx, %r12
        addq    %rdi, %r13
        sarq    $0x14, %r12
        sarq    $0x14, %r13
        movq    %r12, %rbx
        andq    $0xfffff, %rbx
        movabsq $0xfffffe0000000000, %rax
        orq     %rax, %rbx
        movq    %r13, %rcx
        andq    $0xfffff, %rcx
        movabsq $0xc000000000000000, %rax
        orq     %rax, %rcx
        movq    $0xfffffffffffffffe, %rax
        movl    $0x2, %edx
        movq    %rbx, %rdi
        movq    %rax, %r8
        testq   %rsi, %rsi
        cmovs   %rbp, %r8
        testq   $0x1, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        sarq    $1, %rcx
        movl    $0x100000, %eax
        leaq    (%rbx,%rax), %r8
        leaq    (%rcx,%rax), %r10
        shlq    $0x16, %r8
        shlq    $0x16, %r10
        sarq    $0x2b, %r8
        sarq    $0x2b, %r10
        movabsq $0x20000100000, %rax
        leaq    (%rbx,%rax), %r15
        leaq    (%rcx,%rax), %r11
        sarq    $0x2a, %r15
        sarq    $0x2a, %r11
        movq    %r13, %rbx
        movq    %r12, %rcx
        imulq   %r8, %r12
        imulq   %r15, %rbx
        addq    %rbx, %r12
        imulq   %r11, %r13
        imulq   %r10, %rcx
        addq    %rcx, %r13
        sarq    $0x14, %r12
        sarq    $0x14, %r13
        movq    %r12, %rbx
        andq    $0xfffff, %rbx
        movabsq $0xfffffe0000000000, %rax
        orq     %rax, %rbx
        movq    %r13, %rcx
        andq    $0xfffff, %rcx
        movabsq $0xc000000000000000, %rax
        orq     %rax, %rcx
        movq    0x120(%rsp), %rax
        imulq   %r8, %rax
        movq    0x130(%rsp), %rdx
        imulq   %r15, %rdx
        imulq   0x128(%rsp), %r8
        imulq   0x138(%rsp), %r15
        addq    %r8, %r15
        leaq    (%rax,%rdx), %r9
        movq    0x120(%rsp), %rax
        imulq   %r10, %rax
        movq    0x130(%rsp), %rdx
        imulq   %r11, %rdx
        imulq   0x128(%rsp), %r10
        imulq   0x138(%rsp), %r11
        addq    %r10, %r11
        leaq    (%rax,%rdx), %r13
        movq    $0xfffffffffffffffe, %rax
        movl    $0x2, %edx
        movq    %rbx, %rdi
        movq    %rax, %r8
        testq   %rsi, %rsi
        cmovs   %rbp, %r8
        testq   $0x1, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        sarq    $1, %rcx
        movl    $0x100000, %eax
        leaq    (%rbx,%rax), %r8
        leaq    (%rcx,%rax), %r12
        shlq    $0x15, %r8
        shlq    $0x15, %r12
        sarq    $0x2b, %r8
        sarq    $0x2b, %r12
        movabsq $0x20000100000, %rax
        leaq    (%rbx,%rax), %r10
        leaq    (%rcx,%rax), %r14
        sarq    $0x2b, %r10
        sarq    $0x2b, %r14
        movq    %r9, %rax
        imulq   %r8, %rax
        movq    %r13, %rdx
        imulq   %r10, %rdx
        imulq   %r15, %r8
        imulq   %r11, %r10
        addq    %r8, %r10
        leaq    (%rax,%rdx), %r8
        movq    %r9, %rax
        imulq   %r12, %rax
        movq    %r13, %rdx
        imulq   %r14, %rdx
        imulq   %r15, %r12
        imulq   %r11, %r14
        addq    %r12, %r14
        leaq    (%rax,%rdx), %r12
        movq    %rsi, 0x118(%rsp)
        decq     0x110(%rsp)
        jne     Lcurve448_x448_inverseloop
        movq    (%rsp), %rax
        movq    0x40(%rsp), %rcx
        imulq   %r8, %rax
        imulq   %r10, %rcx
        addq    %rcx, %rax
        sarq    $0x3f, %rax
        movq    %r8, %r9
        sarq    $0x3f, %r9
        xorq    %r9, %r8
        subq    %r9, %r8
        xorq    %rax, %r9
        movq    %r10, %r11
        sarq    $0x3f, %r11
        xorq    %r11, %r10
        subq    %r11, %r10
        xorq    %rax, %r11
        movq    %r12, %r13
        sarq    $0x3f, %r13
        xorq    %r13, %r12
        subq    %r13, %r12
        xorq    %rax, %r13
        movq    %r14, %r15
        sarq    $0x3f, %r15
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
        sarq    $0x3f, %rcx
        movq    0x80(%rsp), %rbx
        movq    %rbx, %rax
        shlq    $0x20, %rax
        movq    %rbx, %rdx
        shrq    $0x20, %rdx
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    $0x0, %rcx
        addq    %rbx, %r14
        adcq    $0x0, %rcx
        movq    %rcx, %rdx
        sarq    $0x3f, %rdx
        movq    %rcx, %rax
        shlq    $0x20, %rax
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
        leaq    -0x1(%rbp), %rax
        movabsq $0xfffffffeffffffff, %rbx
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
        cmovbq  0x80(%rsp), %r8
        cmovbq  0x88(%rsp), %r9
        cmovbq  0x90(%rsp), %r10
        cmovbq  0x98(%rsp), %r11
        cmovbq  0xa0(%rsp), %r12
        cmovbq  0xa8(%rsp), %r13
        cmovbq  0xb0(%rsp), %r14
        movq    0x140(%rsp), %rdi
        movq    %r8, (%rdi)
        movq    %r9, 0x8(%rdi)
        movq    %r10, 0x10(%rdi)
        movq    %r11, 0x18(%rdi)
        movq    %r12, 0x20(%rdi)
        movq    %r13, 0x28(%rdi)
        movq    %r14, 0x30(%rdi)

// Now the result is xn * (1/zn), which we compute weakly reduced into xn
// and then fully reduce modulo p_448 when writing back to the output.
// Note that in the degenerate case zn = 0 (mod p_448), the modular
// inverse code above will produce 1/zn = 0, giving the correct overall
// X448 result of zero for the point at infinity.

        mul_p448(xn,xn,zn)

// Since xn < 2^448 < 2 * p_448, at most one subtraction of p_448 is
// needed. Form (xn + 2^224 + 1) mod 2^448 = (xn - p_448) mod 2^448,
// with CF set <=> xn >= p_448. If CF is clear we want xn itself, so
// subtract (2^224 + 1) * (1 - CF) again.

        movq    $0x100000000, %rdx
        movq    XN(%rsp), %r8
        addq    $1, %r8
        movq    XN+8(%rsp), %r9
        adcq    $0, %r9
        movq    XN+16(%rsp), %r10
        adcq    $0, %r10
        movq    XN+24(%rsp), %r11
        adcq    %rdx, %r11
        movq    XN+32(%rsp), %r12
        adcq    $0, %r12
        movq    XN+40(%rsp), %r13
        adcq    $0, %r13
        movq    XN+48(%rsp), %r14
        adcq    $0, %r14
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    %rdx, %r11
        sbbq    $0, %r12
        sbbq    $0, %r13
        sbbq    $0, %r14

        movq    res, %rdi
        movq    %r8, (%rdi)
        movq    %r9, 8(%rdi)
        movq    %r10, 16(%rdi)
        movq    %r11, 24(%rdi)
        movq    %r12, 32(%rdi)
        movq    %r13, 40(%rdi)
        movq    %r14, 48(%rdi)

// Restore stack and registers

        CFI_INC_RSP(NSPACE)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

#if WINDOWS_ABI
S2N_BN_SIZE_DIRECTIVE(Lcurve448_x448_standard)
#else
S2N_BN_SIZE_DIRECTIVE(curve448_x448)
#endif

// Local copies of the field multiplication and squaring, with the
// weak final reduction explained above and without the saving and
// restoring of registers, which the main code above does not need.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lcurve448_x448_mul_p448)

Lcurve448_x448_mul_p448:
        CFI_START
        CFI_DEC_RSP(64)
        movq    %rdi,  56(%rsp)

// Copy y into a safe register to start with

        movq    %rdx, %rcx

// A 7x7 schoolbook product by rows with MULX, the low half going to the
// stack in %rsp[0..6] and the high half staying in the rotating register
// window %r8,...,%r15. The first row is a plain add-with-carry chain.

        xorl    %ebp, %ebp
        movq    (%rcx), %rdx
        mulxq   (%rsi), %r8, %r9
        movq    %r8, (%rsp)
        mulxq   8(%rsi), %rbx, %r10
        addq    %rbx, %r9
        mulxq   16(%rsi), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   24(%rsi), %rbx, %r12
        adcq    %rbx, %r11
        mulxq   32(%rsi), %rbx, %r13
        adcq    %rbx, %r12
        mulxq   40(%rsi), %rbx, %r14
        adcq    %rbx, %r13
        mulxq   48(%rsi), %rbx, %r15
        adcq    %rbx, %r14
        adcq    %rbp, %r15

// Row 1

        xorl    %ebp, %ebp
        movq    8(%rcx), %rdx
        mulpadd(%r10,%r9,(%rsi))
        movq    %r9, 8(%rsp)
        mulpadd(%r11,%r10,8(%rsi))
        mulpadd(%r12,%r11,16(%rsi))
        mulpadd(%r13,%r12,24(%rsi))
        mulpadd(%r14,%r13,32(%rsi))
        mulpadd(%r15,%r14,40(%rsi))
        mulpade(%r8,%r15,48(%rsi))
        adcq    %rbp, %r8

// Row 2

        xorl    %ebp, %ebp
        movq    16(%rcx), %rdx
        mulpadd(%r11,%r10,(%rsi))
        movq    %r10, 16(%rsp)
        mulpadd(%r12,%r11,8(%rsi))
        mulpadd(%r13,%r12,16(%rsi))
        mulpadd(%r14,%r13,24(%rsi))
        mulpadd(%r15,%r14,32(%rsi))
        mulpadd(%r8,%r15,40(%rsi))
        mulpade(%r9,%r8,48(%rsi))
        adcq    %rbp, %r9

// Row 3

        xorl    %ebp, %ebp
        movq    24(%rcx), %rdx
        mulpadd(%r12,%r11,(%rsi))
        movq    %r11, 24(%rsp)
        mulpadd(%r13,%r12,8(%rsi))
        mulpadd(%r14,%r13,16(%rsi))
        mulpadd(%r15,%r14,24(%rsi))
        mulpadd(%r8,%r15,32(%rsi))
        mulpadd(%r9,%r8,40(%rsi))
        mulpade(%r10,%r9,48(%rsi))
        adcq    %rbp, %r10

// Row 4

        xorl    %ebp, %ebp
        movq    32(%rcx), %rdx
        mulpadd(%r13,%r12,(%rsi))
        movq    %r12, 32(%rsp)
        mulpadd(%r14,%r13,8(%rsi))
        mulpadd(%r15,%r14,16(%rsi))
        mulpadd(%r8,%r15,24(%rsi))
        mulpadd(%r9,%r8,32(%rsi))
        mulpadd(%r10,%r9,40(%rsi))
        mulpade(%r11,%r10,48(%rsi))
        adcq    %rbp, %r11

// Row 5

        xorl    %ebp, %ebp
        movq    40(%rcx), %rdx
        mulpadd(%r14,%r13,(%rsi))
        movq    %r13, 40(%rsp)
        mulpadd(%r15,%r14,8(%rsi))
        mulpadd(%r8,%r15,16(%rsi))
        mulpadd(%r9,%r8,24(%rsi))
        mulpadd(%r10,%r9,32(%rsi))
        mulpadd(%r11,%r10,40(%rsi))
        mulpade(%r12,%r11,48(%rsi))
        adcq    %rbp, %r12

// Row 6

        xorl    %ebp, %ebp
        movq    48(%rcx), %rdx
        mulpadd(%r15,%r14,(%rsi))
        movq    %r14, 48(%rsp)
        mulpadd(%r8,%r15,8(%rsi))
        mulpadd(%r9,%r8,16(%rsi))
        mulpadd(%r10,%r9,24(%rsi))
        mulpadd(%r11,%r10,32(%rsi))
        mulpadd(%r12,%r11,40(%rsi))
        mulpade(%r13,%r12,48(%rsi))
        adcq    %rbp, %r13

// Now the product is 2^448 * H + L with the low half L in %rsp[0..6] and
// the high half H = [%r13;%r12;%r11;%r10;%r9;%r8;%r15]. Write theta = 2^224, so
// that 2^448 == theta + 1 (mod p_448), and H = C + theta * D where C and
// D are both < 2^224. Then since theta^2 == theta + 1 (mod p_448),
//
//   2^448 * H == H + theta * C + theta^2 * D
//             == H + theta * D + (D + theta * C)  (mod p_448)
//
// where rot(H) = D + theta * C is H rotated right by 224 bits. So we
// form S = L + (H + theta * D) + rot(H), which is < 4 * 2^448.
//
// First get rot(H) in [%rdi;%rsi;%rdx;%rcx;%rbx;%rax;%r14] using SHRD.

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

// H + theta * D = H + (H with its low 224 bits cleared), in the
// 8 words [%rbp;%r13;%r12;%r11;%r10;%r9;%r8;%r15]

        movq    $0xffffffff00000000, %rbp
        andq    %r10, %rbp
        addq    %rbp, %r10
        movl    $0, %ebp
        adcq    %r11, %r11
        adcq    %r12, %r12
        adcq    %r13, %r13
        adcq    %rbp, %rbp

// Add L

        addq    (%rsp), %r15
        adcq    8(%rsp), %r8
        adcq    16(%rsp), %r9
        adcq    24(%rsp), %r10
        adcq    32(%rsp), %r11
        adcq    40(%rsp), %r12
        adcq    48(%rsp), %r13
        adcq    $0, %rbp

// Add rot(H)

        addq    %r14, %r15
        adcq    %rax, %r8
        adcq    %rbx, %r9
        adcq    %rcx, %r10
        adcq    %rdx, %r11
        adcq    %rsi, %r12
        adcq    %rdi, %r13
        adcq    $0, %rbp

// Now S = 2^448 * c + [%r13;%r12;%r11;%r10;%r9;%r8;%r15] with c = %rbp <= 3.
// Since 2^448 == theta + 1 (mod p_448), add c * (theta + 1) to the low
// 448 bits. If this carries out again, the low 448 bits are now
// < 3 * (theta + 1) < 2^226, so adding (theta + 1) once more affects only
// the low 4 words and cannot carry out. The result is a 7-word value
// congruent to S modulo p_448, but not necessarily reduced. The
// "cmovc" forms 2^32 * CF without changing CF, which is used directly
// for the lowest word.

        movq    %rbp, %rax
        shlq    $32, %rax
        xorl    %ebx, %ebx
        movq    $0x100000000, %rcx
        addq    %rbp, %r15
        adcq    $0, %r8
        adcq    $0, %r9
        adcq    %rax, %r10
        adcq    $0, %r11
        adcq    $0, %r12
        adcq    $0, %r13
        cmovcq  %rcx, %rbx
        adcq    $0, %r15
        adcq    $0, %r8
        adcq    $0, %r9
        adcq    %rbx, %r10

// Write back the result

        movq     56(%rsp), %rdi
        movq    %r15, (%rdi)
        movq    %r8, 8(%rdi)
        movq    %r9, 16(%rdi)
        movq    %r10, 24(%rdi)
        movq    %r11, 32(%rdi)
        movq    %r12, 40(%rdi)
        movq    %r13, 48(%rdi)

        CFI_INC_RSP(64)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lcurve448_x448_mul_p448)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lcurve448_x448_sqr_p448)

Lcurve448_x448_sqr_p448:
        CFI_START
        CFI_DEC_RSP(64)
        movq    %rdi,  56(%rsp)

// The cross products x[i] * x[j] with i < j in three chains of seven
// products each, switching the multiplier mid-chain to keep them aligned,
// in the rotating register window %r8,...,%r15, with the finished low
// positions going to the stack in %rsp[1..6]. The first chain is
// x[0] * x[1..6] + x[3] * x[4], a single ADCX carry chain.

        xorl    %ebp, %ebp
        movq    (%rsi), %rdx
        mulxq   8(%rsi), %r9, %rax
        mulxq   16(%rsi), %r10, %rbx
        adcxq   %rax, %r10
        mulxq   24(%rsi), %r11, %rax
        adcxq   %rbx, %r11
        mulxq   32(%rsi), %r12, %rbx
        adcxq   %rax, %r12
        mulxq   40(%rsi), %r13, %rax
        adcxq   %rbx, %r13
        mulxq   48(%rsi), %r14, %rbx
        adcxq   %rax, %r14
        movq    24(%rsi), %rdx
        mulxq   32(%rsi), %r15, %r8
        adcxq   %rbx, %r15
        adcxq   %rbp, %r8
        movq    %r9, 8(%rsp)
        movq    %r10, 16(%rsp)

// Second chain: x[1] * x[2..6] + x[5] * x[3..4]

        xorl    %ebp, %ebp
        movq    8(%rsi), %rdx
        mulpadd(%r12,%r11,16(%rsi))
        movq    %r11, 24(%rsp)
        mulpadd(%r13,%r12,24(%rsi))
        movq    %r12, 32(%rsp)
        mulpadd(%r14,%r13,32(%rsi))
        mulpadd(%r15,%r14,40(%rsi))
        mulpadd(%r8,%r15,48(%rsi))
        movq    40(%rsi), %rdx
        mulpade(%r9,%r8,24(%rsi))
        mulpade(%r10,%r9,32(%rsi))
        adcxq   %rbp, %r10

// Third chain: x[2] * x[3..6] + x[6] * x[3..5]

        xorl    %ebp, %ebp
        movq    16(%rsi), %rdx
        mulpadd(%r14,%r13,24(%rsi))
        movq    %r13, 40(%rsp)
        mulpadd(%r15,%r14,32(%rsi))
        movq    %r14, 48(%rsp)
        mulpadd(%r8,%r15,40(%rsi))
        mulpadd(%r9,%r8,48(%rsi))
        movq    48(%rsi), %rdx
        mulpadd(%r10,%r9,24(%rsi))
        mulpade(%r11,%r10,32(%rsi))
        mulpade(%r12,%r11,40(%rsi))
        adcxq   %rbp, %r12

// Double the cross products (ADCX chain) and add the squares (ADOX chain)

        xorl    %ebp, %ebp
        movq    (%rsi), %rdx
        mulxq   %rdx, %rax, %rcx
        movq    %rax, (%rsp)
        movq    8(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rcx, %rax
        movq    %rax, 8(%rsp)

        movq    8(%rsi), %rdx
        mulxq   %rdx, %rdx, %rcx
        movq    16(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rdx, %rax
        movq    %rax, 16(%rsp)
        movq    24(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rcx, %rax
        movq    %rax, 24(%rsp)

        movq    16(%rsi), %rdx
        mulxq   %rdx, %rdx, %rcx
        movq    32(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rdx, %rax
        movq    %rax, 32(%rsp)
        movq    40(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rcx, %rax
        movq    %rax, 40(%rsp)

        movq    24(%rsi), %rdx
        mulxq   %rdx, %rdx, %rcx
        movq    48(%rsp), %rax
        adcxq   %rax, %rax
        adoxq   %rdx, %rax
        movq    %rax, 48(%rsp)
        adcxq   %r15, %r15
        adoxq   %rcx, %r15

        movq    32(%rsi), %rdx
        mulxq   %rdx, %rdx, %rcx
        adcxq   %r8, %r8
        adoxq   %rdx, %r8
        adcxq   %r9, %r9
        adoxq   %rcx, %r9

        movq    40(%rsi), %rdx
        mulxq   %rdx, %rdx, %rcx
        adcxq   %r10, %r10
        adoxq   %rdx, %r10
        adcxq   %r11, %r11
        adoxq   %rcx, %r11

        movq    48(%rsi), %rdx
        mulxq   %rdx, %rdx, %r13
        adcxq   %r12, %r12
        adoxq   %rdx, %r12
        adcxq   %rbp, %r13
        adoxq   %rbp, %r13

// Now the square is 2^448 * H + L with the low half L in %rsp[0..6] and
// the high half H = [%r13;%r12;%r11;%r10;%r9;%r8;%r15]. Write theta = 2^224, so
// that 2^448 == theta + 1 (mod p_448), and H = C + theta * D where C and
// D are both < 2^224. Then since theta^2 == theta + 1 (mod p_448),
//
//   2^448 * H == H + theta * C + theta^2 * D
//             == H + theta * D + (D + theta * C)  (mod p_448)
//
// where rot(H) = D + theta * C is H rotated right by 224 bits. So we
// form S = L + (H + theta * D) + rot(H), which is < 4 * 2^448.
//
// First get rot(H) in [%rdi;%rsi;%rdx;%rcx;%rbx;%rax;%r14] using SHRD.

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

// H + theta * D = H + (H with its low 224 bits cleared), in the
// 8 words [%rbp;%r13;%r12;%r11;%r10;%r9;%r8;%r15]

        movq    $0xffffffff00000000, %rbp
        andq    %r10, %rbp
        addq    %rbp, %r10
        movl    $0, %ebp
        adcq    %r11, %r11
        adcq    %r12, %r12
        adcq    %r13, %r13
        adcq    %rbp, %rbp

// Add L

        addq    (%rsp), %r15
        adcq    8(%rsp), %r8
        adcq    16(%rsp), %r9
        adcq    24(%rsp), %r10
        adcq    32(%rsp), %r11
        adcq    40(%rsp), %r12
        adcq    48(%rsp), %r13
        adcq    $0, %rbp

// Add rot(H)

        addq    %r14, %r15
        adcq    %rax, %r8
        adcq    %rbx, %r9
        adcq    %rcx, %r10
        adcq    %rdx, %r11
        adcq    %rsi, %r12
        adcq    %rdi, %r13
        adcq    $0, %rbp

// Now S = 2^448 * c + [%r13;%r12;%r11;%r10;%r9;%r8;%r15] with c = %rbp <= 3.
// Since 2^448 == theta + 1 (mod p_448), add c * (theta + 1) to the low
// 448 bits. If this carries out again, the low 448 bits are now
// < 3 * (theta + 1) < 2^226, so adding (theta + 1) once more affects only
// the low 4 words and cannot carry out. The result is a 7-word value
// congruent to S modulo p_448, but not necessarily reduced. The
// "cmovc" forms 2^32 * CF without changing CF, which is used directly
// for the lowest word.

        movq    %rbp, %rax
        shlq    $32, %rax
        xorl    %ebx, %ebx
        movq    $0x100000000, %rcx
        addq    %rbp, %r15
        adcq    $0, %r8
        adcq    $0, %r9
        adcq    %rax, %r10
        adcq    $0, %r11
        adcq    $0, %r12
        adcq    $0, %r13
        cmovcq  %rcx, %rbx
        adcq    $0, %r15
        adcq    $0, %r8
        adcq    $0, %r9
        adcq    %rbx, %r10

// Write back the result

        movq     56(%rsp), %rdi
        movq    %r15, (%rdi)
        movq    %r8, 8(%rdi)
        movq    %r9, 16(%rdi)
        movq    %r10, 24(%rdi)
        movq    %r11, 32(%rdi)
        movq    %r12, 40(%rdi)
        movq    %r13, 48(%rdi)

        CFI_INC_RSP(64)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lcurve448_x448_sqr_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
