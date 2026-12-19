// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// The x448 function for curve448
// Inputs scalar[7], point[7]; output res[7]
//
// extern void curve448_x448_alt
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


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(curve448_x448_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(curve448_x448_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(curve448_x448_alt)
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
// squaring. These are versions of bignum_mul_p448_alt and
// bignum_sqr_p448_alt that only guarantee a 7-word result congruent to
// the true one modulo p_448, not a reduced one, but accept any 7-word
// inputs, so all intermediate results need only be weakly reduced.

#define mul_p448(P0,P1,P2)                      \
        leaq    P0, %rdi ;                      \
        leaq    P1, %rsi ;                      \
        leaq    P2, %rdx ;                      \
        CFI_CALL(Lcurve448_x448_alt_mul_p448)

#define sqr_p448(P0,P1)                         \
        leaq    P0, %rdi ;                      \
        leaq    P1, %rsi ;                      \
        CFI_CALL(Lcurve448_x448_alt_sqr_p448)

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
        movl    $C1, %ecx ;                        \
        movq    P2, %rax ;                      \
        mulq    %rcx;                            \
        movq    %rax, %r8 ;                        \
        movq    %rdx, %r9 ;                        \
        movq    8+P2, %rax ;                    \
        mulq    %rcx;                            \
        xorl    %r10d, %r10d ;                     \
        addq    %rax, %r9 ;                        \
        adcq    %rdx, %r10 ;                       \
        movq    16+P2, %rax ;                   \
        mulq    %rcx;                            \
        xorl    %r11d, %r11d ;                     \
        addq    %rax, %r10 ;                       \
        adcq    %rdx, %r11 ;                       \
        movq    24+P2, %rax ;                   \
        mulq    %rcx;                            \
        xorl    %r12d, %r12d ;                     \
        addq    %rax, %r11 ;                       \
        adcq    %rdx, %r12 ;                       \
        movq    32+P2, %rax ;                   \
        mulq    %rcx;                            \
        xorl    %r13d, %r13d ;                     \
        addq    %rax, %r12 ;                       \
        adcq    %rdx, %r13 ;                       \
        movq    40+P2, %rax ;                   \
        mulq    %rcx;                            \
        xorl    %r14d, %r14d ;                     \
        addq    %rax, %r13 ;                       \
        adcq    %rdx, %r14 ;                       \
        movq    48+P2, %rax ;                   \
        mulq    %rcx;                            \
        xorl    %r15d, %r15d ;                     \
        addq    %rax, %r14 ;                       \
        adcq    %rdx, %r15 ;                       \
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

// Macro for the key "multiply and add to (c,h,l)" step

#define combadd(c,h,l,numa,numb)                \
        movq    numa, %rax ;                      \
        mulq     numb;                 \
        addq    %rax, l ;                         \
        adcq    %rdx, h ;                         \
        adcq    $0, c

// A short form where we don't expect a top carry

#define combads(h,l,numa,numb)                  \
        movq    numa, %rax ;                      \
        mulq     numb;                 \
        addq    %rax, l ;                         \
        adcq    %rdx, h

// Stack layout: the low 7 words of the square at %rsp[0..6], the output
// pointer at %rsp[7] and the words 1..13 of the sum of the squares
// x[i]^2 * 2^(128*i) at %rsp[8..20]

#define zsave  56(%rsp)
#define sq(k)  56+8*(k)(%rsp)

// Square x[i] into the two stack words sq(2*i) and sq(2*i+1)

#define sqrstore(i)                             \
        movq    8*(i)(%rsi), %rax ;                 \
        mulq    %rax;                            \
        movq    %rax, sq(2*(i)) ;                 \
        movq    %rdx, sq(2*(i)+1)

// Start a row of cross products: (%rbx,l) = x[j] * x[i]

#define rowstart(l,i,j)                         \
        movq    8*(j)(%rsi), %rax ;                 \
        mulq     8*(i)(%rsi);            \
        movq    %rax, l ;                         \
        movq    %rdx, %rbx

// Continue the first row: (%rbx,l) = x[j] * x[i] + %rbx

#define rowmove(l,i,j)                          \
        movq    8*(j)(%rsi), %rax ;                 \
        mulq     8*(i)(%rsi);            \
        addq    %rbx, %rax ;                       \
        adcq    $0, %rdx ;                         \
        movq    %rax, l ;                         \
        movq    %rdx, %rbx

// Start a later row: (%rbx,l) = x[j] * x[i] + l

#define rowfirst(l,i,j)                         \
        movq    8*(j)(%rsi), %rax ;                 \
        mulq     8*(i)(%rsi);            \
        addq    %rax, l ;                         \
        adcq    $0, %rdx ;                         \
        movq    %rdx, %rbx

// Continue a later row: (%rbx,l) = x[j] * x[i] + %rbx + l

#define rowadd(l,i,j)                           \
        movq    8*(j)(%rsi), %rax ;                 \
        mulq     8*(i)(%rsi);            \
        addq    %rbx, %rax ;                       \
        adcq    $0, %rdx ;                         \
        addq    %rax, l ;                         \
        adcq    $0, %rdx ;                         \
        movq    %rdx, %rbx

// Finish a later row: (h,l) = x[j] * x[i] + %rbx + l

#define rowlast(h,l,i,j)                        \
        movq    8*(j)(%rsi), %rax ;                 \
        mulq     8*(i)(%rsi);            \
        addq    %rbx, %rax ;                       \
        adcq    $0, %rdx ;                         \
        addq    %rax, l ;                         \
        adcq    $0, %rdx ;                         \
        movq    %rdx, h

S2N_BN_SYMBOL(curve448_x448_alt):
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
        CFI_CALL(Lcurve448_x448_alt_standard)
        CFI_POP(%rsi)
        CFI_POP(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(curve448_x448_alt)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lcurve448_x448_alt_standard)

Lcurve448_x448_alt_standard:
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

Lcurve448_x448_alt_scalarloop:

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
        jnc     Lcurve448_x448_alt_scalarloop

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
        jmp     Lcurve448_x448_alt_midloop
Lcurve448_x448_alt_inverseloop:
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
Lcurve448_x448_alt_midloop:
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
        jne     Lcurve448_x448_alt_inverseloop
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
S2N_BN_SIZE_DIRECTIVE(Lcurve448_x448_alt_standard)
#else
S2N_BN_SIZE_DIRECTIVE(curve448_x448_alt)
#endif

// Local copies of the field multiplication and squaring, with the
// weak final reduction explained above and without the saving and
// restoring of registers, which the main code above does not need.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lcurve448_x448_alt_mul_p448)

Lcurve448_x448_alt_mul_p448:
        CFI_START
        CFI_DEC_RSP(64)
        movq    %rdi,  56(%rsp)

// Copy y into a safe register to start with

        movq    %rdx, %rcx

// A 7x7 product by columns with MUL and a rotating 3-word window. The
// columns 0..6 go to the stack in %rsp[0..6] and the columns 7..13 stay in
// the registers [%rdi;%rbp;%rbx;%r15;%r14;%r13;%r12].
// Column 0

        movq    (%rsi), %rax
        mulq     (%rcx)
        movq    %rax, (%rsp)
        movq    %rdx, %rbp

// Column 1

        xorl    %edi, %edi
        xorl    %r8d, %r8d
        combadd(%r8,%rdi,%rbp,(%rsi),8(%rcx))
        combadd(%r8,%rdi,%rbp,8(%rsi),(%rcx))
        movq    %rbp, 8(%rsp)

// Column 2

        xorl    %r9d, %r9d
        combadd(%r9,%r8,%rdi,(%rsi),16(%rcx))
        combadd(%r9,%r8,%rdi,8(%rsi),8(%rcx))
        combadd(%r9,%r8,%rdi,16(%rsi),(%rcx))
        movq    %rdi, 16(%rsp)

// Column 3

        xorl    %r10d, %r10d
        combadd(%r10,%r9,%r8,(%rsi),24(%rcx))
        combadd(%r10,%r9,%r8,8(%rsi),16(%rcx))
        combadd(%r10,%r9,%r8,16(%rsi),8(%rcx))
        combadd(%r10,%r9,%r8,24(%rsi),(%rcx))
        movq    %r8, 24(%rsp)

// Column 4

        xorl    %r11d, %r11d
        combadd(%r11,%r10,%r9,(%rsi),32(%rcx))
        combadd(%r11,%r10,%r9,8(%rsi),24(%rcx))
        combadd(%r11,%r10,%r9,16(%rsi),16(%rcx))
        combadd(%r11,%r10,%r9,24(%rsi),8(%rcx))
        combadd(%r11,%r10,%r9,32(%rsi),(%rcx))
        movq    %r9, 32(%rsp)

// Column 5

        xorl    %r12d, %r12d
        combadd(%r12,%r11,%r10,(%rsi),40(%rcx))
        combadd(%r12,%r11,%r10,8(%rsi),32(%rcx))
        combadd(%r12,%r11,%r10,16(%rsi),24(%rcx))
        combadd(%r12,%r11,%r10,24(%rsi),16(%rcx))
        combadd(%r12,%r11,%r10,32(%rsi),8(%rcx))
        combadd(%r12,%r11,%r10,40(%rsi),(%rcx))
        movq    %r10, 40(%rsp)

// Column 6

        xorl    %r13d, %r13d
        combadd(%r13,%r12,%r11,(%rsi),48(%rcx))
        combadd(%r13,%r12,%r11,8(%rsi),40(%rcx))
        combadd(%r13,%r12,%r11,16(%rsi),32(%rcx))
        combadd(%r13,%r12,%r11,24(%rsi),24(%rcx))
        combadd(%r13,%r12,%r11,32(%rsi),16(%rcx))
        combadd(%r13,%r12,%r11,40(%rsi),8(%rcx))
        combadd(%r13,%r12,%r11,48(%rsi),(%rcx))
        movq    %r11, 48(%rsp)

// Column 7

        xorl    %r14d, %r14d
        combadd(%r14,%r13,%r12,8(%rsi),48(%rcx))
        combadd(%r14,%r13,%r12,16(%rsi),40(%rcx))
        combadd(%r14,%r13,%r12,24(%rsi),32(%rcx))
        combadd(%r14,%r13,%r12,32(%rsi),24(%rcx))
        combadd(%r14,%r13,%r12,40(%rsi),16(%rcx))
        combadd(%r14,%r13,%r12,48(%rsi),8(%rcx))

// Column 8

        xorl    %r15d, %r15d
        combadd(%r15,%r14,%r13,16(%rsi),48(%rcx))
        combadd(%r15,%r14,%r13,24(%rsi),40(%rcx))
        combadd(%r15,%r14,%r13,32(%rsi),32(%rcx))
        combadd(%r15,%r14,%r13,40(%rsi),24(%rcx))
        combadd(%r15,%r14,%r13,48(%rsi),16(%rcx))

// Column 9

        xorl    %ebx, %ebx
        combadd(%rbx,%r15,%r14,24(%rsi),48(%rcx))
        combadd(%rbx,%r15,%r14,32(%rsi),40(%rcx))
        combadd(%rbx,%r15,%r14,40(%rsi),32(%rcx))
        combadd(%rbx,%r15,%r14,48(%rsi),24(%rcx))

// Column 10

        xorl    %ebp, %ebp
        combadd(%rbp,%rbx,%r15,32(%rsi),48(%rcx))
        combadd(%rbp,%rbx,%r15,40(%rsi),40(%rcx))
        combadd(%rbp,%rbx,%r15,48(%rsi),32(%rcx))

// Column 11

        xorl    %edi, %edi
        combadd(%rdi,%rbp,%rbx,40(%rsi),48(%rcx))
        combadd(%rdi,%rbp,%rbx,48(%rsi),40(%rcx))

// Columns 12 and 13

        combads(%rdi,%rbp,48(%rsi),48(%rcx))

// Now the product is 2^448 * H + L with the low half L in %rsp[0..6] and
// the high half H = [%rdi;%rbp;%rbx;%r15;%r14;%r13;%r12]. Write theta = 2^224, so
// that 2^448 == theta + 1 (mod p_448), and H = C + theta * D where C and
// D are both < 2^224. Then since theta^2 == theta + 1 (mod p_448),
//
//   2^448 * H == H + theta * C + theta^2 * D
//             == H + theta * D + (D + theta * C)  (mod p_448)
//
// where rot(H) = D + theta * C is H rotated right by 224 bits. So we
// form S = L + (H + theta * D) + rot(H), which is < 4 * 2^448.
//
// First get rot(H) in [%rsi;%rdx;%rax;%r11;%r10;%r9;%r8] using SHRD.

        movq    %r15, %r8
        shrdq   $32, %rbx, %r8
        movq    %rbx, %r9
        shrdq   $32, %rbp, %r9
        movq    %rbp, %r10
        shrdq   $32, %rdi, %r10
        movq    %rdi, %r11
        shrdq   $32, %r12, %r11
        movq    %r12, %rax
        shrdq   $32, %r13, %rax
        movq    %r13, %rdx
        shrdq   $32, %r14, %rdx
        movq    %r14, %rsi
        shrdq   $32, %r15, %rsi

// H + theta * D = H + (H with its low 224 bits cleared), in the
// 8 words [%rcx;%rdi;%rbp;%rbx;%r15;%r14;%r13;%r12]

        movq    $0xffffffff00000000, %rcx
        andq    %r15, %rcx
        addq    %rcx, %r15
        movl    $0, %ecx
        adcq    %rbx, %rbx
        adcq    %rbp, %rbp
        adcq    %rdi, %rdi
        adcq    %rcx, %rcx

// Add L

        addq    (%rsp), %r12
        adcq    8(%rsp), %r13
        adcq    16(%rsp), %r14
        adcq    24(%rsp), %r15
        adcq    32(%rsp), %rbx
        adcq    40(%rsp), %rbp
        adcq    48(%rsp), %rdi
        adcq    $0, %rcx

// Add rot(H)

        addq    %r8, %r12
        adcq    %r9, %r13
        adcq    %r10, %r14
        adcq    %r11, %r15
        adcq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    %rsi, %rdi
        adcq    $0, %rcx

// Now S = 2^448 * c + [%rdi;%rbp;%rbx;%r15;%r14;%r13;%r12] with c = %rcx <= 3.
// Since 2^448 == theta + 1 (mod p_448), add c * (theta + 1) to the low
// 448 bits. If this carries out again, the low 448 bits are now
// < 3 * (theta + 1) < 2^226, so adding (theta + 1) once more affects only
// the low 4 words and cannot carry out. The result is a 7-word value
// congruent to S modulo p_448, but not necessarily reduced. The
// "cmovc" forms 2^32 * CF without changing CF, which is used directly
// for the lowest word.

        movq    %rcx, %r9
        shlq    $32, %r9
        xorl    %r10d, %r10d
        movq    $0x100000000, %r11
        addq    %rcx, %r12
        adcq    $0, %r13
        adcq    $0, %r14
        adcq    %r9, %r15
        adcq    $0, %rbx
        adcq    $0, %rbp
        adcq    $0, %rdi
        cmovcq  %r11, %r10
        adcq    $0, %r12
        adcq    $0, %r13
        adcq    $0, %r14
        adcq    %r10, %r15

// Write back the result

        movq     56(%rsp), %r8
        movq    %r12, (%r8)
        movq    %r13, 8(%r8)
        movq    %r14, 16(%r8)
        movq    %r15, 24(%r8)
        movq    %rbx, 32(%r8)
        movq    %rbp, 40(%r8)
        movq    %rdi, 48(%r8)

        CFI_INC_RSP(64)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lcurve448_x448_alt_mul_p448)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lcurve448_x448_alt_sqr_p448)

Lcurve448_x448_alt_sqr_p448:
        CFI_START
        CFI_DEC_RSP(168)
        movq    %rdi,  56(%rsp)

// The squares x[i]^2 first, word 0 going directly to %rsp[0]

        movq    (%rsi), %rax
        mulq    %rax
        movq    %rax, (%rsp)
        movq    %rdx, sq(1)
        sqrstore(1)
        sqrstore(2)
        sqrstore(3)
        sqrstore(4)
        sqrstore(5)
        sqrstore(6)

// The cross products x[i] * x[j] with i < j by rows, each row being a
// single carry chain through the carry word %rbx. The finished positions
// 1..6 go to the stack and positions 7..12 stay in [%rbp;%r15;%r14;%r13;%r12;%r11].
// Row 0: positions 1..7 in [%r11;%r10;%r9;%r8;%rdi;%rcx;%rbp]

        rowstart(%rbp,0,1)
        rowmove(%rcx,0,2)
        rowmove(%rdi,0,3)
        rowmove(%r8,0,4)
        rowmove(%r9,0,5)
        movq    48(%rsi), %rax
        mulq     (%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        movq    %rax, %r10
        movq    %rdx, %r11
        movq    %rbp, 8(%rsp)
        movq    %rcx, 16(%rsp)

// Row 1: positions 3..8

        rowfirst(%rdi,1,2)
        rowadd(%r8,1,3)
        rowadd(%r9,1,4)
        rowadd(%r10,1,5)
        rowlast(%r12,%r11,1,6)
        movq    %rdi, 24(%rsp)
        movq    %r8, 32(%rsp)

// Row 2: positions 5..9

        rowfirst(%r9,2,3)
        rowadd(%r10,2,4)
        rowadd(%r11,2,5)
        rowlast(%r13,%r12,2,6)
        movq    %r9, 40(%rsp)
        movq    %r10, 48(%rsp)

// Row 3: positions 7..10

        rowfirst(%r11,3,4)
        rowadd(%r12,3,5)
        rowlast(%r14,%r13,3,6)

// Row 4: positions 9..11

        rowfirst(%r13,4,5)
        rowlast(%r15,%r14,4,6)

// Row 5: positions 11..12

        movq    48(%rsi), %rax
        mulq     40(%rsi)
        addq    %rax, %r15
        adcq    $0, %rdx
        movq    %rdx, %rbp

// Double the cross products, the top position 13 going to %rcx

        movl    $0, %ecx
        movq    8(%rsp), %rax
        addq    %rax, %rax
        movq    %rax, 8(%rsp)
        movq    16(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 16(%rsp)
        movq    24(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 24(%rsp)
        movq    32(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 32(%rsp)
        movq    40(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 40(%rsp)
        movq    48(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 48(%rsp)
        adcq    %r11, %r11
        adcq    %r12, %r12
        adcq    %r13, %r13
        adcq    %r14, %r14
        adcq    %r15, %r15
        adcq    %rbp, %rbp
        adcq    %rcx, %rcx

// Add the squares

        movq    8(%rsp), %rax
        addq    sq(1), %rax
        movq    %rax, 8(%rsp)
        movq    16(%rsp), %rax
        adcq    sq(2), %rax
        movq    %rax, 16(%rsp)
        movq    24(%rsp), %rax
        adcq    sq(3), %rax
        movq    %rax, 24(%rsp)
        movq    32(%rsp), %rax
        adcq    sq(4), %rax
        movq    %rax, 32(%rsp)
        movq    40(%rsp), %rax
        adcq    sq(5), %rax
        movq    %rax, 40(%rsp)
        movq    48(%rsp), %rax
        adcq    sq(6), %rax
        movq    %rax, 48(%rsp)
        adcq    sq(7), %r11
        adcq    sq(8), %r12
        adcq    sq(9), %r13
        adcq    sq(10), %r14
        adcq    sq(11), %r15
        adcq    sq(12), %rbp
        adcq    sq(13), %rcx

// Now the square is 2^448 * H + L with the low half L in %rsp[0..6] and
// the high half H = [%rcx;%rbp;%r15;%r14;%r13;%r12;%r11]. Write theta = 2^224, so
// that 2^448 == theta + 1 (mod p_448), and H = C + theta * D where C and
// D are both < 2^224. Then since theta^2 == theta + 1 (mod p_448),
//
//   2^448 * H == H + theta * C + theta^2 * D
//             == H + theta * D + (D + theta * C)  (mod p_448)
//
// where rot(H) = D + theta * C is H rotated right by 224 bits. So we
// form S = L + (H + theta * D) + rot(H), which is < 4 * 2^448.
//
// First get rot(H) in [%rdx;%rax;%r10;%r9;%r8;%rdi;%rbx] using SHRD.

        movq    %r14, %rbx
        shrdq   $32, %r15, %rbx
        movq    %r15, %rdi
        shrdq   $32, %rbp, %rdi
        movq    %rbp, %r8
        shrdq   $32, %rcx, %r8
        movq    %rcx, %r9
        shrdq   $32, %r11, %r9
        movq    %r11, %r10
        shrdq   $32, %r12, %r10
        movq    %r12, %rax
        shrdq   $32, %r13, %rax
        movq    %r13, %rdx
        shrdq   $32, %r14, %rdx

// H + theta * D = H + (H with its low 224 bits cleared), in the
// 8 words [%rsi;%rcx;%rbp;%r15;%r14;%r13;%r12;%r11]

        movq    $0xffffffff00000000, %rsi
        andq    %r14, %rsi
        addq    %rsi, %r14
        movl    $0, %esi
        adcq    %r15, %r15
        adcq    %rbp, %rbp
        adcq    %rcx, %rcx
        adcq    %rsi, %rsi

// Add L

        addq    (%rsp), %r11
        adcq    8(%rsp), %r12
        adcq    16(%rsp), %r13
        adcq    24(%rsp), %r14
        adcq    32(%rsp), %r15
        adcq    40(%rsp), %rbp
        adcq    48(%rsp), %rcx
        adcq    $0, %rsi

// Add rot(H)

        addq    %rbx, %r11
        adcq    %rdi, %r12
        adcq    %r8, %r13
        adcq    %r9, %r14
        adcq    %r10, %r15
        adcq    %rax, %rbp
        adcq    %rdx, %rcx
        adcq    $0, %rsi

// Now S = 2^448 * c + [%rcx;%rbp;%r15;%r14;%r13;%r12;%r11] with c = %rsi <= 3.
// Since 2^448 == theta + 1 (mod p_448), add c * (theta + 1) to the low
// 448 bits. If this carries out again, the low 448 bits are now
// < 3 * (theta + 1) < 2^226, so adding (theta + 1) once more affects only
// the low 4 words and cannot carry out. The result is a 7-word value
// congruent to S modulo p_448, but not necessarily reduced. The
// "cmovc" forms 2^32 * CF without changing CF, which is used directly
// for the lowest word.

        movq    %rsi, %rdi
        shlq    $32, %rdi
        xorl    %r8d, %r8d
        movq    $0x100000000, %r9
        addq    %rsi, %r11
        adcq    $0, %r12
        adcq    $0, %r13
        adcq    %rdi, %r14
        adcq    $0, %r15
        adcq    $0, %rbp
        adcq    $0, %rcx
        cmovcq  %r9, %r8
        adcq    $0, %r11
        adcq    $0, %r12
        adcq    $0, %r13
        adcq    %r8, %r14

// Write back the result

        movq     56(%rsp), %rbx
        movq    %r11, (%rbx)
        movq    %r12, 8(%rbx)
        movq    %r13, 16(%rbx)
        movq    %r14, 24(%rbx)
        movq    %r15, 32(%rbx)
        movq    %rbp, 40(%rbx)
        movq    %rcx, 48(%rbx)

        CFI_INC_RSP(168)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lcurve448_x448_alt_sqr_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
