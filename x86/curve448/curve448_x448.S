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

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(curve448_x448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(curve448_x448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(curve448_x448)
        .text
        .balign 32

// Size of individual field elements

#define NUMSIZE 56

// Stable homes for the input result argument during the whole body
// and other variables that are only needed prior to the modular inverse.

#define res QWORD PTR [rsp+11*NUMSIZE]
#define i QWORD PTR [rsp+11*NUMSIZE+8]
#define swap QWORD PTR [rsp+11*NUMSIZE+16]

// Pointer-offset pairs for temporaries on stack with some aliasing.
// The inlined modular inverse uses the first 336 bytes of the frame for
// its own temporaries, so xn, zn and res need to lie beyond that.
// Uppercase syntactic variants make x86_att version simpler to generate.

#define scalar rsp+(0*NUMSIZE)

#define pointx rsp+(1*NUMSIZE)

#define dm rsp+(2*NUMSIZE)

#define zm rsp+(3*NUMSIZE)
#define sm rsp+(3*NUMSIZE)
#define dpro rsp+(3*NUMSIZE)

#define sn rsp+(4*NUMSIZE)

#define dn rsp+(5*NUMSIZE)
#define e rsp+(5*NUMSIZE)

#define dmsn rsp+(6*NUMSIZE)
#define p rsp+(6*NUMSIZE)

#define ZN (7*NUMSIZE)
#define zn rsp+(7*NUMSIZE)

#define xm rsp+(8*NUMSIZE)
#define dnsm rsp+(8*NUMSIZE)
#define spro rsp+(8*NUMSIZE)

#define XN (9*NUMSIZE)
#define xn rsp+(9*NUMSIZE)
#define s rsp+(9*NUMSIZE)

#define d rsp+(10*NUMSIZE)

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
        lea     rdi, [P0];                      \
        lea     rsi, [P1];                      \
        lea     rdx, [P2];                      \
        CFI_CALL(Lcurve448_x448_mul_p448)

#define sqr_p448(P0,P1)                         \
        lea     rdi, [P0];                      \
        lea     rsi, [P1];                      \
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
        xor     eax, eax;                       \
        xor     ecx, ecx;                       \
        mov     rbx, 0x100000000;               \
        mov     r8, [P1];                       \
        add     r8, [P2];                       \
        mov     r9, [P1+8];                     \
        adc     r9, [P2+8];                     \
        mov     r10, [P1+16];                   \
        adc     r10, [P2+16];                   \
        mov     r11, [P1+24];                   \
        adc     r11, [P2+24];                   \
        mov     r12, [P1+32];                   \
        adc     r12, [P2+32];                   \
        mov     r13, [P1+40];                   \
        adc     r13, [P2+40];                   \
        mov     r14, [P1+48];                   \
        adc     r14, [P2+48];                   \
        cmovc   rax, rbx;                       \
        adc     r8, 0;                          \
        adc     r9, 0;                          \
        adc     r10, 0;                         \
        adc     r11, rax;                       \
        adc     r12, 0;                         \
        adc     r13, 0;                         \
        adc     r14, 0;                         \
        cmovc   rcx, rbx;                       \
        adc     r8, 0;                          \
        adc     r9, 0;                          \
        adc     r10, 0;                         \
        adc     r11, rcx;                       \
        mov     [P0], r8;                       \
        mov     [P0+8], r9;                     \
        mov     [P0+16], r10;                   \
        mov     [P0+24], r11;                   \
        mov     [P0+32], r12;                   \
        mov     [P0+40], r13;                   \
        mov     [P0+48], r14

// Weak modular subtraction z := x - y (mod p_448) for any 7-word inputs,
// giving a 7-word but not necessarily reduced result. If the difference
// borrows, subtract (2^224 + 1) to compensate; if that borrows again
// the low four words are big enough to subtract (2^224 + 1) once more
// without any further borrow.

#define sub_p448w(P0,P1,P2)                     \
        xor     eax, eax;                       \
        xor     ecx, ecx;                       \
        mov     rbx, 0x100000000;               \
        mov     r8, [P1];                       \
        sub     r8, [P2];                       \
        mov     r9, [P1+8];                     \
        sbb     r9, [P2+8];                     \
        mov     r10, [P1+16];                   \
        sbb     r10, [P2+16];                   \
        mov     r11, [P1+24];                   \
        sbb     r11, [P2+24];                   \
        mov     r12, [P1+32];                   \
        sbb     r12, [P2+32];                   \
        mov     r13, [P1+40];                   \
        sbb     r13, [P2+40];                   \
        mov     r14, [P1+48];                   \
        sbb     r14, [P2+48];                   \
        cmovc   rax, rbx;                       \
        sbb     r8, 0;                          \
        sbb     r9, 0;                          \
        sbb     r10, 0;                         \
        sbb     r11, rax;                       \
        sbb     r12, 0;                         \
        sbb     r13, 0;                         \
        sbb     r14, 0;                         \
        cmovc   rcx, rbx;                       \
        sbb     r8, 0;                          \
        sbb     r9, 0;                          \
        sbb     r10, 0;                         \
        sbb     r11, rcx;                       \
        mov     [P0], r8;                       \
        mov     [P0+8], r9;                     \
        mov     [P0+16], r10;                   \
        mov     [P0+24], r11;                   \
        mov     [P0+32], r12;                   \
        mov     [P0+40], r13;                   \
        mov     [P0+48], r14

// Combined weak z := c * x + y (mod p_448) for any 7-word x and y and a
// small constant c < 2^32, so that the top word h of c * x + y is < 2^32
// and h * (2^224 + 1) can be added back in as h and h * 2^32, followed
// by the same second fold as for addition.

#define cmadd_p448w(P0,C1,P2,P3)                \
        mov     edx, C1;                        \
        mulx    r9, r8, [P2];                   \
        mulx    r10, rax, [P2+8];               \
        add     r9, rax;                        \
        mulx    r11, rax, [P2+16];              \
        adc     r10, rax;                       \
        mulx    r12, rax, [P2+24];              \
        adc     r11, rax;                       \
        mulx    r13, rax, [P2+32];              \
        adc     r12, rax;                       \
        mulx    r14, rax, [P2+40];              \
        adc     r13, rax;                       \
        mulx    r15, rax, [P2+48];              \
        adc     r14, rax;                       \
        adc     r15, 0;                         \
        add     r8, [P3];                       \
        adc     r9, [P3+8];                     \
        adc     r10, [P3+16];                   \
        adc     r11, [P3+24];                   \
        adc     r12, [P3+32];                   \
        adc     r13, [P3+40];                   \
        adc     r14, [P3+48];                   \
        adc     r15, 0;                         \
        mov     rax, r15;                       \
        shl     rax, 32;                        \
        xor     ecx, ecx;                       \
        mov     rbx, 0x100000000;               \
        add     r8, r15;                        \
        adc     r9, 0;                          \
        adc     r10, 0;                         \
        adc     r11, rax;                       \
        adc     r12, 0;                         \
        adc     r13, 0;                         \
        adc     r14, 0;                         \
        cmovc   rcx, rbx;                       \
        adc     r8, 0;                          \
        adc     r9, 0;                          \
        adc     r10, 0;                         \
        adc     r11, rcx;                       \
        mov     [P0], r8;                       \
        mov     [P0+8], r9;                     \
        mov     [P0+16], r10;                   \
        mov     [P0+24], r11;                   \
        mov     [P0+32], r12;                   \
        mov     [P0+40], r13;                   \
        mov     [P0+48], r14

// Multiplex: z := if NZ then x else y

#define mux_7(P0,P1,P2)                         \
        mov     rax, [P1];                      \
        cmovz   rax, [P2];                      \
        mov     [P0], rax;                      \
        mov     rax, [P1+8];                    \
        cmovz   rax, [P2+8];                    \
        mov     [P0+8], rax;                    \
        mov     rax, [P1+16];                   \
        cmovz   rax, [P2+16];                   \
        mov     [P0+16], rax;                   \
        mov     rax, [P1+24];                   \
        cmovz   rax, [P2+24];                   \
        mov     [P0+24], rax;                   \
        mov     rax, [P1+32];                   \
        cmovz   rax, [P2+32];                   \
        mov     [P0+32], rax;                   \
        mov     rax, [P1+40];                   \
        cmovz   rax, [P2+40];                   \
        mov     [P0+40], rax;                   \
        mov     rax, [P1+48];                   \
        cmovz   rax, [P2+48];                   \
        mov     [P0+48], rax

// mulpadd(high,low,m) adds rdx * m to a register-pair (high,low)
// maintaining consistent double-carrying with adcx and adox,
// using rax and rbx as temporaries.

#define mulpadd(high,low,m)                     \
        mulx    rbx, rax, m;                    \
        adcx    low, rax;                       \
        adox    high, rbx

// mulpade(high,low,m) adds rdx * m to a register-pair (high,low)
// maintaining consistent double-carrying with adcx and adox,
// using rax as a temporary, assuming high created from scratch
// and that rbp has value zero.

#define mulpade(high,low,m)                     \
        mulx    high, rax, m;                   \
        adcx    low, rax;                       \
        adox    high, rbp

S2N_BN_SYMBOL(curve448_x448):
        CFI_START
        _CET_ENDBR

// The Windows version literally calls the standard ABI version.
// This simplifies the proofs since subroutine offsets are fixed.

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
        CFI_CALL(Lcurve448_x448_standard)
        CFI_POP(rsi)
        CFI_POP(rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(curve448_x448)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lcurve448_x448_standard)

Lcurve448_x448_standard:
        CFI_START
#endif

// Save registers, make room for temps, preserve input arguments.

        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(NSPACE)

// Move the output pointer to a stable place

        mov     res, rdi

// Copy the inputs to the local variables with no mangling:
//
//  - The scalar is in principle turned into 1xxx...xxx00 but
//    in the structure below the special handling of these bits is
//    explicit in the main computation; the scalar is just copied.
//
//  - The point x coord is not reduced at all, since in the main loop
//    all values are only weakly reduced, i.e. any 7-word values.

        mov     rax, [rsi]
        mov     [rsp], rax
        mov     rax, [rsi+8]
        mov     [rsp+8], rax
        mov     rax, [rsi+16]
        mov     [rsp+16], rax
        mov     rax, [rsi+24]
        mov     [rsp+24], rax
        mov     rax, [rsi+32]
        mov     [rsp+32], rax
        mov     rax, [rsi+40]
        mov     [rsp+40], rax
        mov     rax, [rsi+48]
        mov     [rsp+48], rax

        mov     r8, [rdx]
        mov     r9, [rdx+8]
        mov     r10, [rdx+16]
        mov     r11, [rdx+24]
        mov     r12, [rdx+32]
        mov     r13, [rdx+40]
        mov     r14, [rdx+48]
        mov     [rsp+56], r8
        mov     [rsp+64], r9
        mov     [rsp+72], r10
        mov     [rsp+80], r11
        mov     [rsp+88], r12
        mov     [rsp+96], r13
        mov     [rsp+104], r14

// Initialize with explicit doubling in order to handle set bit 447.
// Set swap = 1 and (xm,zm) = (x,1) then double as (xn,zn) = 2 * (x,1).
// We use the fact that the point x coordinate is still in registers.
// Since zm = 1 we could do the doubling with an operation count of
// 2 * S + M instead of 2 * S + 2 * M, but it does not seem worth
// the slight complication arising from a different linear combination.

        mov     eax, 1
        mov     swap, rax
        mov     [rsp+168], rax
        mov     [rsp+448], r8
        mov     [rsp+456], r9
        mov     [rsp+464], r10
        mov     [rsp+472], r11
        mov     [rsp+480], r12
        mov     [rsp+488], r13
        mov     [rsp+496], r14
        xor     eax, eax
        mov     [rsp+176], rax
        mov     [rsp+184], rax
        mov     [rsp+192], rax
        mov     [rsp+200], rax
        mov     [rsp+208], rax
        mov     [rsp+216], rax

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

        mov     eax, 446
        mov     i, rax

Lcurve448_x448_scalarloop:

// sm = xm + zm; sn = xn + zn; dm = xm - zm; dn = xn - zn

        sub_p448w(dm,xm,zm)
        add_p448w(sn,xn,zn)
        sub_p448w(dn,xn,zn)
        add_p448w(sm,xm,zm)

// DOUBLING: mux d = xt - zt and s = xt + zt for appropriate choice of (xt,zt)

        mov     rdx, i
        mov     rcx, rdx
        shr     rdx, 6
        mov     rdx, [rsp+8*rdx]
        shr     rdx, cl
        and     rdx, 1
        cmp     rdx, swap
        mov     swap, rdx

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

        mov     rax, i
        sub     rax, 1
        mov     i, rax
        cmp     rax, 2
        jnc     Lcurve448_x448_scalarloop

// Multiplex directly into (xn,zn) then do two pure doubling steps;
// this accounts for the implicit zeroing of the two lowest bits
// of the scalar.

        mov     rdx, swap
        test    rdx, rdx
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

        lea     rdi, [rsp+ZN]
        lea     rsi, [rsp+ZN]

// Inline copy of bignum_inv_p448, identical except for stripping out
// the prologue and epilogue saving and restoring registers and making
// and reclaiming room on the stack. For more details and explanations see
// "x86/curve448/bignum_inv_p448.S". Note that the stack it uses for
// its own temporaries is 336 bytes, so it has no effect on variables
// that are needed in the rest of our computation here: res, xn and zn.

        mov     [rsp+0x140], rdi
        xor     ebp, ebp
        lea     rax, [rbp-0x1]
        mov     [rsp], rax
        mov     [rsp+0x8], rax
        mov     [rsp+0x10], rax
        movabs  rbx, 0xfffffffeffffffff
        mov     [rsp+0x18], rbx
        mov     [rsp+0x20], rax
        mov     [rsp+0x28], rax
        mov     [rsp+0x30], rax
        mov     [rsp+0x38], rbp
        mov     r8, [rsi]
        sub     r8, rax
        mov     r9, [rsi+0x8]
        sbb     r9, rax
        mov     r10, [rsi+0x10]
        sbb     r10, rax
        mov     r11, [rsi+0x18]
        sbb     r11, rbx
        mov     r12, [rsi+0x20]
        sbb     r12, rax
        mov     r13, [rsi+0x28]
        sbb     r13, rax
        mov     r14, [rsi+0x30]
        sbb     r14, rax
        cmovb   r8, [rsi]
        cmovb   r9, [rsi+0x8]
        cmovb   r10, [rsi+0x10]
        cmovb   r11, [rsi+0x18]
        cmovb   r12, [rsi+0x20]
        cmovb   r13, [rsi+0x28]
        cmovb   r14, [rsi+0x30]
        mov     [rsp+0x40], r8
        mov     [rsp+0x48], r9
        mov     [rsp+0x50], r10
        mov     [rsp+0x58], r11
        mov     [rsp+0x60], r12
        mov     [rsp+0x68], r13
        mov     [rsp+0x70], r14
        mov     [rsp+0x78], rbp
        xor     eax, eax
        mov     [rsp+0x80], rax
        mov     [rsp+0x88], rax
        mov     [rsp+0x90], rax
        mov     [rsp+0x98], rax
        mov     [rsp+0xa0], rax
        mov     [rsp+0xa8], rax
        mov     [rsp+0xb0], rax
        mov     ecx, 0x4000000
        mov     [rsp+0xc0], rax
        mov     [rsp+0xc8], rcx
        mov     [rsp+0xd0], rax
        mov     [rsp+0xd8], rax
        mov     [rsp+0xe0], rax
        mov     [rsp+0xe8], rax
        mov     [rsp+0xf0], rax
        mov     QWORD PTR [rsp+0x110], 0x12
        mov     QWORD PTR [rsp+0x118], 0x1
        jmp     Lcurve448_x448_midloop
Lcurve448_x448_inverseloop:
        mov     r9, r8
        sar     r9, 0x3f
        xor     r8, r9
        sub     r8, r9
        mov     r11, r10
        sar     r11, 0x3f
        xor     r10, r11
        sub     r10, r11
        mov     r13, r12
        sar     r13, 0x3f
        xor     r12, r13
        sub     r12, r13
        mov     r15, r14
        sar     r15, 0x3f
        xor     r14, r15
        sub     r14, r15
        mov     rax, r8
        and     rax, r9
        mov     rdi, r10
        and     rdi, r11
        add     rdi, rax
        mov     [rsp+0x100], rdi
        mov     rax, r12
        and     rax, r13
        mov     rsi, r14
        and     rsi, r15
        add     rsi, rax
        mov     [rsp+0x108], rsi
        xor     ebx, ebx
        mov     rax, [rsp]
        xor     rax, r9
        mul     r8
        add     rdi, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x40]
        xor     rax, r11
        mul     r10
        add     rdi, rax
        adc     rbx, rdx
        xor     ebp, ebp
        mov     rax, [rsp]
        xor     rax, r13
        mul     r12
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0x40]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        xor     ecx, ecx
        mov     rax, [rsp+0x8]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x48]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        shrd    rdi, rbx, 0x3b
        mov     [rsp], rdi
        xor     edi, edi
        mov     rax, [rsp+0x8]
        xor     rax, r13
        mul     r12
        add     rbp, rax
        adc     rdi, rdx
        mov     rax, [rsp+0x48]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rdi, rdx
        shrd    rsi, rbp, 0x3b
        mov     [rsp+0x40], rsi
        xor     esi, esi
        mov     rax, [rsp+0x10]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rsi, rdx
        mov     rax, [rsp+0x50]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rsi, rdx
        shrd    rbx, rcx, 0x3b
        mov     [rsp+0x8], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x10]
        xor     rax, r13
        mul     r12
        add     rdi, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x50]
        xor     rax, r15
        mul     r14
        add     rdi, rax
        adc     rbx, rdx
        shrd    rbp, rdi, 0x3b
        mov     [rsp+0x48], rbp
        xor     ebp, ebp
        mov     rax, [rsp+0x18]
        xor     rax, r9
        mul     r8
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0x58]
        xor     rax, r11
        mul     r10
        add     rsi, rax
        adc     rbp, rdx
        shrd    rcx, rsi, 0x3b
        mov     [rsp+0x10], rcx
        xor     ecx, ecx
        mov     rax, [rsp+0x18]
        xor     rax, r13
        mul     r12
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x58]
        xor     rax, r15
        mul     r14
        add     rbx, rax
        adc     rcx, rdx
        shrd    rdi, rbx, 0x3b
        mov     [rsp+0x50], rdi
        xor     edi, edi
        mov     rax, [rsp+0x20]
        xor     rax, r9
        mul     r8
        add     rbp, rax
        adc     rdi, rdx
        mov     rax, [rsp+0x60]
        xor     rax, r11
        mul     r10
        add     rbp, rax
        adc     rdi, rdx
        shrd    rsi, rbp, 0x3b
        mov     [rsp+0x18], rsi
        xor     esi, esi
        mov     rax, [rsp+0x20]
        xor     rax, r13
        mul     r12
        add     rcx, rax
        adc     rsi, rdx
        mov     rax, [rsp+0x60]
        xor     rax, r15
        mul     r14
        add     rcx, rax
        adc     rsi, rdx
        shrd    rbx, rcx, 0x3b
        mov     [rsp+0x58], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x28]
        xor     rax, r9
        mul     r8
        add     rdi, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x68]
        xor     rax, r11
        mul     r10
        add     rdi, rax
        adc     rbx, rdx
        shrd    rbp, rdi, 0x3b
        mov     [rsp+0x20], rbp
        xor     ebp, ebp
        mov     rax, [rsp+0x28]
        xor     rax, r13
        mul     r12
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0x68]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        shrd    rcx, rsi, 0x3b
        mov     [rsp+0x60], rcx
        mov     rax, [rsp+0x30]
        xor     rax, r9
        mov     rcx, [rsp+0x38]
        xor     rcx, r9
        and     rcx, r8
        neg     rcx
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x70]
        xor     rax, r11
        mov     rdx, [rsp+0x78]
        xor     rdx, r11
        and     rdx, r10
        sub     rcx, rdx
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        shrd    rdi, rbx, 0x3b
        mov     [rsp+0x28], rdi
        shrd    rbx, rcx, 0x3b
        sar     rcx, 0x3b
        mov     rax, [rsp+0x30]
        mov     [rsp+0x30], rbx
        mov     rbx, [rsp+0x38]
        mov     [rsp+0x38], rcx
        xor     rax, r13
        xor     rbx, r13
        and     rbx, r12
        neg     rbx
        mul     r12
        add     rbp, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x70]
        xor     rax, r15
        mov     rdx, [rsp+0x78]
        xor     rdx, r15
        and     rdx, r14
        sub     rbx, rdx
        mul     r14
        add     rbp, rax
        adc     rbx, rdx
        shrd    rsi, rbp, 0x3b
        mov     [rsp+0x68], rsi
        shrd    rbp, rbx, 0x3b
        mov     [rsp+0x70], rbp
        sar     rbx, 0x3b
        mov     [rsp+0x78], rbx
        mov     rbx, [rsp+0x100]
        mov     rbp, [rsp+0x108]
        xor     ecx, ecx
        mov     rax, [rsp+0x80]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xc0]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        xor     esi, esi
        mov     rax, [rsp+0x80]
        xor     rax, r13
        mul     r12
        mov     [rsp+0x80], rbx
        add     rbp, rax
        adc     rsi, rdx
        mov     rax, [rsp+0xc0]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rsi, rdx
        mov     [rsp+0xc0], rbp
        xor     ebx, ebx
        mov     rax, [rsp+0x88]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0xc8]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rbx, rdx
        xor     ebp, ebp
        mov     rax, [rsp+0x88]
        xor     rax, r13
        mul     r12
        mov     [rsp+0x88], rcx
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0xc8]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        mov     [rsp+0xc8], rsi
        xor     ecx, ecx
        mov     rax, [rsp+0x90]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xd0]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        xor     esi, esi
        mov     rax, [rsp+0x90]
        xor     rax, r13
        mul     r12
        mov     [rsp+0x90], rbx
        add     rbp, rax
        adc     rsi, rdx
        mov     rax, [rsp+0xd0]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rsi, rdx
        mov     [rsp+0xd0], rbp
        xor     ebx, ebx
        mov     rax, [rsp+0x98]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0xd8]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rbx, rdx
        xor     ebp, ebp
        mov     rax, [rsp+0x98]
        xor     rax, r13
        mul     r12
        mov     [rsp+0x98], rcx
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0xd8]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        mov     [rsp+0xd8], rsi
        xor     ecx, ecx
        mov     rax, [rsp+0xa0]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xe0]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        xor     esi, esi
        mov     rax, [rsp+0xa0]
        xor     rax, r13
        mul     r12
        mov     [rsp+0xa0], rbx
        add     rbp, rax
        adc     rsi, rdx
        mov     rax, [rsp+0xe0]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rsi, rdx
        mov     [rsp+0xe0], rbp
        xor     ebx, ebx
        mov     rax, [rsp+0xa8]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0xe8]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rbx, rdx
        xor     ebp, ebp
        mov     rax, [rsp+0xa8]
        xor     rax, r13
        mul     r12
        mov     [rsp+0xa8], rcx
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0xe8]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        mov     [rsp+0xe8], rsi
        mov     rax, [rsp+0xb0]
        xor     rax, r9
        mov     rcx, r9
        and     rcx, r8
        neg     rcx
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xf0]
        xor     rax, r11
        mov     rdx, r11
        and     rdx, r10
        sub     rcx, rdx
        mul     r10
        add     rbx, rax
        adc     rdx, rcx
        mov     rax, [rsp+0xb0]
        mov     [rsp+0xb0], rbx
        mov     [rsp+0xb8], rdx
        xor     rax, r13
        mov     rbx, r13
        and     rbx, r12
        neg     rbx
        mul     r12
        add     rbp, rax
        adc     rbx, rdx
        mov     rax, [rsp+0xf0]
        xor     rax, r15
        mov     rdx, r15
        and     rdx, r14
        sub     rbx, rdx
        mul     r14
        add     rbp, rax
        adc     rdx, rbx
        mov     [rsp+0xf0], rbp
        mov     [rsp+0xf8], rdx
        mov     r8, [rsp+0x88]
        mov     r9, [rsp+0x90]
        mov     r10, [rsp+0x98]
        mov     r11, [rsp+0xa0]
        mov     r12, [rsp+0xa8]
        mov     r13, [rsp+0xb0]
        mov     r14, [rsp+0xb8]
        mov     rcx, r14
        sar     rcx, 0x3f
        mov     rbx, [rsp+0x80]
        mov     rax, rbx
        shl     rax, 0x20
        mov     rdx, rbx
        shr     rdx, 0x20
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rcx, 0x0
        add     r14, rbx
        adc     rcx, 0x0
        mov     rdx, rcx
        sar     rdx, 0x3f
        mov     rax, rcx
        shl     rax, 0x20
        add     rax, rdx
        add     r8, rcx
        mov     [rsp+0x80], r8
        adc     r9, rdx
        mov     [rsp+0x88], r9
        adc     r10, rdx
        mov     [rsp+0x90], r10
        adc     r11, rax
        mov     [rsp+0x98], r11
        adc     r12, rdx
        mov     [rsp+0xa0], r12
        adc     r13, rdx
        mov     [rsp+0xa8], r13
        adc     r14, rdx
        mov     [rsp+0xb0], r14
        mov     r8, [rsp+0xc8]
        mov     r9, [rsp+0xd0]
        mov     r10, [rsp+0xd8]
        mov     r11, [rsp+0xe0]
        mov     r12, [rsp+0xe8]
        mov     r13, [rsp+0xf0]
        mov     r14, [rsp+0xf8]
        mov     rcx, r14
        sar     rcx, 0x3f
        mov     rbx, [rsp+0xc0]
        mov     rax, rbx
        shl     rax, 0x20
        mov     rdx, rbx
        shr     rdx, 0x20
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rcx, 0x0
        add     r14, rbx
        adc     rcx, 0x0
        mov     rdx, rcx
        sar     rdx, 0x3f
        mov     rax, rcx
        shl     rax, 0x20
        add     rax, rdx
        add     r8, rcx
        mov     [rsp+0xc0], r8
        adc     r9, rdx
        mov     [rsp+0xc8], r9
        adc     r10, rdx
        mov     [rsp+0xd0], r10
        adc     r11, rax
        mov     [rsp+0xd8], r11
        adc     r12, rdx
        mov     [rsp+0xe0], r12
        adc     r13, rdx
        mov     [rsp+0xe8], r13
        adc     r14, rdx
        mov     [rsp+0xf0], r14
Lcurve448_x448_midloop:
        mov     rsi, [rsp+0x118]
        mov     r12, [rsp]
        mov     r13, [rsp+0x40]
        sar     rsi, 1
        mov     r8, r12
        and     r8, 0x1ffff
        shl     r8, 6
        movabs  rax, 0x40000000000
        add     r8, rax
        mov     r9, r13
        and     r9, 0x1ffff
        shl     r9, 7
        movabs  rax, 0x4000000000000000
        add     r9, rax
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        movabs  rbx, 0x80000000000
        add     rbx, r8
        sar     rbx, 44
        movabs  r9, 0x100000000000
        add     r9, r10
        sar     r9, 45
        mov     eax, 0x1000000
        add     rax, r8
        shl     rax, 20
        sar     rax, 45
        mov     ebp, 0x2000000
        add     rbp, r10
        shl     rbp, 19
        sar     rbp, 45
        mov     rcx, r12
        imul    rcx, rax
        mov     rdx, r13
        imul    rdx, rbx
        add     rcx, rdx
        imul    r12, rbp
        imul    r13, r9
        add     r13, r12
        sar     r13, 17
        mov     r12, rcx
        sar     r12, 17
        neg     rax
        neg     rbx
        neg     rbp
        neg     r9
        mov     [rsp+0x120], rax
        mov     [rsp+0x128], rbx
        mov     [rsp+0x130], rbp
        mov     [rsp+0x138], r9
        mov     r8, r12
        and     r8, 0x1ffff
        shl     r8, 6
        movabs  rax, 0x40000000000
        add     r8, rax
        mov     r10, r13
        and     r10, 0x1ffff
        shl     r10, 7
        movabs  rax, 0x4000000000000000
        add     r10, rax
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        movabs  rbx, 0x80000000000
        add     rbx, r8
        sar     rbx, 44
        movabs  r10, 0x100000000000
        add     r10, r9
        sar     r10, 45
        mov     eax, 0x1000000
        add     rax, r8
        shl     rax, 20
        sar     rax, 45
        mov     ebp, 0x2000000
        add     rbp, r9
        shl     rbp, 19
        sar     rbp, 45
        mov     rcx, r12
        imul    rcx, rax
        mov     rdx, r13
        imul    rdx, rbx
        add     rcx, rdx
        imul    r12, rbp
        imul    r13, r10
        add     r13, r12
        sar     r13, 17
        mov     r12, rcx
        sar     r12, 17
        mov     rcx, [rsp+0x120]
        imul    rcx, rax
        mov     rdx, [rsp+0x130]
        imul    rdx, rbx
        add     rcx, rdx
        imul    rax, [rsp+0x128]
        imul    rbx, [rsp+0x138]
        add     rax, rbx
        mov     rbx, [rsp+0x120]
        imul    rbx, rbp
        mov     rdx, [rsp+0x130]
        imul    rdx, r10
        add     rbx, rdx
        imul    rbp, [rsp+0x128]
        imul    r10, [rsp+0x138]
        add     rbp, r10
        mov     [rsp+0x120], rcx
        mov     [rsp+0x128], rax
        mov     [rsp+0x130], rbx
        mov     [rsp+0x138], rbp
        mov     r8, r12
        and     r8, 0x1ffff
        shl     r8, 6
        movabs  rax, 0x40000000000
        add     r8, rax
        mov     r9, r13
        and     r9, 0x1ffff
        shl     r9, 7
        movabs  rax, 0x4000000000000000
        add     r9, rax
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        movabs  rbx, 0x80000000000
        add     rbx, r8
        sar     rbx, 44
        movabs  r9, 0x100000000000
        add     r9, r10
        sar     r9, 45
        mov     eax, 0x1000000
        add     rax, r8
        shl     rax, 20
        sar     rax, 45
        mov     ebp, 0x2000000
        add     rbp, r10
        shl     rbp, 19
        sar     rbp, 45
        mov     rcx, r12
        imul    rcx, rax
        mov     rdx, r13
        imul    rdx, rbx
        add     rcx, rdx
        imul    r12, rbp
        imul    r13, r9
        add     r13, r12
        sar     r13, 17
        mov     r12, rcx
        sar     r12, 17
        mov     rcx, [rsp+0x120]
        imul    rcx, rax
        mov     rdx, [rsp+0x130]
        imul    rdx, rbx
        add     rcx, rdx
        imul    rax, [rsp+0x128]
        imul    rbx, [rsp+0x138]
        add     rax, rbx
        mov     rbx, [rsp+0x120]
        imul    rbx, rbp
        mov     rdx, [rsp+0x130]
        imul    rdx, r9
        add     rbx, rdx
        imul    rbp, [rsp+0x128]
        imul    r9, [rsp+0x138]
        add     rbp, r9
        mov     [rsp+0x120], rcx
        mov     [rsp+0x128], rax
        mov     [rsp+0x130], rbx
        mov     [rsp+0x138], rbp
        mov     r8, r12
        and     r8, 0xff
        shl     r8, 6
        mov     eax, 0x1000000
        add     r8, rax
        mov     r10, r13
        and     r10, 0xff
        shl     r10, 7
        movabs  rax, 0x800000000
        add     r10, rax
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     rdx, r11
        sar     rdx, 63
        mov     r9, r10
        lea     rsi, [r11+1]
        bzhi    rcx, r8, r10
        neg     r11
        sar     r9, 1
        cmp     rdx, rcx
        cmovc   rsi, r11
        cmovc   r8, r9
        xor     rcx, rdx
        sub     r9, rcx
        mov     rdx, rsi
        sar     rdx, 63
        mov     r10, r9
        lea     r11, [rsi+1]
        bzhi    rcx, r8, r9
        neg     rsi
        sar     r10, 1
        cmp     rdx, rcx
        cmovc   r11, rsi
        cmovc   r8, r10
        xor     rcx, rdx
        sub     r10, rcx
        mov     ebx, 0x2000000
        add     rbx, r8
        sar     rbx, 26
        mov     r9d, 0x4000000
        add     r9, r10
        sar     r9, 27
        mov     eax, 0x8000
        add     rax, r8
        shl     rax, 38
        sar     rax, 54
        mov     ebp, 0x10000
        add     rbp, r10
        shl     rbp, 37
        sar     rbp, 54
        mov     rcx, [rsp+0x120]
        imul    rcx, rax
        mov     rdx, [rsp+0x130]
        imul    rdx, rbx
        add     rcx, rdx
        imul    rax, [rsp+0x128]
        imul    rbx, [rsp+0x138]
        add     rax, rbx
        mov     rbx, [rsp+0x120]
        imul    rbx, rbp
        mov     rdx, [rsp+0x130]
        imul    rdx, r9
        add     rbx, rdx
        imul    rbp, [rsp+0x128]
        imul    r9, [rsp+0x138]
        add     rbp, r9
        lea     rsi, [r11+r11+1]
        mov     r8, rcx
        mov     r10, rax
        mov     r12, rbx
        mov     r14, rbp
        mov     [rsp+0x118], rsi
        dec     QWORD PTR [rsp+0x110]
        jne     Lcurve448_x448_inverseloop
        mov     rax, [rsp]
        mov     rcx, [rsp+0x40]
        imul    rax, r8
        imul    rcx, r10
        add     rax, rcx
        sar     rax, 0x3f
        mov     r9, r8
        sar     r9, 0x3f
        xor     r8, r9
        sub     r8, r9
        xor     r9, rax
        mov     r11, r10
        sar     r11, 0x3f
        xor     r10, r11
        sub     r10, r11
        xor     r11, rax
        mov     r13, r12
        sar     r13, 0x3f
        xor     r12, r13
        sub     r12, r13
        xor     r13, rax
        mov     r15, r14
        sar     r15, 0x3f
        xor     r14, r15
        sub     r14, r15
        xor     r15, rax
        mov     rax, r8
        and     rax, r9
        mov     r12, r10
        and     r12, r11
        add     r12, rax
        xor     r13d, r13d
        mov     rax, [rsp+0x80]
        xor     rax, r9
        mul     r8
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0xc0]
        xor     rax, r11
        mul     r10
        add     r12, rax
        mov     [rsp+0x80], r12
        adc     r13, rdx
        xor     r14d, r14d
        mov     rax, [rsp+0x88]
        xor     rax, r9
        mul     r8
        add     r13, rax
        adc     r14, rdx
        mov     rax, [rsp+0xc8]
        xor     rax, r11
        mul     r10
        add     r13, rax
        mov     [rsp+0x88], r13
        adc     r14, rdx
        xor     r15d, r15d
        mov     rax, [rsp+0x90]
        xor     rax, r9
        mul     r8
        add     r14, rax
        adc     r15, rdx
        mov     rax, [rsp+0xd0]
        xor     rax, r11
        mul     r10
        add     r14, rax
        mov     [rsp+0x90], r14
        adc     r15, rdx
        xor     r14d, r14d
        mov     rax, [rsp+0x98]
        xor     rax, r9
        mul     r8
        add     r15, rax
        adc     r14, rdx
        mov     rax, [rsp+0xd8]
        xor     rax, r11
        mul     r10
        add     r15, rax
        mov     [rsp+0x98], r15
        adc     r14, rdx
        xor     r15d, r15d
        mov     rax, [rsp+0xa0]
        xor     rax, r9
        mul     r8
        add     r14, rax
        adc     r15, rdx
        mov     rax, [rsp+0xe0]
        xor     rax, r11
        mul     r10
        add     r14, rax
        mov     [rsp+0xa0], r14
        adc     r15, rdx
        xor     r14d, r14d
        mov     rax, [rsp+0xa8]
        xor     rax, r9
        mul     r8
        add     r15, rax
        adc     r14, rdx
        mov     rax, [rsp+0xe8]
        xor     rax, r11
        mul     r10
        add     r15, rax
        mov     [rsp+0xa8], r15
        adc     r14, rdx
        mov     rax, [rsp+0xb0]
        xor     rax, r9
        and     r9, r8
        neg     r9
        mul     r8
        add     r14, rax
        adc     r9, rdx
        mov     rax, [rsp+0xf0]
        xor     rax, r11
        mov     rdx, r11
        and     rdx, r10
        sub     r9, rdx
        mul     r10
        add     r14, rax
        mov     [rsp+0xb0], r14
        adc     r9, rdx
        mov     [rsp+0xb8], r9
        mov     r8, [rsp+0x88]
        mov     r9, [rsp+0x90]
        mov     r10, [rsp+0x98]
        mov     r11, [rsp+0xa0]
        mov     r12, [rsp+0xa8]
        mov     r13, [rsp+0xb0]
        mov     r14, [rsp+0xb8]
        mov     rcx, r14
        sar     rcx, 0x3f
        mov     rbx, [rsp+0x80]
        mov     rax, rbx
        shl     rax, 0x20
        mov     rdx, rbx
        shr     rdx, 0x20
        sub     r10, rax
        sbb     r11, rdx
        sbb     r12, 0x0
        sbb     r13, 0x0
        sbb     r14, 0x0
        sbb     rcx, 0x0
        add     r14, rbx
        adc     rcx, 0x0
        mov     rdx, rcx
        sar     rdx, 0x3f
        mov     rax, rcx
        shl     rax, 0x20
        add     rax, rdx
        add     r8, rcx
        mov     [rsp+0x80], r8
        adc     r9, rdx
        mov     [rsp+0x88], r9
        adc     r10, rdx
        mov     [rsp+0x90], r10
        adc     r11, rax
        mov     [rsp+0x98], r11
        adc     r12, rdx
        mov     [rsp+0xa0], r12
        adc     r13, rdx
        mov     [rsp+0xa8], r13
        adc     r14, rdx
        mov     [rsp+0xb0], r14
        xor     ebp, ebp
        lea     rax, [rbp-0x1]
        movabs  rbx, 0xfffffffeffffffff
        mov     r8, [rsp+0x80]
        sub     r8, rax
        mov     r9, [rsp+0x88]
        sbb     r9, rax
        mov     r10, [rsp+0x90]
        sbb     r10, rax
        mov     r11, [rsp+0x98]
        sbb     r11, rbx
        mov     r12, [rsp+0xa0]
        sbb     r12, rax
        mov     r13, [rsp+0xa8]
        sbb     r13, rax
        mov     r14, [rsp+0xb0]
        sbb     r14, rax
        cmovb   r8, [rsp+0x80]
        cmovb   r9, [rsp+0x88]
        cmovb   r10, [rsp+0x90]
        cmovb   r11, [rsp+0x98]
        cmovb   r12, [rsp+0xa0]
        cmovb   r13, [rsp+0xa8]
        cmovb   r14, [rsp+0xb0]
        mov     rdi, [rsp+0x140]
        mov     [rdi], r8
        mov     [rdi+0x8], r9
        mov     [rdi+0x10], r10
        mov     [rdi+0x18], r11
        mov     [rdi+0x20], r12
        mov     [rdi+0x28], r13
        mov     [rdi+0x30], r14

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

        mov     rdx, 0x100000000
        mov     r8, [rsp+XN]
        add     r8, 1
        mov     r9, [rsp+XN+8]
        adc     r9, 0
        mov     r10, [rsp+XN+16]
        adc     r10, 0
        mov     r11, [rsp+XN+24]
        adc     r11, rdx
        mov     r12, [rsp+XN+32]
        adc     r12, 0
        mov     r13, [rsp+XN+40]
        adc     r13, 0
        mov     r14, [rsp+XN+48]
        adc     r14, 0
        cmc
        sbb     rdx, rdx
        shl     rdx, 32
        neg     rdx
        sbb     r8, 0
        sbb     r9, 0
        sbb     r10, 0
        sbb     r11, rdx
        sbb     r12, 0
        sbb     r13, 0
        sbb     r14, 0

        mov     rdi, res
        mov     [rdi], r8
        mov     [rdi+8], r9
        mov     [rdi+16], r10
        mov     [rdi+24], r11
        mov     [rdi+32], r12
        mov     [rdi+40], r13
        mov     [rdi+48], r14

// Restore stack and registers

        CFI_INC_RSP(NSPACE)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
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
        mov     QWORD PTR [rsp+56], rdi

// Copy y into a safe register to start with

        mov     rcx, rdx

// A 7x7 schoolbook product by rows with MULX, the low half going to the
// stack in rsp[0..6] and the high half staying in the rotating register
// window r8,...,r15. The first row is a plain add-with-carry chain.

        xor     ebp, ebp
        mov     rdx, [rcx]
        mulx    r9, r8, [rsi]
        mov     [rsp], r8
        mulx    r10, rbx, [rsi+8]
        add     r9, rbx
        mulx    r11, rbx, [rsi+16]
        adc     r10, rbx
        mulx    r12, rbx, [rsi+24]
        adc     r11, rbx
        mulx    r13, rbx, [rsi+32]
        adc     r12, rbx
        mulx    r14, rbx, [rsi+40]
        adc     r13, rbx
        mulx    r15, rbx, [rsi+48]
        adc     r14, rbx
        adc     r15, rbp

// Row 1

        xor     ebp, ebp
        mov     rdx, [rcx+8]
        mulpadd(r10,r9,[rsi])
        mov     [rsp+8], r9
        mulpadd(r11,r10,[rsi+8])
        mulpadd(r12,r11,[rsi+16])
        mulpadd(r13,r12,[rsi+24])
        mulpadd(r14,r13,[rsi+32])
        mulpadd(r15,r14,[rsi+40])
        mulpade(r8,r15,[rsi+48])
        adc     r8, rbp

// Row 2

        xor     ebp, ebp
        mov     rdx, [rcx+16]
        mulpadd(r11,r10,[rsi])
        mov     [rsp+16], r10
        mulpadd(r12,r11,[rsi+8])
        mulpadd(r13,r12,[rsi+16])
        mulpadd(r14,r13,[rsi+24])
        mulpadd(r15,r14,[rsi+32])
        mulpadd(r8,r15,[rsi+40])
        mulpade(r9,r8,[rsi+48])
        adc     r9, rbp

// Row 3

        xor     ebp, ebp
        mov     rdx, [rcx+24]
        mulpadd(r12,r11,[rsi])
        mov     [rsp+24], r11
        mulpadd(r13,r12,[rsi+8])
        mulpadd(r14,r13,[rsi+16])
        mulpadd(r15,r14,[rsi+24])
        mulpadd(r8,r15,[rsi+32])
        mulpadd(r9,r8,[rsi+40])
        mulpade(r10,r9,[rsi+48])
        adc     r10, rbp

// Row 4

        xor     ebp, ebp
        mov     rdx, [rcx+32]
        mulpadd(r13,r12,[rsi])
        mov     [rsp+32], r12
        mulpadd(r14,r13,[rsi+8])
        mulpadd(r15,r14,[rsi+16])
        mulpadd(r8,r15,[rsi+24])
        mulpadd(r9,r8,[rsi+32])
        mulpadd(r10,r9,[rsi+40])
        mulpade(r11,r10,[rsi+48])
        adc     r11, rbp

// Row 5

        xor     ebp, ebp
        mov     rdx, [rcx+40]
        mulpadd(r14,r13,[rsi])
        mov     [rsp+40], r13
        mulpadd(r15,r14,[rsi+8])
        mulpadd(r8,r15,[rsi+16])
        mulpadd(r9,r8,[rsi+24])
        mulpadd(r10,r9,[rsi+32])
        mulpadd(r11,r10,[rsi+40])
        mulpade(r12,r11,[rsi+48])
        adc     r12, rbp

// Row 6

        xor     ebp, ebp
        mov     rdx, [rcx+48]
        mulpadd(r15,r14,[rsi])
        mov     [rsp+48], r14
        mulpadd(r8,r15,[rsi+8])
        mulpadd(r9,r8,[rsi+16])
        mulpadd(r10,r9,[rsi+24])
        mulpadd(r11,r10,[rsi+32])
        mulpadd(r12,r11,[rsi+40])
        mulpade(r13,r12,[rsi+48])
        adc     r13, rbp

// Now the product is 2^448 * H + L with the low half L in rsp[0..6] and
// the high half H = [r13;r12;r11;r10;r9;r8;r15]. Write theta = 2^224, so
// that 2^448 == theta + 1 (mod p_448), and H = C + theta * D where C and
// D are both < 2^224. Then since theta^2 == theta + 1 (mod p_448),
//
//   2^448 * H == H + theta * C + theta^2 * D
//             == H + theta * D + (D + theta * C)  (mod p_448)
//
// where rot(H) = D + theta * C is H rotated right by 224 bits. So we
// form S = L + (H + theta * D) + rot(H), which is < 4 * 2^448.
//
// First get rot(H) in [rdi;rsi;rdx;rcx;rbx;rax;r14] using SHRD.

        mov     r14, r10
        shrd    r14, r11, 32
        mov     rax, r11
        shrd    rax, r12, 32
        mov     rbx, r12
        shrd    rbx, r13, 32
        mov     rcx, r13
        shrd    rcx, r15, 32
        mov     rdx, r15
        shrd    rdx, r8, 32
        mov     rsi, r8
        shrd    rsi, r9, 32
        mov     rdi, r9
        shrd    rdi, r10, 32

// H + theta * D = H + (H with its low 224 bits cleared), in the
// 8 words [rbp;r13;r12;r11;r10;r9;r8;r15]

        mov     rbp, 0xffffffff00000000
        and     rbp, r10
        add     r10, rbp
        mov     ebp, 0
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     rbp, rbp

// Add L

        add     r15, [rsp]
        adc     r8, [rsp+8]
        adc     r9, [rsp+16]
        adc     r10, [rsp+24]
        adc     r11, [rsp+32]
        adc     r12, [rsp+40]
        adc     r13, [rsp+48]
        adc     rbp, 0

// Add rot(H)

        add     r15, r14
        adc     r8, rax
        adc     r9, rbx
        adc     r10, rcx
        adc     r11, rdx
        adc     r12, rsi
        adc     r13, rdi
        adc     rbp, 0

// Now S = 2^448 * c + [r13;r12;r11;r10;r9;r8;r15] with c = rbp <= 3.
// Since 2^448 == theta + 1 (mod p_448), add c * (theta + 1) to the low
// 448 bits. If this carries out again, the low 448 bits are now
// < 3 * (theta + 1) < 2^226, so adding (theta + 1) once more affects only
// the low 4 words and cannot carry out. The result is a 7-word value
// congruent to S modulo p_448, but not necessarily reduced. The
// "cmovc" forms 2^32 * CF without changing CF, which is used directly
// for the lowest word.

        mov     rax, rbp
        shl     rax, 32
        xor     ebx, ebx
        mov     rcx, 0x100000000
        add     r15, rbp
        adc     r8, 0
        adc     r9, 0
        adc     r10, rax
        adc     r11, 0
        adc     r12, 0
        adc     r13, 0
        cmovc   rbx, rcx
        adc     r15, 0
        adc     r8, 0
        adc     r9, 0
        adc     r10, rbx

// Write back the result

        mov     rdi, QWORD PTR [rsp+56]
        mov     [rdi], r15
        mov     [rdi+8], r8
        mov     [rdi+16], r9
        mov     [rdi+24], r10
        mov     [rdi+32], r11
        mov     [rdi+40], r12
        mov     [rdi+48], r13

        CFI_INC_RSP(64)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lcurve448_x448_mul_p448)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lcurve448_x448_sqr_p448)

Lcurve448_x448_sqr_p448:
        CFI_START
        CFI_DEC_RSP(64)
        mov     QWORD PTR [rsp+56], rdi

// The cross products x[i] * x[j] with i < j in three chains of seven
// products each, switching the multiplier mid-chain to keep them aligned,
// in the rotating register window r8,...,r15, with the finished low
// positions going to the stack in rsp[1..6]. The first chain is
// x[0] * x[1..6] + x[3] * x[4], a single ADCX carry chain.

        xor     ebp, ebp
        mov     rdx, [rsi]
        mulx    rax, r9, [rsi+8]
        mulx    rbx, r10, [rsi+16]
        adcx    r10, rax
        mulx    rax, r11, [rsi+24]
        adcx    r11, rbx
        mulx    rbx, r12, [rsi+32]
        adcx    r12, rax
        mulx    rax, r13, [rsi+40]
        adcx    r13, rbx
        mulx    rbx, r14, [rsi+48]
        adcx    r14, rax
        mov     rdx, [rsi+24]
        mulx    r8, r15, [rsi+32]
        adcx    r15, rbx
        adcx    r8, rbp
        mov     [rsp+8], r9
        mov     [rsp+16], r10

// Second chain: x[1] * x[2..6] + x[5] * x[3..4]

        xor     ebp, ebp
        mov     rdx, [rsi+8]
        mulpadd(r12,r11,[rsi+16])
        mov     [rsp+24], r11
        mulpadd(r13,r12,[rsi+24])
        mov     [rsp+32], r12
        mulpadd(r14,r13,[rsi+32])
        mulpadd(r15,r14,[rsi+40])
        mulpadd(r8,r15,[rsi+48])
        mov     rdx, [rsi+40]
        mulpade(r9,r8,[rsi+24])
        mulpade(r10,r9,[rsi+32])
        adcx    r10, rbp

// Third chain: x[2] * x[3..6] + x[6] * x[3..5]

        xor     ebp, ebp
        mov     rdx, [rsi+16]
        mulpadd(r14,r13,[rsi+24])
        mov     [rsp+40], r13
        mulpadd(r15,r14,[rsi+32])
        mov     [rsp+48], r14
        mulpadd(r8,r15,[rsi+40])
        mulpadd(r9,r8,[rsi+48])
        mov     rdx, [rsi+48]
        mulpadd(r10,r9,[rsi+24])
        mulpade(r11,r10,[rsi+32])
        mulpade(r12,r11,[rsi+40])
        adcx    r12, rbp

// Double the cross products (ADCX chain) and add the squares (ADOX chain)

        xor     ebp, ebp
        mov     rdx, [rsi]
        mulx    rcx, rax, rdx
        mov     [rsp], rax
        mov     rax, [rsp+8]
        adcx    rax, rax
        adox    rax, rcx
        mov     [rsp+8], rax

        mov     rdx, [rsi+8]
        mulx    rcx, rdx, rdx
        mov     rax, [rsp+16]
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+16], rax
        mov     rax, [rsp+24]
        adcx    rax, rax
        adox    rax, rcx
        mov     [rsp+24], rax

        mov     rdx, [rsi+16]
        mulx    rcx, rdx, rdx
        mov     rax, [rsp+32]
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+32], rax
        mov     rax, [rsp+40]
        adcx    rax, rax
        adox    rax, rcx
        mov     [rsp+40], rax

        mov     rdx, [rsi+24]
        mulx    rcx, rdx, rdx
        mov     rax, [rsp+48]
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+48], rax
        adcx    r15, r15
        adox    r15, rcx

        mov     rdx, [rsi+32]
        mulx    rcx, rdx, rdx
        adcx    r8, r8
        adox    r8, rdx
        adcx    r9, r9
        adox    r9, rcx

        mov     rdx, [rsi+40]
        mulx    rcx, rdx, rdx
        adcx    r10, r10
        adox    r10, rdx
        adcx    r11, r11
        adox    r11, rcx

        mov     rdx, [rsi+48]
        mulx    r13, rdx, rdx
        adcx    r12, r12
        adox    r12, rdx
        adcx    r13, rbp
        adox    r13, rbp

// Now the square is 2^448 * H + L with the low half L in rsp[0..6] and
// the high half H = [r13;r12;r11;r10;r9;r8;r15]. Write theta = 2^224, so
// that 2^448 == theta + 1 (mod p_448), and H = C + theta * D where C and
// D are both < 2^224. Then since theta^2 == theta + 1 (mod p_448),
//
//   2^448 * H == H + theta * C + theta^2 * D
//             == H + theta * D + (D + theta * C)  (mod p_448)
//
// where rot(H) = D + theta * C is H rotated right by 224 bits. So we
// form S = L + (H + theta * D) + rot(H), which is < 4 * 2^448.
//
// First get rot(H) in [rdi;rsi;rdx;rcx;rbx;rax;r14] using SHRD.

        mov     r14, r10
        shrd    r14, r11, 32
        mov     rax, r11
        shrd    rax, r12, 32
        mov     rbx, r12
        shrd    rbx, r13, 32
        mov     rcx, r13
        shrd    rcx, r15, 32
        mov     rdx, r15
        shrd    rdx, r8, 32
        mov     rsi, r8
        shrd    rsi, r9, 32
        mov     rdi, r9
        shrd    rdi, r10, 32

// H + theta * D = H + (H with its low 224 bits cleared), in the
// 8 words [rbp;r13;r12;r11;r10;r9;r8;r15]

        mov     rbp, 0xffffffff00000000
        and     rbp, r10
        add     r10, rbp
        mov     ebp, 0
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     rbp, rbp

// Add L

        add     r15, [rsp]
        adc     r8, [rsp+8]
        adc     r9, [rsp+16]
        adc     r10, [rsp+24]
        adc     r11, [rsp+32]
        adc     r12, [rsp+40]
        adc     r13, [rsp+48]
        adc     rbp, 0

// Add rot(H)

        add     r15, r14
        adc     r8, rax
        adc     r9, rbx
        adc     r10, rcx
        adc     r11, rdx
        adc     r12, rsi
        adc     r13, rdi
        adc     rbp, 0

// Now S = 2^448 * c + [r13;r12;r11;r10;r9;r8;r15] with c = rbp <= 3.
// Since 2^448 == theta + 1 (mod p_448), add c * (theta + 1) to the low
// 448 bits. If this carries out again, the low 448 bits are now
// < 3 * (theta + 1) < 2^226, so adding (theta + 1) once more affects only
// the low 4 words and cannot carry out. The result is a 7-word value
// congruent to S modulo p_448, but not necessarily reduced. The
// "cmovc" forms 2^32 * CF without changing CF, which is used directly
// for the lowest word.

        mov     rax, rbp
        shl     rax, 32
        xor     ebx, ebx
        mov     rcx, 0x100000000
        add     r15, rbp
        adc     r8, 0
        adc     r9, 0
        adc     r10, rax
        adc     r11, 0
        adc     r12, 0
        adc     r13, 0
        cmovc   rbx, rcx
        adc     r15, 0
        adc     r8, 0
        adc     r9, 0
        adc     r10, rbx

// Write back the result

        mov     rdi, QWORD PTR [rsp+56]
        mov     [rdi], r15
        mov     [rdi+8], r8
        mov     [rdi+16], r9
        mov     [rdi+24], r10
        mov     [rdi+32], r11
        mov     [rdi+40], r12
        mov     [rdi+48], r13

        CFI_INC_RSP(64)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lcurve448_x448_sqr_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
