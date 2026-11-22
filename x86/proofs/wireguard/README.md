# Proofs of the WireGuard handshake machine code (x86-64)

HOL Light proofs, with s2n-bignum's x86-64 model, that the machine code of
the Linux kernel's WireGuard handshake for x86-64 (the image described in
`x86/wireguard/README.md`: Linux 6.18.64, gcc 13 -O2, without the stack
protector) meets the specification of the protocol, the same as for
AArch64 (`arm/proofs/wireguard/README.md`).

## The method

As for AArch64: a theorem for each function of the image, in the form of
s2n-bignum's x86-64 subroutine theorems (the return address on the stack,
the stack pointer back above it at the end, the frame including the stack
that the function and its callees use), each in a spec file
(`gcc13_O2/f_spec.ml`) and proved in a proof file (`gcc13_O2/f_proof.ml`)
from the statements of its callees (`relative.ml`); `gcc13_O2/link.ml`
loads all of them in one session and discharges those assumptions.

The kernel functions that are not in the image have the contracts of
`contracts.ml`, the x86-64 forms of those for AArch64, each with the
return address on the stack and 4096 bytes of stack below it. Single
functions have their own: the rate limiter (`cookie_validate_packet_spec.ml`)
and the lookups of the tables (`cookie_message_consume_spec.ml` and the
consume functions of noise.c).

The differences from AArch64 that the proofs deal with:

- The image is linked at 0x400000 and works only there, as some
  instructions give the addresses of its data as immediate operands
  (`wireguard_linked` and `WG_ABS_ADDR_TAC` in `gcc13_O2/wireguard.ml`).
- The AEAD code computes the address of the zero page from
  `page_offset_base` and `phys_base` (`wg_zero_page_va` in `contracts.ml`).
- The kernel keeps the stack pointer aligned to 8 bytes only, and the
  functions with 16-byte-aligned stack variables round it down: the
  theorems hold for any stack pointer (`CP_FRAME_TAC` in
  `gcc13_O2/chacha20poly1305_common.ml` names the frame for the
  simulation).
- Arguments after the sixth are on the stack, and a bool result is only
  the low byte of RAX (`word_zx(C_RETURN s):byte` in the statements).
- The model has been extended with the instructions that the image needs:
  STOSQ and MOVSQ with REP, and the indirect jump of the PLT stubs (from
  the mlkem-x86 branch of s2n-bignum).

## What is proved

The same functions as for AArch64 (see there), and `handshake_init` of
noise.c, a static function that gcc inlined on AArch64 but not on x86-64.
`wg_index_hashtable_insert` is not proved (`index_hashtable_insert_spec.ml`
says why), and the theorems for `create_initiation` and `create_response`,
which call it, keep its statement as an assumption
(`relative_assumed.ml`).

## X25519

`curve25519_generic_s2n.ml` proves (CURVE25519_GENERIC_CONTRACT_S2N) that
s2n-bignum's verified `curve25519_x25519`, in its form without the
initial ENDBR64 (`curve25519_x25519_tmc`), satisfies the contract for
`curve25519_generic` when its code is in the kernel's region, and
`gcc13_O2/link_s2n_x25519.ml` restates the nine theorems that use X25519
with that code in place of the contract, as for AArch64. This needs the
objects `x86/curve25519/bignum_inv_p25519.o` and `curve25519_x25519.o`
(`make` in `x86/curve25519`).

## Tests

The differential tests of `tests/wireguard`, which run complete handshakes
on the image and compare every message with the specification, run on the
x86-64 image too (see `x86/wireguard/README.md`).

## Running

From the root of s2n-bignum, in HOL Light:

    loadt "x86/proofs/wireguard/gcc13_O2/link.ml";;

which takes about four hours, and then, for the theorems with s2n-bignum's
X25519,

    loadt "x86/proofs/wireguard/gcc13_O2/link_s2n_x25519.ml";;

which loads s2n-bignum's proof of it (about two more hours). The link
reports 58 contracts stated, 57 proved and closed, and 1 assumed (the
insert). `FINDINGS.md` lists what the proofs showed about the x86-64 code.
