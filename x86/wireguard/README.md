# The WireGuard handshake image for x86-64

The machine code that the proofs in `x86/proofs/wireguard` are about: the
same code as in `arm/wireguard` (see the README there), the handshake of
the Linux kernel's WireGuard driver and the parts of the kernel crypto
library that it uses, from Linux 6.18.64 (LTS), compiled for x86-64 by
gcc 13 with -O2 and linked into one image.

## Contents of the image

As for AArch64: `noise.c`, `cookie.c` and `peerlookup.c` of
`drivers/net/wireguard`, and BLAKE2s, ChaCha20 (with HChaCha20), Poly1305
(the 64-bit donna code), ChaCha20-Poly1305 and XChaCha20-Poly1305, the
wrappers of Curve25519, `crypto_memneq` and `crypto_xor` of `lib/crypto`,
all in their portable C versions (`wg_generic_crypto.h` turns off the x86
versions that the kernel configuration forces on), and in `wg_env.S` the
kernel data that the code refers to directly (the zero page, `phys_base`,
`page_offset_base`, `kmalloc_caches` and `__preempt_count`).

Everything else that the code calls is outside the image and is called
through its procedure linkage table (PLT).

## Building

`build.sh TARBALL OUTDIR` builds the image from the release tarball
(`linux-6.18.64.tar.xz` from cdn.kernel.org, whose SHA-256 it checks) with
the kernel's own build system: x86-64 defconfig plus WireGuard, without
the stack protector (which reads its canary through the `%gs` segment,
which the x86 model does not have), indirect branch tracking, retpolines
and return thunks (which route indirect branches and returns through
out-of-line thunks), the padding against straight-line speculation and
the function tracer. objtool, which Kbuild runs on each object, only adds
the unwind tables here: the objects have no jump labels, static calls or
alternatives that it would rewrite.

The kernel compiles x86-64 code for its own code model (-mcmodel=kernel),
in which the code may give the address of its data as an immediate
operand, e.g. `mov rsi, <address of handshake_name>`, as well as relative
to the instruction pointer; 24 instructions of the image do. So unlike the
AArch64 image, which is a shared object that works wherever it is loaded,
this one is linked as an executable at ld's default address 0x400000, and
works only there. The calls of kernel functions go through the PLT as for
AArch64: the image is linked against a shared object of stubs for them
(`OUTDIR/objs/libkernel_stubs.so`, generated from the undefined symbols).
The proofs are about the image at 0x400000; the kernel itself would have
the same code with the absolute addresses for wherever it is loaded (or
relocated by KASLR). The image that the proofs are about has SHA-256
06903e50a71dfffcad1dcaecb8bc23f7e5be5bb6609db7e66769d159ea014323.

From the binary:

- `gen_wireguard_s.py` generates the transcription `gcc13_O2/wireguard.S`,
  and `check_transcription.py` (from the mlkem-x86 branch) checks that
  `make wireguard/gcc13_O2/wireguard.o` in `x86` assembles it to the bytes
  of the image;
- `gen_layout.py` generates `x86/proofs/wireguard/gcc13_O2/layout.ml`, the
  names of the addresses;
- `gen_offsets.sh` gives the offsets of the fields of the kernel structures
  that the specifications use, from `arm/wireguard/wg_offsets.c`. They are
  those of AArch64 except for the sizes of `struct poly1305_desc_ctx` and
  its member `struct poly1305_block_state` (328 and 288 bytes rather than
  280 and 240) and the offsets of the fields of `struct sk_buff` from
  `protocol` on (4 or 8 bytes further).

The differential tests of `tests/wireguard` run on this image too, on an
x86-64 host: their harness (`harness/build.sh`) maps it at 0x400000 and
points its GOT entries at its own versions of the kernel functions, with
the kernel's HACL* X25519 and SipHash, which `build.sh` also compiles. The
accesses of the code to `__preempt_count` through the `%gs` segment, whose
base is 0 in a process, go to the variable in the image's data.

## Licensing and provenance

As for AArch64 (see `arm/wireguard/README.md`): the image, its
transcription `gcc13_O2/wireguard.S` and the object file assembled from it
are compiled from the same files of Linux 6.18.64, so they are covered by
the licences of those files, and the transcription is marked GPL-2.0.
Everything else here is new work under s2n-bignum's licence (Apache-2.0 OR
ISC OR MIT-0). `gen_layout.py` and `gen_wireguard_s.py` are the x86-64
versions of the AArch64 scripts, adapted from files of the mlkem-x86
branch, and `check_transcription.py` is the file of that branch with its
example changed; each says so.
