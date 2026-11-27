# s2n-tls machine code

This directory has the AArch64 image of s2n-tls's shared library `libs2n.so`
whose machine code the proofs in `../proofs/s2n_tls` are about, and the tools
that build it, transcribe it and describe its layout.

## Source of the code

The image is built by `build.sh` from

 - s2n-tls v1.7.14 (commit 036986196aeb7b9921943f71efccebe4219640af),
   https://github.com/aws/s2n-tls, and
 - AWS-LC v5.15.0 (commit 4378134b6206a0a0fa62f31367d0729ca0780e4c),
   https://github.com/aws/aws-lc, the libcrypto that s2n-tls is configured
   and linked against (it is not part of the image: s2n-tls calls it
   through the PLT),

with Ubuntu's `aarch64-linux-gnu-gcc` 13.3.0 at `-O2`, as s2n-tls's own CMake
build compiles it (`build.sh` takes the objects of that build), except that

 - the stack protector and `_FORTIFY_SOURCE` are off;
 - thread-local variables (`s2n_errno` and the information about the last
   error) use the traditional TLS dialect (`-mtls-dialect=trad`): the code
   calls `__tls_get_addr` instead of using TLS descriptors, so it has no
   `mrs tpidr_el0` and no indirect calls for them;
 - `__FILE__` in error messages is relative to the source tree
   (`-fmacro-prefix-map`), so the binary does not depend on where the
   sources are;
 - the library is linked with `-Bsymbolic-functions`, so that s2n-tls's
   calls of its own exported functions are direct, not through the PLT.

`build.sh S2N_TLS_SRC AWS_LC_SRC OUTDIR` reproduces the library byte for
byte; its SHA-256 is
6f5b7c24e000b63d81291f50804c56f7ae1693082275b302ab9e9eca01ccc6eb.

## Files

 - `gcc13_O2/libs2n.S`: the transcription of the image, from address 0 to
   the end of the read-only data (0xcec80 bytes), written by
   `gen_libs2n_s.py` (adapted from `arm/mlkem_native/gen_libmlkem_s.py` of
   the native-unify branch): the ELF header and dynamic linking information
   and the read-only data as data, the PLT and the code as instructions
   (ADRP and the branches out of the code as `.inst`), checked by the
   generator to assemble to the image. `make s2n_tls/gcc13_O2/libs2n.o`
   assembles it, and

       python3 s2n_tls/check_transcription.py s2n_tls/gcc13_O2/libs2n.o - \
         OUTDIR/libs2n.so 0x0

   checks that the result is the image of the library.
 - `../proofs/s2n_tls/gcc13_O2/layout.ml`, from `gen_layout.py` (adapted
   from `arm/wireguard/gen_layout.py` of the wireguard branch): names for
   the addresses and sizes in the image (functions, read-only data, the
   writable data and BSS, PLT entries, GOT slots, the tls_index pairs of the
   thread-local variables and their offsets, labels in the functions), and
   the cutting of the image into chunks at the starts of the PLT stubs,
   functions and read-only data objects for `../proofs/utils/s2n_tls_image.ml`.
   With `--code FILE` it writes listings of the code of all the functions,
   with their labels, to FILE (about 9 MB; not kept here).
 - `../proofs/s2n_tls/gcc13_O2/offsets.ml`, from `gen_offsets.py`: the
   offsets of the fields of s2n-tls's structures and the values of its error
   codes in this build, read from the debug information of a probe compiled
   with the flags of the library's own objects.
 - `../proofs/s2n_tls/gcc13_O2/relocs.ml`, from `gen_relocs.py`: the slots
   of the writable data that the dynamic loader fills in (its RELATIVE
   relocations, to addresses in the image, and the addresses of imported
   symbols), in the format of `common/elf_image.ml` (from the snappy
   branch), whose tactics give selected slots as facts. The library is
   linked with `-z now -z relro`, so the slots are filled before any of its
   code runs.
 - `../proofs/s2n_tls/gcc13_O2/tls13_tables.ml`, from `gen_tls13_tables.py`:
   the initial contents of the tables of the writable data that drive the
   TLS 1.3 handshakes (`tls13_handshakes`, the message types of each
   handshake type, and `tls13_state_machine`, the record type, message
   type, writer and handlers of each message type), as bytes for the
   preconditions of the code and in a structured form;
   `tls13_tables_rfc.ml` relates them to the state machine of
   `common/tls13_server.ml`.
 - `../proofs/s2n_tls/gcc13_O2/F_spec.ml` and `F_proof.ml`: the statement of
   the correctness of the function F of the image, assumed in the spec file
   (with `assume_spec` of `common/relative.ml`) and proved in the proof file
   relative to the statements of the functions that F calls; `link.ml` loads
   all the proofs, closes the assumptions with `relative_close`, and checks
   with `relative_report` that every assumed statement has been proved. The
   external functions (`__tls_get_addr` and functions of the C library) have
   contracts in `../proofs/s2n_tls/contracts.ml`; the allocation callbacks
   are specified by the abstract allocator interface of
   `../proofs/utils/alloc_contract.ml` and `alloc_call.ml` (from the
   stateful-interfaces branch), and functions called through pointers in
   s2n-tls's tables (such as the callbacks of an extension type) by
   contracts of a fixed form defined in the spec file of the caller and
   discharged for each target from its proved statement.
 - `common/tls13.ml` (at the top of the repository): the syntax of TLS 1.3
   messages and records (RFC 8446, and the server_name extension of RFC
   6066), with decoders proved to invert it, for the statements about the
   parsers and writers of messages, with tests on the five example
   handshakes of RFC 8448 in `common/tls13_kats.ml`; and
   `common/tls13_server.ml`, the state machine of a TLS 1.3 server of RFC
   8446, Appendix A.2, with tests on the same handshakes in
   `common/tls13_server_kats.ml`.

## Licensing

s2n-tls is licensed under the Apache License 2.0, so the transcription of
its compiled code, `gcc13_O2/libs2n.S`, carries "SPDX-License-Identifier:
Apache-2.0". The tools here and the proofs are s2n-bignum's own files,
licensed as the rest of s2n-bignum. AWS-LC's code is not in the image; its
headers are only used to compile s2n-tls.
