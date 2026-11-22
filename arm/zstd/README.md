# Compiled code from zstd's Huffman decoding

This directory contains AArch64 code compiled from zstd's decoding of
Huffman-coded literals and of FSE-compressed Huffman weights, for
verification against the specification in `../../common/rfc8878.ml` (RFC
8878, sections 4.1 and 4.2). Like `../puff`, it is a case study in verifying
compiler-generated code outside cryptography, here of a widely used library:
the C code is compiled as it is, as part of a shared library in the way
that zstd builds `libzstd.so`. The code is only used for the proofs and is
not part of the library.

## Source of the code

`zstd_huf_gcc12_O2.S` is a transcription of `libzstd_huf.so`, built from
zstd 1.5.7 (commit `f8745da6`) by gcc 12.3.0 for AArch64, from nixpkgs
commit `b134951a` (the version of gcc 12 that mlkem-native uses), with
`build_zstd.sh`. The library consists of the four files of zstd that its
Huffman decoding uses, with these SHA-256 hashes:

```
lib/common/entropy_common.c
  7dfce29c6bc807645b1f0c373dad94bbb49603b175a84e72d1739bf9df65feb8
lib/common/fse_decompress.c
  84eba7030a036b36363a5108e760428ce549f1a833bec6464dc755f6ed51a6fb
lib/decompress/huf_decompress.c
  710a88d877d5dc5c83a4f839392996f337ec81cf38006c4a5be6042de5b54828
lib/common/error_private.c
  3f5873b2626ca1cdf554b7ec7b04ea0ef296fd0f6882d7fad42448b7e2dbb41c
```

compiled with the flags that zstd's `lib/Makefile` uses for `libzstd.so`,
except for `-O2` instead of `-O3`:

```
gcc -O2 -fPIC -fvisibility=hidden -fno-stack-protector -Wa,--noexecstack \
    -DXXH_NAMESPACE=ZSTD_ -DDEBUGLEVEL=0 -c ...
```

and `zhuf_api.c`, which has exported entry points for testing, since the
functions themselves are hidden, as they are in `libzstd.so`, so that the
calls between them are direct. The stack protector, which the nixpkgs
compiler wrapper enables by default, is turned off, as it was for puff. The
SHA-256 of the binary is

```
9981d6f455e7e2c6ef239dd464e3a71e09386df01783f5bafbd411e6a79ba89d
```

The code was built on x86-64 by running the native AArch64 compiler under
qemu-user, so `build_zstd.sh` takes the compiler as the environment
variable `GCC`. It also builds `zhuf_run` from `../../tests/zstd`, a test
program whose decoding uses the library, which
`../../tests/zstd/difftest.py` uses to compare the binary with the Python
version of the specification there.

## The transcription

`zstd_huf_gcc12_O2.S` is the start of the first loadable segment of the
binary, from address 0 up to the end of the read-only data at 0x7d00,
generated from the disassembly as for puff: the ELF header and other data
are given as `.quad` directives, and it assembles to exactly the bytes in
the binary, with no relocations. The code uses the register x18, which is
an ordinary temporary register on Linux, so the `Makefile` has a rule to
assemble it without the check for x18 that the other code has. The
functions in the decoding of Huffman-coded literals in one stream and in
four streams, with single-symbol and double-symbol tables, those that build
the tables and choose between them, and the tests for error codes are at
these addresses:

| Function                                              | Address |
|-------------------------------------------------------|---------|
| `HUF_readStats_body_default`                          | 0x770   |
| `FSE_readNCount_body_default`                         | 0x940   |
| `FSE_isError`                                         | 0xc20   |
| `HUF_isError`                                         | 0xc40   |
| `FSE_readNCount_bmi2` (a branch to the second)        | 0xc60   |
| `FSE_readNCount` (a branch to the second)             | 0xc64   |
| `HUF_readStats_wksp` (a branch to the first)          | 0xca0   |
| `FSE_buildDTable_internal`                            | 0xe80   |
| `FSE_decompress_wksp_bmi2`                            | 0x10f4  |
| `BIT_reloadDStream_internal`                          | 0x1c20  |
| `HUF_fillDTableX2ForWeight`                           | 0x1c50  |
| `HUF_DecompressFastArgs_init`                         | 0x1de0  |
| `HUF_decompress4X2_usingDTable_internal_fast_c_loop`  | 0x1f60  |
| `HUF_decompress4X1_usingDTable_internal_fast_c_loop`  | 0x24a4  |
| `HUF_decompress1X1_usingDTable_internal` (*)          | 0x2850  |
| `HUF_decompress1X2_usingDTable_internal` (*)          | 0x2b30  |
| `HUF_decompress4X2_usingDTable_internal`              | 0x30c0  |
| `HUF_decompress4X1_usingDTable_internal`              | 0x5300  |
| `HUF_readDTableX1_wksp`                               | 0x66d4  |
| `HUF_readDTableX2_wksp`                               | 0x6b90  |
| `HUF_decompress1X2_DCtx_wksp`                         | 0x70c4  |
| `HUF_selectDecoder`                                   | 0x7154  |
| `HUF_decompress1X_DCtx_wksp`                          | 0x71d0  |
| `HUF_decompress1X_usingDTable`                        | 0x7330  |
| `HUF_decompress1X1_DCtx_wksp`                         | 0x7340  |
| `HUF_decompress4X_usingDTable`                        | 0x73d0  |
| `HUF_decompress4X_hufOnly_wksp`                       | 0x73e0  |

(*) named `HUF_decompress1X1_usingDTable_internal.constprop.0` and
`HUF_decompress1X2_usingDTable_internal.constprop.0` in the binary, copies
of the functions specialized for their constant arguments.

gcc has inlined `FSE_decompress_usingDTable_generic` (in both its modes),
`FSE_decompress_wksp_body`, `HUF_readStats_body` and the bit stream
functions of `bitstream.h`. The calls of `memcpy` and `memset` go through
the procedure linkage table, at 0x640 and 0x660. The decoding of the bit
streams reads the table `BIT_mask` in the read-only data at 0x7b70, and
takes the address of a word of zeros there (`zeroFilled`, at 0x7b60 and
0x7bf0) once a stream has been read past its start; `HUF_selectDecoder`
reads its table `algoTime` there at 0x7c00. The functions use no
writable data of the library: their tables and workspaces are given by the
caller.

After building the object file, `../puff/check_transcription.py` checks
that it is byte-for-byte identical to the binary, e.g. in the `arm`
directory:

```
make zstd/zstd_huf_gcc12_O2.o
python3 puff/check_transcription.py zstd/zstd_huf_gcc12_O2.o - \
  <build>/libzstd_huf.so 0x0
```

## The proofs

The proofs are in `../proofs`, one file for each function, each using the
theorems for the functions that it calls:

- `zstd_huf_decode1x1_gcc12_O2.ml`: `HUF_DECOMPRESS1X1_USINGDTABLE_CORRECT`
  for `HUF_decompress1X1_usingDTable_internal`
- `zstd_fse_build_dtable_gcc12_O2.ml`: `FSE_BUILD_DTABLE_CORRECT` for
  `FSE_buildDTable_internal`
- `zstd_fse_read_ncount_gcc12_O2.ml`: `FSE_READ_NCOUNT_CORRECT` for
  `FSE_readNCount_body_default`
- `zstd_fse_decompress_gcc12_O2.ml`: `FSE_DECOMPRESS_WKSP_CORRECT` for
  `FSE_decompress_wksp_bmi2`
- `zstd_huf_read_stats_gcc12_O2.ml`: `HUF_READSTATS_WKSP_CORRECT` for
  `HUF_readStats_wksp`
- `zstd_huf_read_dtable_x1_gcc12_O2.ml`: `HUF_READDTABLEX1_WKSP_CORRECT` for
  `HUF_readDTableX1_wksp`
- `zstd_huf_decompress1x1_gcc12_O2.ml`: `HUF_DECOMPRESS1X1_DCTX_WKSP_CORRECT`
  and `HUF_DECOMPRESS1X1_DCTX_WKSP_RFC` for `HUF_decompress1X1_DCtx_wksp`
- `zstd_huf_decode4x1_fast_gcc12_O2.ml`:
  `HUF_DECOMPRESSFASTARGS_INIT_CORRECT` for `HUF_DecompressFastArgs_init`
  and `HUF_DECOMPRESS4X1_FAST_C_LOOP_CORRECT` for
  `HUF_decompress4X1_usingDTable_internal_fast_c_loop`
- `zstd_huf_decode4x1_slow_gcc12_O2.ml`: `SP_CORRECT` for the slow path of
  `HUF_decompress4X1_usingDTable_internal`, from 0x5458 to 0x5444, and
  `BITR_CORRECT` for `BIT_reloadDStream_internal`, which it calls
- `zstd_huf_decode4x1_gcc12_O2.ml`: `HUF_DECOMPRESS4X1_USINGDTABLE_CORRECT`
  for `HUF_decompress4X1_usingDTable_internal`
- `zstd_huf_read_dtable_x2_gcc12_O2.ml`: `HUF_READDTABLEX2_WKSP_CORRECT` for
  `HUF_readDTableX2_wksp`, and `HUF_FILLDTABLEX2FORWEIGHT_CORRECT` for
  `HUF_fillDTableX2ForWeight`, which it calls
- `zstd_huf_decode4x2_fast_gcc12_O2.ml`:
  `HUF_DECOMPRESS4X2_FAST_C_LOOP_CORRECT` for
  `HUF_decompress4X2_usingDTable_internal_fast_c_loop`
- `zstd_huf_decode4x2_slow_gcc12_O2.ml`: `SP2ALL_CORRECT` for the slow path
  of `HUF_decompress4X2_usingDTable_internal`, from 0x32d0 to 0x333c
- `zstd_huf_decode4x2_gcc12_O2.ml`: `HUF_DECOMPRESS4X2_USINGDTABLE_CORRECT`
  for `HUF_decompress4X2_usingDTable_internal`
- `zstd_huf_decode1x2_gcc12_O2.ml`: `HUF_DECOMPRESS1X2_USINGDTABLE_CORRECT`
  for `HUF_decompress1X2_usingDTable_internal`
- `zstd_huf_decompress4x_gcc12_O2.ml`: `HUF_DECOMPRESS4X_HUFONLY_WKSP_CORRECT`
  and `HUF_DECOMPRESS4X_HUFONLY_WKSP_RFC` for
  `HUF_decompress4X_hufOnly_wksp`, `HUF_SELECTDECODER_CORRECT` for
  `HUF_selectDecoder`, which it calls, and
  `HUF_DECOMPRESS4X_USINGDTABLE_X1` and `HUF_DECOMPRESS4X_USINGDTABLE_X2`
  for `HUF_decompress4X_usingDTable`
- `zstd_huf_decompress1x_gcc12_O2.ml`: `HUF_DECOMPRESS1X_DCTX_WKSP_CORRECT`
  and `HUF_DECOMPRESS1X_DCTX_WKSP_RFC` for `HUF_decompress1X_DCtx_wksp`,
  `HUF_DECOMPRESS1X2_DCTX_WKSP_CORRECT` and
  `HUF_DECOMPRESS1X2_DCTX_WKSP_RFC` for `HUF_decompress1X2_DCtx_wksp`, and
  `HUF_DECOMPRESS1X_USINGDTABLE_X1` and `HUF_DECOMPRESS1X_USINGDTABLE_X2`
  for `HUF_decompress1X_usingDTable`
- `zstd_is_error_gcc12_O2.ml`: `HUF_ISERROR_CORRECT` and
  `FSE_ISERROR_CORRECT` for `HUF_isError` and `FSE_isError`

Each theorem states the correctness of the function and its memory safety,
for any input: the loads and stores, in the trace `read events`, are within
lists of readable and writable regions (`memaccess_inbounds`). The calls of
`memcpy` and `memset` are given contracts (`memcpy_memsafe_contract` and
`memset_memsafe_contract`), which say what they write and include the
regions of their own loads and stores.

The error codes in the statements are the results for which `zstd_is_error`
holds, and `HUF_ISERROR_CORRECT` and `FSE_ISERROR_CORRECT` show that it is
exactly the test of zstd's own `HUF_isError` and `FSE_isError`, as
compiled: they return 1 for those results and 0 for the others.

`HUF_DECOMPRESS1X1_DCTX_WKSP_CORRECT` says that, with a workspace of at
least 1492 bytes and a decoding table with room for the table log of the
Huffman tree description at the start of the input, the result is the size
n of the output buffer, with the output there, if the input decodes to n
bytes in the zstd dialect of the specification (`huf_decompress1x1 T`), and
an error code if it does not; for a smaller workspace or table it is an
error code. The dialect describes exactly what zstd accepts, and
`HUF_DECOMPRESS1X1_RFC` in `../../common/rfc8878_theory.ml` shows that it
accepts every input that the RFC reading (`huf_decompress1x1 F`) accepts,
with the same output, so `HUF_DECOMPRESS1X1_DCTX_WKSP_RFC` gives the output
of the RFC for those inputs. zstd also accepts some inputs that the RFC
does not, as the comments in `../../common/rfc8878.ml` describe.

`HUF_DECOMPRESS4X1_USINGDTABLE_CORRECT` says that for a block of four
streams that decodes to n bytes in the zstd dialect (`huf_streams4 T`),
with a decoding table built for the tree, the result is n, with the output
at dst; that the result is always n or an error code; and that when bit 5
of the flags (`HUF_flags_disableFast`) is set, it is an error code for a
block that does not decode. Without that flag, the function first tries
its fast path, `HUF_DecompressFastArgs_init` and the fast loop and then a
finish of each stream, which applies when the table log is 11, each of the
four streams has at least 8 bytes and the fourth has some output. The fast
path does not check that each stream ends exactly at its start, so for an
invalid block the theorem only says that the result is n or an error code.
Its stack region of 688 bytes is the frame of 496 bytes and the 192 bytes
of the fast loop below it.

`HUF_DECOMPRESS4X2_USINGDTABLE_CORRECT` says the same for the decoding with
double-symbol tables (`huf_dtable2`), except that for an invalid block it
only says that the result is n or an error code, with bit 5 of the flags
set or not: the slow path adds the bits of both symbols of the last
two-symbol entry of a stream to the bits used, so it also accepts a stream
whose second symbol is cut off at its start. The output must not be at
address 0, since the loops of five lookups compare the output pointer with
the end of a segment less 9. Its stack region of 816 bytes is the frame of
496 bytes and the 320 bytes of the fast loop below it.

`HUF_DECOMPRESS4X_HUFONLY_WKSP_CORRECT` says that for an input with the
description of a tree and four streams that decodes to n bytes in the zstd
dialect (`huf_decompress4x1 T`), with a workspace of at least 2124 bytes
and a table whose maximum table log (the byte 0 of its header) is at least
that of the description (12 is enough for any), the result is n, with the
output at dst, whichever kind of table `HUF_selectDecoder` chooses; that
the result is always n or an error code; and that when bit 5 of the flags
is set and `HUF_selectDecoder` chooses single-symbol tables, it is an error
code for an input that does not decode. `HUF_SELECTDECODER_CORRECT` gives
that choice exactly (`huf_select_decoder`); the function changes only
x0-x5 and the flags, and its caller relies on that. For an input that the
RFC reading accepts (`huf_decompress4x1 F`) with an output of at least 6
bytes, with a maximum table log of at least 11 in the header of the table
and a workspace of at least 2124 bytes, `HUF_DECOMPRESS4X_HUFONLY_WKSP_RFC`
gives the output of the RFC.

`HUF_decompress4X_usingDTable` decodes four streams with a table already
built, by a tail call of the four-stream decoding for the kind of table
that the byte 1 of the header of the table gives: 0 for single-symbol
tables, as `HUF_readDTableX1_wksp` builds them, and otherwise double-symbol
ones (1 from `HUF_readDTableX2_wksp`). `HUF_DECOMPRESS4X_USINGDTABLE_X1`
and `HUF_DECOMPRESS4X_USINGDTABLE_X2` give the results of those decodings
for it.

`HUF_DECOMPRESS1X2_USINGDTABLE_CORRECT` says that for a single stream that
decodes to n bytes (`huf_stream`), with a double-symbol table built for the
tree, the result is n, with the output at dst, and that the result is
always n or an error code. As in the slow path of the four-stream decoding,
the last symbol adds the bits of both symbols of a two-symbol entry to the
bits used, so for an invalid stream the theorem only says that the result
is n or an error code, and the output must not be at address 0, for the
comparisons of the output pointer with the end of the output less 9.

`HUF_DECOMPRESS1X2_DCTX_WKSP_CORRECT` says that
`HUF_decompress1X2_DCtx_wksp`, which reads the description of the tree into
a double-symbol table and decodes the stream after it, gives n, with the
output at dst, for an input that decodes to n bytes in the zstd dialect
(`huf_decompress1x1 T`), with a workspace of at least 2124 bytes and a
table whose maximum table log is at least that of the description; and that
the result is always n or an error code.

`HUF_DECOMPRESS1X_DCTX_WKSP_CORRECT` says that `HUF_decompress1X_DCtx_wksp`
gives an error code for no output or an input longer than the output, and
copies an input as long as the output with `memcpy` and repeats an input of
one byte for a longer output with `memset`, the result then being n; that
otherwise, with such a workspace and table, the result is n, with the
output at dst, for an input that decodes to n bytes
(`huf_decompress1x1 T`), whichever kind of table `HUF_selectDecoder`
chooses; that the result is always n or an error code; and that when
`HUF_selectDecoder` chooses single-symbol tables, it is an error code for
an input that does not decode, with no condition on the flags (the
single-stream decodings have no fast path). For an input that the RFC
reading accepts, of more than one byte and fewer than n, with a maximum
table log of at least 11 and a workspace of at least 2124 bytes,
`HUF_DECOMPRESS1X_DCTX_WKSP_RFC` gives the output of the RFC, and
`HUF_DECOMPRESS1X2_DCTX_WKSP_RFC` does the same for
`HUF_decompress1X2_DCtx_wksp` and any input that the RFC accepts.
`HUF_decompress1X_usingDTable` decodes a single stream with a table already
built, as `HUF_decompress4X_usingDTable` decodes four
(`HUF_DECOMPRESS1X_USINGDTABLE_X1` and `HUF_DECOMPRESS1X_USINGDTABLE_X2`).

The theorems for `FSE_readNCount_body_default` and the functions that
call it, directly or not, assume that the stack pointer is not one
particular value: 0 for that function and correspondingly higher for the
others. For an input of fewer than 8 bytes, that function calls itself on
a copy padded with zeros in its stack frame, and it compares pointers
unsigned, so a copy ending at address 2^64, where the addresses wrap
around to 0, would make it read outside the copy. The common definitions
and tactics are in `../proofs/utils/zstd_huf.ml`, with those of
`../proofs/utils/puff.ml`, and the facts about the specification in
`../../common/rfc8878_theory.ml`.

## License

The code in the transcription is compiled from zstd, which is available
under either the BSD license below or the GNU General Public License,
version 2, at the option of the user (see zstd's `LICENSE` and `COPYING`).
`zstd_huf_gcc12_O2.S` is distributed under the BSD license (SPDX
`BSD-3-Clause`), not under the license of the rest of the repository:

```
BSD License

For Zstandard software

Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are
met:

 * Redistributions of source code must retain the above copyright notice,
   this list of conditions and the following disclaimer.

 * Redistributions in binary form must reproduce the above copyright
   notice, this list of conditions and the following disclaimer in the
   documentation and/or other materials provided with the distribution.

 * Neither the name Facebook, nor Meta, nor the names of its contributors
   may be used to endorse or promote products derived from this software
   without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE
LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR
CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF
SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS
INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN
CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE)
ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE
POSSIBILITY OF SUCH DAMAGE.
```
