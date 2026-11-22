#!/bin/sh
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

# Build the test harness for the WireGuard image in the build directory
# OUTDIR of arm/wireguard/build.sh or x86/wireguard/build.sh:
# OUTDIR/test/wg_offsets.h and OUTDIR/test/wg_harness. For AArch64
# (OUTDIR/wireguard.so) it is an AArch64 executable (run it with
# qemu-aarch64 -L /usr/aarch64-linux-gnu on other hosts); for x86-64
# (OUTDIR/wireguard.elf) an x86-64 executable linked at 0x20000000, away
# from the image at 0x400000, and not position-independent, as the kernel
# objects that it includes are compiled for the kernel's code model.
#
# Usage: build.sh OUTDIR

set -eu
HERE=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
OUT=$(CDPATH= cd -- "$1" && pwd)
mkdir -p "$OUT/test"
if [ -f "$OUT/wireguard.elf" ]; then
  ARCH=x86
  CROSS=${CROSS_COMPILE:-}
  LDFLAGS="-no-pie -Wl,-Ttext-segment=0x20000000"
else
  ARCH=arm
  CROSS=${CROSS_COMPILE:-aarch64-linux-gnu-}
  LDFLAGS=
fi
sh "$HERE/../../../$ARCH/wireguard/gen_offsets.sh" "$OUT" |
  awk '{ printf "#define WG_%s %s\n", $1, $2 }' > "$OUT/test/wg_offsets.h"
${CROSS}gcc -O1 -g -Wall -Wextra -Wno-unused-parameter -rdynamic $LDFLAGS \
  -I"$OUT/test" -o "$OUT/test/wg_harness" "$HERE/wg_harness.c" \
  "$OUT/test/curve25519-hacl64.o" "$OUT/test/siphash.o" -ldl
