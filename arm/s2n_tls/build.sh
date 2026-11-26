#!/bin/bash
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
#
# Build the AArch64 s2n-tls shared library whose machine code is verified
# here (see README.md), from given checkouts of s2n-tls and AWS-LC.
#
# usage: build.sh S2N_TLS_SRC AWS_LC_SRC OUTDIR
#
#   S2N_TLS_SRC  s2n-tls v1.7.14 (036986196aeb7b9921943f71efccebe4219640af)
#   AWS_LC_SRC   AWS-LC v5.15.0 (4378134b6206a0a0fa62f31367d0729ca0780e4c),
#                the libcrypto that s2n-tls is configured and linked against
#   OUTDIR       a new or empty directory for the build
#
# The result is OUTDIR/libs2n.so, built with Ubuntu's aarch64-linux-gnu-gcc
# 13.3.0 at -O2 as s2n-tls's CMake build makes it, except that
#   - the stack protector and _FORTIFY_SOURCE are off;
#   - thread-local variables (s2n_errno, the debug information) use the
#     traditional TLS dialect, i.e. calls of __tls_get_addr, not TLS
#     descriptors (no mrs tpidr_el0, no indirect calls);
#   - __FILE__ in error messages is relative to the source tree, so the
#     binary does not depend on where the sources are;
#   - the library is linked here with -Bsymbolic-functions, so that the
#     calls of s2n-tls's own exported functions go to them directly, not
#     through the PLT.
# The script prints the SHA-256 of the result.

set -euo pipefail
[ $# -eq 3 ] || { echo "usage: $0 S2N_TLS_SRC AWS_LC_SRC OUTDIR" >&2; exit 2; }
S2N=$(cd "$1" && pwd); AWSLC=$(cd "$2" && pwd)
mkdir -p "$3"; OUT=$(cd "$3" && pwd)

CC=${AARCH64_CC:-aarch64-linux-gnu-gcc}
if command -v aarch64-linux-gnu-g++ > /dev/null; then
  CXXOPTS=(-DCMAKE_CXX_COMPILER=aarch64-linux-gnu-g++)
else
  # AWS-LC's CMake project needs a C++ compiler, but its libcrypto is C.
  CXXOPTS=(-DCMAKE_CXX_COMPILER=clang++
           -DCMAKE_CXX_COMPILER_TARGET=aarch64-linux-gnu
           -DCMAKE_CXX_COMPILER_WORKS=1)
fi
$CC --version | head -1 | grep -q ' 13\.3\.0' ||
  echo "warning: $CC is not gcc 13.3.0; the binary will differ" >&2
for d in "$S2N:036986196aeb7b9921943f71efccebe4219640af" \
         "$AWSLC:4378134b6206a0a0fa62f31367d0729ca0780e4c"; do
  dir=${d%:*}; want=${d#*:}
  if [ -e "$dir/.git" ]; then
    have=$(git -C "$dir" rev-parse HEAD)
    [ "$have" = "$want" ] || echo "warning: $dir is at $have, not $want" >&2
  fi
done
GEN=(); command -v ninja > /dev/null && GEN=(-G Ninja)
CROSS=(-DCMAKE_SYSTEM_NAME=Linux -DCMAKE_SYSTEM_PROCESSOR=aarch64
       -DCMAKE_C_COMPILER="$CC" -DCMAKE_BUILD_TYPE=Release)

# AWS-LC, as a shared libcrypto to configure s2n-tls against.
cmake -S "$AWSLC" -B "$OUT/aws-lc" "${GEN[@]}" "${CROSS[@]}" "${CXXOPTS[@]}" \
  -DBUILD_TESTING=OFF -DBUILD_LIBSSL=OFF -DBUILD_TOOL=OFF -DDISABLE_GO=ON \
  -DBUILD_SHARED_LIBS=ON -DCMAKE_INSTALL_PREFIX="$OUT/aws-lc-install" \
  > "$OUT/aws-lc.log" 2>&1
cmake --build "$OUT/aws-lc" --target install -j "${JOBS:-4}" \
  >> "$OUT/aws-lc.log" 2>&1

# s2n-tls's objects, by its own CMake build.
FLAGS="-fno-stack-protector -U_FORTIFY_SOURCE -mtls-dialect=trad"
FLAGS="$FLAGS -fmacro-prefix-map=$S2N/="
cmake -S "$S2N" -B "$OUT/s2n" "${GEN[@]}" "${CROSS[@]}" \
  -DCMAKE_FIND_ROOT_PATH_MODE_PACKAGE=BOTH \
  -DCMAKE_FIND_ROOT_PATH_MODE_LIBRARY=BOTH \
  -DCMAKE_FIND_ROOT_PATH_MODE_INCLUDE=BOTH \
  -DCMAKE_C_FLAGS="$FLAGS" -DCMAKE_C_FLAGS_RELEASE="-O2 -DNDEBUG" \
  -DBUILD_TESTING=OFF -DBUILD_SHARED_LIBS=ON -DS2N_USE_CRYPTO_SHARED_LIBS=ON \
  -DCMAKE_PREFIX_PATH="$OUT/aws-lc-install" > "$OUT/s2n.log" 2>&1
cmake --build "$OUT/s2n" -j "${JOBS:-4}" >> "$OUT/s2n.log" 2>&1

# The link, as CMake's but with -Bsymbolic-functions and no rpath. The
# objects are in the order of CMake's link command.
LIBCMD=$(cd "$OUT/s2n" && cmake --build . --target help > /dev/null &&
         if [ -f build.ninja ]; then
           ninja -t commands lib/libs2n.so.1.0.0 | tail -1
         else grep -h "libs2n.so" CMakeFiles/s2n.dir/link.txt; fi)
OBJS=$(echo "$LIBCMD" | tr ' ' '\n' | grep '\.c\.o$')
(cd "$OUT/s2n" && $CC -fPIC -O2 -Wl,-z,noexecstack,-z,relro,-z,now \
   -Wl,-Bsymbolic-functions -shared -Wl,-soname,libs2n.so.1 \
   -o "$OUT/libs2n.so" $OBJS "$OUT/aws-lc-install/lib/libcrypto.so" \
   -ldl -lrt -lm)
sha256sum "$OUT/libs2n.so"
