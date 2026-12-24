#############################################################################
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
#############################################################################

# The x86 assembly (.S) files are all written for the GNU assembler

OBJ = bignum_add_p448.o \
      bignum_cmul_p448.o \
      bignum_cmul_p448_alt.o \
      bignum_double_p448.o \
      bignum_half_p448.o \
      bignum_inv_p448.o \
      bignum_inv_p448_alt.o \
      bignum_madd_n448.o \
      bignum_madd_n448_alt.o \
      bignum_mod_n448.o \
      bignum_mod_n448_7.o \
      bignum_mod_p448_7.o \
      bignum_mul_p448.o \
      bignum_mul_p448_alt.o \
      bignum_neg_p448.o \
      bignum_optneg_p448.o \
      bignum_sqr_p448.o \
      bignum_sqr_p448_alt.o \
      bignum_sub_p448.o \
      bignum_triple_p448.o \
      bignum_triple_p448_alt.o \
      curve448_x448.o \
      curve448_x448_alt.o \
      curve448_x448base.o \
      curve448_x448base_alt.o \
      edwards448_decode.o \
      edwards448_decode_alt.o \
      edwards448_encode.o \
      edwards448_scalarmulbase.o \
      edwards448_scalarmulbase_alt.o \
      edwards448_scalarmuldouble_VARIABLE_TIME.o \
      edwards448_scalarmuldouble_VARIABLE_TIME_alt.o

%.o : %.S ; $(CC) -E -I../../include $< | as -o $@ -

default: $(OBJ);

clean:; rm -f *.o *.correct
