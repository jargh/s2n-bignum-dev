(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_is_quic_enabled(conn) in the image: whether QUIC is        *)
(* enabled for the struct s2n_connection at conn, which is the case if conn  *)
(* is not NULL and either its own flag quic_enabled is set (bit 2 of the     *)
(* byte at s2n_connection__quic_enabled, which is 0) or its configuration    *)
(* (the pointer at s2n_connection__config) is not NULL and has the flag      *)
(* quic_enabled set (bit 1 of the byte at s2n_config__quic_enabled, which is *)
(* 0). The result is 1 or 0 (and the fields of NULL pointers are not read).  *)
(* The function uses no stack and writes no memory.                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn cflags config fflags pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_is_quic_enabled) /\
               read X30 s = returnaddress /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes8 conn) s = cflags /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    (~(config = word 0)
                     ==> read (memory :> bytes8 config) s = fflags)))
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if ~(conn = word 0) /\
                   (bit 2 cflags \/ ~(config = word 0) /\ bit 1 fflags)
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
