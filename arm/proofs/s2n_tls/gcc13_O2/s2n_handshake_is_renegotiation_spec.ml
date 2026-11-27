(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_is_renegotiation(conn) in the image: whether the handshake  *)
(* of the struct s2n_connection at conn is a renegotiation, i.e. the bit     *)
(* s2n_connection__handshake__renegotiation_bit (3) of the byte at           *)
(* s2n_connection__handshake__renegotiation (the flag renegotiation of the   *)
(* struct s2n_handshake in the connection). The result is 1 if conn is not  *)
(* NULL and the bit is set, and 0 otherwise (the byte is not read for a NULL *)
(* conn). The function uses no stack and writes no memory.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let () = ignore(layout "s2n_connection__handshake__renegotiation");;

let S2N_HANDSHAKE_IS_RENEGOTIATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn f pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_is_renegotiation) /\
               read X30 s = returnaddress /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes8(word_add conn
                          (word s2n_connection__handshake__renegotiation))) s =
                    f))
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if ~(conn = word 0) /\
                   bit s2n_connection__handshake__renegotiation_bit f
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_HANDSHAKE_IS_RENEGOTIATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_IS_RENEGOTIATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
