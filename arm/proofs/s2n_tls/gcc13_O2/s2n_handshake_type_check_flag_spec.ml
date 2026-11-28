(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_type_check_flag(conn, flag) in the image: whether the       *)
(* handshake type of the struct s2n_connection at conn, the 32-bit set of    *)
(* flags htype at s2n_connection__handshake__handshake_type (NEGOTIATED 1,   *)
(* FULL_HANDSHAKE 2, ...), has one of the bits of the 32-bit flag set flag:  *)
(* the result is 1 if conn is not NULL and the AND of flag and htype is not  *)
(* zero, and 0 otherwise (always for a NULL conn, whose fields are not       *)
(* read). The function uses no stack and writes no memory.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let () = ignore(layout "s2n_connection__handshake__handshake_type");;

let S2N_HANDSHAKE_TYPE_CHECK_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn flag htype pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_type_check_flag) /\
               read X30 s = returnaddress /\
               read X0 s = conn /\ read W1 s = flag /\
               (~(conn = word 0)
                ==> read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype))
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if ~(conn = word 0) /\ ~(word_and flag htype = word 0)
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_HANDSHAKE_TYPE_CHECK_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_TYPE_CHECK_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
