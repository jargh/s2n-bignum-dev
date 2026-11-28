(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_ec_point_format_recv(conn, extension) in the image: the recv callback *)
(* of the extension type s2n_client_ec_point_format_extension, for the       *)
(* ec_point_formats extension (IANA value 11, RFC 8422, 5.1.2) of a          *)
(* ClientHello received by a server, for the struct s2n_connection at conn.  *)
(* It does not read the data of the extension (the struct s2n_stuffer at     *)
(* extension, which it ignores): it records that the client sent the         *)
(* extension by setting the flag ec_point_formats of the connection (bit 4   *)
(* of the byte at s2n_connection__ec_point_formats, which is 0), with a load *)
(* and a store of the 32-bit word w at conn, and the result is 0 (success).  *)
(*                                                                           *)
(* The function writes the word without testing conn for NULL, so the        *)
(* statement assumes that conn is not NULL, and that the word is not in the  *)
(* code of the image. It uses no stack and writes no other memory.           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let () = ignore(layout "s2n_ec_point_format_recv");;

let S2N_EC_POINT_FORMAT_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn w pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     ~(conn = word 0) /\
     nonoverlapping (conn,4) (word pc,libs2n_size)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_ec_point_format_recv) /\
               read X30 s = returnaddress /\
               read X0 s = conn /\
               read (memory :> bytes32 conn) s = w)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes32 conn) s = word_or w (word 16))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(conn,4)])`;;

let S2N_EC_POINT_FORMAT_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_EC_POINT_FORMAT_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
