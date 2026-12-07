(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_sct_list_recv(conn, extension) in the image: the recv callback *)
(* of the extension type for the signed_certificate_timestamp extension      *)
(* (RFC 6962, 3.3.1) of a ClientHello received by a server, for the struct   *)
(* s2n_connection at conn. It does not read the data of the extension (the   *)
(* struct s2n_stuffer at extension, which it ignores): it records that the   *)
(* client asked for certificate timestamps by storing 1 (S2N_CT_SUPPORT_     *)
(* REQUEST) in the 32-bit field ct_level_requested of the connection         *)
(* (s2n_connection__ct_level_requested, 2672), and the result is 0           *)
(* (success).                                                                *)
(*                                                                           *)
(* The function writes the field without testing conn for NULL, so the       *)
(* statement is for any conn whose field is not in the code of the image. It *)
(* uses no stack and writes no other memory.                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let () = ignore(layout "s2n_client_sct_list_recv");;
let () = assert (layout "s2n_connection__ct_level_requested" = 2672);;

let S2N_CLIENT_SCT_LIST_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn extension pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     nonoverlapping (word_add conn (word 2672),4) (word pc,libs2n_size)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_sct_list_recv) /\
               read X30 s = returnaddress /\
               read X0 s = conn /\ read X1 s = extension)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes32(word_add conn (word 2672))) s =
               word 1)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_add conn (word 2672),4)])`;;

let S2N_CLIENT_SCT_LIST_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_CLIENT_SCT_LIST_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
