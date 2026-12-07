(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_sct_list_should_send(conn) in the image: the should_send       *)
(* callback of the signed_certificate_timestamp extension of a Certificate   *)
(* message (RFC 6962, 3.3, RFC 8446, 4.4.2.1), which a server sends when the *)
(* client has asked for the timestamps and its certificate has a list of     *)
(* them. For the struct s2n_connection at conn (the code does not test it    *)
(* for NULL): the result is 0 at once if the mode of the connection (the     *)
(* 32-bit field s2n_connection__mode) is not S2N_SERVER (0); otherwise it    *)
(* is 0 unless the level of certificate transparency that the client         *)
(* requested (the 32-bit field s2n_connection__ct_level_requested) is 1      *)
(* (S2N_CT_SUPPORT_REQUEST); otherwise, with the pointer ck to the struct    *)
(* s2n_cert_chain_and_key of the handshake parameters (the field             *)
(* s2n_connection__handshake_params__our_chain_and_key), the result is 1 if  *)
(* ck is not NULL and the 32-bit size sz of the blob of the SCT list in that *)
(* structure (the field s2n_cert_chain_and_key__sct_list__size) is not 0,    *)
(* and 0 otherwise. Each field is read only when the earlier tests need it   *)
(* (the size only for a server whose client requested the timestamps and a   *)
(* ck that is not NULL: the statement gives it only then). It uses no stack  *)
(* and writes no memory.                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;

(* ------------------------------------------------------------------------- *)
(* The fields of the struct s2n_cert_chain_and_key that the callbacks of the *)
(* Certificate message read, which offsets.ml does not have (from            *)
(* gen_offsets.py with the structure added: s2n_cert_chain_and_key_size is   *)
(* 88 and the blobs of the OCSP response and of the SCT list are at 16 and   *)
(* 40).                                                                      *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_cert_chain_and_key_size",88;
  "s2n_cert_chain_and_key__sct_list",40;
  "s2n_cert_chain_and_key__sct_list_size",24;
  "s2n_cert_chain_and_key__sct_list__data",40;
  "s2n_cert_chain_and_key__sct_list__data_size",8;
  "s2n_cert_chain_and_key__sct_list__size",48;
  "s2n_cert_chain_and_key__sct_list__size_size",4];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_server_sct_list_should_send"; "s2n_connection__mode";
   "s2n_connection__ct_level_requested"; "S2N_SERVER";
   "s2n_connection__handshake_params__our_chain_and_key";
   "s2n_cert_chain_and_key__sct_list__size"];;

let S2N_SERVER_SCT_LIST_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn mode ctl ck sz pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_sct_list_should_send) /\
               read X30 s = returnaddress /\
               read X0 s = conn /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__ct_level_requested))) s = ctl /\
               read (memory :> bytes64(word_add conn (word
                      s2n_connection__handshake_params__our_chain_and_key)))
                    s = ck /\
               (mode = word S2N_SERVER /\ ctl = word 1 /\ ~(ck = word 0)
                ==> read (memory :> bytes32(word_add ck
                           (word s2n_cert_chain_and_key__sct_list__size)))
                         s = sz))
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if mode = word S2N_SERVER /\ ctl = word 1 /\
                   ~(ck = word 0) /\ ~(sz = word 0)
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_SERVER_SCT_LIST_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_SCT_LIST_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
