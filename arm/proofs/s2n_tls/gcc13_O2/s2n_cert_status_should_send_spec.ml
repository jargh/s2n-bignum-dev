(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_cert_status_should_send(conn) in the image: the should_send callback  *)
(* of the status_request extension of a Certificate message (RFC 8446,       *)
(* 4.4.2.1, RFC 6066, 8), which a server sends when its certificate has an   *)
(* OCSP response. It loads the pointer ck to the struct                      *)
(* s2n_cert_chain_and_key of the handshake parameters of the struct          *)
(* s2n_connection at conn (the field                                         *)
(* s2n_connection__handshake_params__our_chain_and_key; the code does not    *)
(* test conn for NULL) and returns 1 if ck is not NULL and the 32-bit size   *)
(* sz of the blob of the OCSP response in that structure (the field          *)
(* s2n_cert_chain_and_key__ocsp_status__size) is not 0, and 0 otherwise. It  *)
(* reads the size only for a ck that is not NULL. It uses no stack and       *)
(* writes no memory.                                                         *)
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
  "s2n_cert_chain_and_key__ocsp_status",16;
  "s2n_cert_chain_and_key__ocsp_status_size",24;
  "s2n_cert_chain_and_key__ocsp_status__data",16;
  "s2n_cert_chain_and_key__ocsp_status__data_size",8;
  "s2n_cert_chain_and_key__ocsp_status__size",24;
  "s2n_cert_chain_and_key__ocsp_status__size_size",4];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_cert_status_should_send";
   "s2n_connection__handshake_params__our_chain_and_key";
   "s2n_cert_chain_and_key__ocsp_status__size"];;

let S2N_CERT_STATUS_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn ck sz pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_cert_status_should_send) /\
               read X30 s = returnaddress /\
               read X0 s = conn /\
               read (memory :> bytes64(word_add conn (word
                      s2n_connection__handshake_params__our_chain_and_key)))
                    s = ck /\
               (~(ck = word 0)
                ==> read (memory :> bytes32(word_add ck
                           (word s2n_cert_chain_and_key__ocsp_status__size)))
                         s = sz))
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if ~(ck = word 0) /\ ~(sz = word 0) then word 1
                else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_CERT_STATUS_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CERT_STATUS_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
