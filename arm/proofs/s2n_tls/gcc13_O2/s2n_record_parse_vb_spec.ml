(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The "version bytes" variant (VB) of the statement of s2n_record_parse     *)
(* (s2n_record_parse_spec.ml: read its header for what the function does):   *)
(* the same hypotheses, precondition, frame and postcondition, with one more *)
(* postcondition conjunct on every outcome (the result predicate says        *)
(* nothing about the connection outside the stuffers, the cursors and the    *)
(* counters that the function writes, and the frame of the committed         *)
(* statement has the two bytes of the connection that its first step, the    *)
(* parse of the header of the record again, may write). The statement has    *)
(* the precondition that the header parses (the data pointer of the blob of  *)
(* header_in is not NULL, 5 bytes are left, and if the protocol version is   *)
(* established, the content type is one of 20 to 23 and the version code of  *)
(* the record is the one expected): then s2n_record_header_parse succeeds,   *)
(* it records the version of the record if the flag record_version_recorded  *)
(* is clear, and the rest of the function (the decryption or the MAC check,  *)
(* the sequence number, the blinding of an error report) does not write      *)
(* them: the byte legacy_record_version is lrv if the flag (bit 0 of the     *)
(* byte of the flag, rvr before) was set and the version code of the record  *)
(* (s2n_record_version_gcc13_O2 v) if not, and the flag byte is rvr with its *)
(* bit 0 set. s2n_read_full_record uses the clause, with the flag set by its *)
(* own parse of the header, to say that the bits 1 to 7 of the flag byte are *)
(* not changed by the record parse. The committed statement follows from     *)
(* this one (ek_post_discharge of s2n_ek.ml).                                *)
(*                                                                           *)
(* Two more clauses are for the callers that need the state of the           *)
(* connection and of AWS-LC after a record that does not parse: the tainted  *)
(* flag of in (the byte at s2n_connection__in__tainted) is as it was or has  *)
(* its bit 2 set (the functions that remove the protection of the record set *)
(* it first, the failures of the function itself leave in as it was), and    *)
(* the region (ka,kl) has contents m' that come from m by the frame of the   *)
(* parse: s2n_hmac_frame of the two contexts of the MAC for the null cipher  *)
(* (the MAC of the null cipher, whose digests the function updates before it *)
(* can fail), aead_frame for an AEAD cipher; both keep the decoder ko.       *)
(*                                                                           *)
(* The variant is proved as the committed statement, with the variants      *)
(* s2n_record_parse_aead_vb and s2n_record_parse_stream_vb of the callees    *)
(* that remove the protection (they state the tainted flag and the region    *)
(* of AWS-LC on every outcome): the version clause is the one that the call  *)
(* of s2n_record_header_parse gives (its success outcome), and the later     *)
(* calls keep it, as their frames are apart from the two bytes.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_aead_vb_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_stream_vb_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ek.ml";;

let s2n_rpv_extra (s:term) : term =
  vsubst [s,`s:armstate`]
   `read (memory :> bytes8(word_add (conn:int64)
          (word s2n_connection__client_hello__legacy_record_version))) s =
    (if bit 0 (rvr:byte) then (lrv:byte)
     else s2n_record_version_gcc13_O2 (v:int16)) /\
    read (memory :> bytes8(word_add conn
          (word s2n_connection__client_hello__record_version_recorded))) s =
    word_or rvr (word 1) /\
    (read (memory :> bytes8(word_add conn
            (word s2n_connection__in__tainted))) s = (ifl:byte) \/
     read (memory :> bytes8(word_add conn
            (word s2n_connection__in__tainted))) s = word_or ifl (word 4)) /\
    (?m'. read (memory :> bytes(ka:int64,kl:num)) s = m' /\
          ((c:int64) = word(pc + data_s2n_null_cipher)
           ==> s2n_hmac_frame (mdr:num->int64->num->byte list->bool)
                (ko:num->K) (m:num) [(ictx:int64); (octx:int64)] m') /\
          (~(c = word(pc + data_s2n_null_cipher))
           ==> aead_frame (aeadv:num->int64->(num#byte list)option)
                (blkv:num->int64->num option) (cipv:num->int64->C option)
                ko m {(actx:int64)} {} {} m'))`;;

let S2N_RECORD_PARSE_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  ek_add_post s2n_rpv_extra
   S2N_RECORD_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees S2N_RECORD_PARSE_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT <> []
  then failwith "S2N_RECORD_PARSE_VB_..._STMT";;

let S2N_RECORD_PARSE_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_RECORD_PARSE_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
