(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The "version bytes" variant (VB) of the statement of                      *)
(* s2n_record_header_parse (s2n_record_header_parse_spec.ml: read its       *)
(* header for what the function does): the same hypotheses, precondition,    *)
(* frame and postcondition, with one more postcondition conjunct that says   *)
(* what the function leaves in the two bytes of the connection that it may   *)
(* write (the frame of the committed statement has them on every path, so    *)
(* the committed statement says it on the path that succeeds only): the      *)
(* byte legacy_record_version (lrv before) and the byte that holds the flag  *)
(* record_version_recorded in its bit 0 (fl before). The function stops      *)
(* before it records the version of the record when fewer than 5 bytes are   *)
(* left, when the data pointer of the blob is NULL, and when the connection  *)
(* has its protocol version established (est not 0) and the content type is  *)
(* not one of 20 to 23; then the two bytes are as they were. Otherwise the   *)
(* version is recorded (this includes the rejection of the version, which    *)
(* the function makes after it has recorded it): the byte legacy_record_     *)
(* version is lrv if the flag is set and the version code of the record      *)
(* (s2n_record_version_gcc13_O2 v) if it is not, and the flag byte is fl     *)
(* with its bit 0 set. s2n_read_full_record uses the clause to say that the  *)
(* bits 1 to 7 of the flag byte (the other bits of the byte of the           *)
(* connection structure, which the function does not own) are not changed    *)
(* by a header that it rejects. The committed statement follows from this    *)
(* one (ek_post_discharge of s2n_ek.ml).                                     *)
(*                                                                           *)
(* The variant is proved as the committed statement: the extra conjunct is   *)
(* resolved on each path from the case facts that decide its branches.       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_header_parse_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ek.ml";;

let s2n_rhv_extra (s:term) : term =
  vsubst [s,`s:armstate`]
   `if val(wc:int32) < val(rc:int32) + 5 \/ bdata:int64 = word 0 \/
       ~(est:byte = word 0) /\ ~(20 <= val(t:byte) /\ val t <= 23)
    then read (memory :> bytes8(word_add (conn:int64)
              (word s2n_connection__client_hello__legacy_record_version)))
              s = (lrv:byte) /\
         read (memory :> bytes8(word_add conn
              (word s2n_connection__client_hello__record_version_recorded)))
              s = (fl:byte)
    else read (memory :> bytes8(word_add conn
              (word s2n_connection__client_hello__legacy_record_version)))
              s = (if bit 0 fl then lrv
                   else s2n_record_version_gcc13_O2 (v:int16)) /\
         read (memory :> bytes8(word_add conn
              (word s2n_connection__client_hello__record_version_recorded)))
              s = word_or fl (word 1)`;;

let S2N_RECORD_HEADER_PARSE_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  ek_add_post s2n_rhv_extra
   S2N_RECORD_HEADER_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees
      S2N_RECORD_HEADER_PARSE_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT <> []
  then failwith "S2N_RECORD_HEADER_PARSE_VB_..._STMT";;

let S2N_RECORD_HEADER_PARSE_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_RECORD_HEADER_PARSE_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
