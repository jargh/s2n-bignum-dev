(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The "version bytes" variant (VB) of the statement of                      *)
(* s2n_record_parse_aead (s2n_record_parse_aead_spec.ml: read its header for *)
(* what the function does): the same hypotheses, precondition, frame and    *)
(* postcondition, with one more postcondition conjunct that holds on every   *)
(* outcome and that the committed statement gives only in pieces or not at   *)
(* all (its frame has the tainted flag of in and the region (ka,kl) on every *)
(* path):                                                                    *)
(*                                                                           *)
(*  - the tainted flag of in, the byte at s2n_connection__in__tainted, is    *)
(*    word_or ifl 4: the function takes the bytes of the record with         *)
(*    s2n_stuffer_raw_read first (the flag is set), before any of its        *)
(*    errors;                                                                *)
(*  - the region of AWS-LC has contents m' that come from m by the frame of  *)
(*    the AEAD contexts (aead_frame, which keeps the decoder ko, with only   *)
(*    the context actx changed): m' = m on the errors before the             *)
(*    decryption, as the committed statement says for them; the committed    *)
(*    statement says the frame for the other outcomes.                       *)
(*                                                                           *)
(* s2n_record_parse_vb (s2n_record_parse_vb_spec.ml) uses the clause to say  *)
(* what a record that does not parse leaves of the stuffer in and of AWS-LC. *)
(* The committed statement follows from this one (ek_post_discharge of       *)
(* s2n_ek.ml). The variant is proved as the committed statement: the clause *)
(* is resolved at the end of each path from the facts that the path has.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_aead_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ek.ml";;

let s2n_rav_extra (s:term) : term =
  vsubst [s,`s:armstate`]
   `read (memory :> bytes8(word_add (conn:int64)
          (word s2n_connection__in__tainted))) s = word_or (ifl:byte) (word 4)
    /\ (?m'. read (memory :> bytes(ka:int64,kl:num)) s = m' /\
             aead_frame (aeadv:num->int64->(num#byte list)option)
              (blkv:num->int64->num option) (cipv:num->int64->C option)
              (ko:num->K) (m:num) {(actx:int64)} {} {} m')`;;

let S2N_RECORD_PARSE_AEAD_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  ek_add_post s2n_rav_extra
   S2N_RECORD_PARSE_AEAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees S2N_RECORD_PARSE_AEAD_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> []
  then failwith "S2N_RECORD_PARSE_AEAD_VB_..._STMT";;

let S2N_RECORD_PARSE_AEAD_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_RECORD_PARSE_AEAD_VB_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
