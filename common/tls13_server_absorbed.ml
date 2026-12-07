(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The bytes that the transcript hash of a server connection has absorbed    *)
(* between two calls of s2n_negotiate, as a function of the trace and of the *)
(* events in flight (tls13_server_machine.ml). s2n_rel_hash says that the    *)
(* hash of the PRF of the suite has absorbed the transcript of the trace     *)
(* (RFC 8446, 4.4.1), which is what the Finished and CertificateVerify       *)
(* handlers use. That holds at every boundary except one window: a message   *)
(* is hashed once it is sent, and while a HelloRetryRequest is in flight     *)
(* the server has already recreated the transcript (the first ClientHello    *)
(* replaced by its message_hash message) and not yet hashed the HelloRetry-  *)
(* Request itself: the hash holds the 4 bytes of the header of the           *)
(* message_hash message and the digest of the first ClientHello, not the     *)
(* ClientHello (checked on the image at the call boundaries blocked on       *)
(* write while the HelloRetryRequest is flushed).                            *)
(*                                                                           *)
(*  - s2n_fl_msg fl: the message of the events in flight if it is the only   *)
(*    event and the server is sending it, and the empty message otherwise    *)
(*    (nothing in flight, a message being received, a change_cipher_spec     *)
(*    record);                                                               *)
(*  - s2n_absorbed H ms fl: the transcript of the trace and the message in   *)
(*    flight, without the message in flight (the transcript of the trace     *)
(*    unless that message is a HelloRetryRequest that follows the first      *)
(*    ClientHello);                                                          *)
(*  - s2n_rel_hash_fl: s2n_rel_hash with the events in flight, which is the  *)
(*    relation that the memory part of the invariant uses.                   *)
(* ========================================================================= *)

needs "common/tls13_server_machine.ml";;

(* ------------------------------------------------------------------------- *)
(* The message of the events in flight, and the bytes absorbed.              *)
(* ------------------------------------------------------------------------- *)

let s2n_fl_msg = define
 `s2n_fl_msg ([]:tls_ev list) = ([]:byte list) /\
  s2n_fl_msg (CONS (EvMsg r m) rest) =
    (if r \/ ~(rest = []) then [] else m) /\
  s2n_fl_msg (CONS (EvCcs r) rest) = []`;;

let s2n_absorbed = new_definition
 `s2n_absorbed (H:byte list->byte list) (ms:(byte list)list)
               (fl:tls_ev list) : byte list =
    let m = s2n_fl_msg fl in
    let t = tls_transcript H (if m = [] then ms else APPEND ms [m]) in
    SUB_LIST(0,LENGTH t - LENGTH m) t`;;

let s2n_rel_hash_fl = new_definition
 `s2n_rel_hash_fl P (cs:int16) (ms:(byte list)list) (fl:tls_ev list)
                  (bss:num->byte list) <=>
    ~(ms = [])
    ==> bss (tls_suite_prf cs) =
        s2n_absorbed (tls_p_H P (tls_suite_prf cs)) ms fl`;;

(* ------------------------------------------------------------------------- *)
(* With no event in flight, or a received message or a change_cipher_spec    *)
(* record in flight, the bytes absorbed are those of the transcript of the   *)
(* trace: s2n_rel_hash_fl is s2n_rel_hash there.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_ABSORBED_NOMSG = prove
 (`!H ms fl. s2n_fl_msg fl = []
             ==> s2n_absorbed H ms fl = tls_transcript H ms`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_absorbed; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[LENGTH; SUB_0; SUB_LIST_LENGTH]);;

let S2N_ABSORBED_NIL = prove
 (`!H ms. s2n_absorbed H ms [] = tls_transcript H ms`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC S2N_ABSORBED_NOMSG THEN
  REWRITE_TAC[s2n_fl_msg]);;

let S2N_ABSORBED_RECV = prove
 (`!H ms m. s2n_absorbed H ms [EvMsg T m] = tls_transcript H ms`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC S2N_ABSORBED_NOMSG THEN
  REWRITE_TAC[s2n_fl_msg]);;

let S2N_ABSORBED_CCS = prove
 (`!H ms r. s2n_absorbed H ms [EvCcs r] = tls_transcript H ms`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC S2N_ABSORBED_NOMSG THEN
  REWRITE_TAC[s2n_fl_msg]);;

let S2N_REL_HASH_FL_NIL = prove
 (`!P cs ms bss. s2n_rel_hash_fl P cs ms [] bss <=> s2n_rel_hash P cs ms bss`,
  REWRITE_TAC[s2n_rel_hash_fl; s2n_rel_hash; S2N_ABSORBED_NIL]);;

(* ------------------------------------------------------------------------- *)
(* A HelloRetryRequest m in flight after the first ClientHello ch: the hash  *)
(* has absorbed the message_hash message of ch, not ch.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_ABSORBED_HRR = prove
 (`!H ch m. ~(m = []) /\ tls_hello_retry_request m
            ==> s2n_absorbed H [ch] [EvMsg F m] = tls_message_hash H ch`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tls_transcript H [ch; m] =
                APPEND (tls_message_hash H ch) m` ASSUME_TAC THENL
   [REWRITE_TAC[tls_transcript; LENGTH; num_CONV `1`; EL; HD; TL; ITLIST;
                APPEND_NIL] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_absorbed; s2n_fl_msg; LET_DEF; LET_END_DEF; OR_CLAUSES;
              NOT_CLAUSES; COND_CLAUSES; APPEND] THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; ADD_SUB] THEN
  SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL; SUB_LIST_LENGTH]);;
