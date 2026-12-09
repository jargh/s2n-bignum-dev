(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE SECOND LIBRARY OF THE LIFTS OF THE TAIL OF s2n_negotiate_impl (the    *)
(* S2N_IMT_ prefix): what the lifts of the callees that change the heap      *)
(* (S2N_IMR_RESIZE, S2N_IMR_PSEND) share. The callees keep the contents of   *)
(* the live blocks of the allocator and may change the other bytes of its    *)
(* regions (the frame has MAYCHANGE (MAP .. regions)); the invariant of the  *)
(* end of the call is blind to such changes, which the transfer lemmas of    *)
(* the generator of s2n_ikh_gen.ml give for the zone of the call (the        *)
(* variant for states that agree outside the window except on the free       *)
(* bytes of the regions).                                                    *)
(*                                                                           *)
(* The lemmas of this file: the contents of a ghost taken at the entry state *)
(* (a function of the state: S2N_IMT_ENSURES_GHOST), a byte of a block whose *)
(* contents are kept, the filter of a list on which a predicate holds, and   *)
(* the application keys of the invariant (s2n_rel_keys) at a state that      *)
(* agrees with the entry state on their read set (s2n_imt_fpl_keys), with    *)
(* the form of its transfer lemma.                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_tail_lib.ml";;

let S2N_IMT_ALL_FILTER = prove
 (`!P Q (l:A list). ALL P l ==> ALL P (FILTER Q l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
  MESON_TAC[]);;

(* a ghost for any function of the state: the entry state fixes it *)
let S2N_IMT_ENSURES_GHOST = prove
 (`!(f:A->B) step (P:A->bool) Q C.
     (!a. ensures step (\s. P s /\ f s = a) Q C) ==> ensures step P Q C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ensures] THEN DISCH_TAC THEN
  X_GEN_TAC `s:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(f:A->B) s`) THEN
  DISCH_THEN(MP_TAC o SPEC `s:A`) THEN ASM_REWRITE_TAC[]);;

(* a byte of a block whose bytes are kept *)
let S2N_IMT_BYTE_IN_BLOCK = prove
 (`!(blk:int64#num) (x:int64) (s:armstate) (s':armstate).
     read (memory :> bytes blk) s' = read (memory :> bytes blk) s /\
     contained (x,1) blk
     ==> read (memory :> bytes8 x) s' = read (memory :> bytes8 x) s`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p1:int64`; `p2:num`; `x:int64`; `s:armstate`; `s':armstate`]
               ALLOC_IB_READ_BYTES_BYTE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_HSL_READ_BYTES8; READ_COMPONENT_COMPOSE; READ_BYTES_1] THEN
  ASM_REWRITE_TAC[]);;

(* eight and twelve bytes that are kept are the same word and the same list *)
let S2N_IMT_EQ64 = prove
 (`!(a:int64) (s:armstate) (s':armstate).
     read (memory :> bytes(a,8)) s' = read (memory :> bytes(a,8)) s
     ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HSL_READ_BYTES64] THEN
  AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_IMT_EQLIST = prove
 (`!(a:int64) n (s:armstate) (s':armstate).
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
     ==> read (memory :> bytelist(a,n)) s' = read (memory :> bytelist(a,n)) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; S2N_IMT_BYTELIST_READ] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* the facts that say that regions of 8 or 12 bytes agree: the equalities *)
(* of the words and of the lists that they give                           *)
let imt_eqs_tac : tactic = fun (asl,w) ->
  let mk th =
    try
      let (l,_) = dest_eq (concl th) in
      let comp = rand(rator l) in
      let (a,n) = dest_pair(rand(rand comp)) in
      if n = `8` then [MATCH_MP S2N_IMT_EQ64 th]
      else if n = `12` then [MATCH_MP S2N_IMT_EQLIST th]
      else []
    with Failure _ -> [] in
  MAP_EVERY ASSUME_TAC (List.concat (map (fun (_,th) -> mk th) asl)) (asl,w);;

(* the read set of the application keys of the invariant *)
let s2n_imt_fpl_keys = new_definition
 `s2n_imt_fpl_keys (ka:int64) (kl:num) (conn:int64) (s:armstate) :
    (int64#num)list =
    let sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s in
    [word_add conn (word s2n_connection__secure),8; ka,kl;
     word_add sec (word s2n_crypto_parameters__server_key__evp_aead_ctx),8;
     word_add sec (word s2n_crypto_parameters__client_key__evp_aead_ctx),8;
     word_add sec (word s2n_crypto_parameters__server_implicit_iv),12;
     word_add sec (word s2n_crypto_parameters__client_implicit_iv),12;
     word_add sec (word s2n_crypto_parameters__server_sequence_number),8;
     word_add sec (word s2n_crypto_parameters__client_sequence_number),8]`;;

(* the application keys of the invariant at a state that agrees with s on *)
(* their read set (the form that the generator of the transfer lemmas     *)
(* takes: the agreement, then the part at s)                              *)
let S2N_IMT_KEYS_KEEP = prove
 (`!P aeadv ka kl (conn:int64) ms ss (s:armstate) (s':armstate).
     s2n_agree (s2n_imt_fpl_keys ka kl conn s) s s'
     ==> s2n_rel_keys P aeadv ka kl conn ms ss s
         ==> s2n_rel_keys P aeadv ka kl conn ms ss s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_agree; s2n_imt_fpl_keys; LET_DEF; LET_END_DEF; ALL] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
     if hsl_is_app "s2n_rel_keys" th then MP_TAC(REWRITE_RULE[s2n_rel_keys;
         LET_DEF; LET_END_DEF] th) else NO_TAC) THEN
  REWRITE_TAC[s2n_rel_keys; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  imt_eqs_tac THEN ASM_REWRITE_TAC[]);;

(* the template of the classification lemma of the read set of the keys   *)
(* (the read set is in the zone: the connection, (ka,kl) and the crypto   *)
(* parameters of the package)                                             *)
let imt_keys_template : string * term * tactic =
 "KEYS",
  `s2n_ikh_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms0:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_imt_fpl_keys ka kl conn s)`,
  DISCH_THEN S2N_IKH_PKG_ASM_TAC THEN
  S2N_IKH_LIST_TAC [s2n_imt_fpl_keys];;
