(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Assembly of S2N_IMW_L972, the tail of the write pass of                   *)
(* s2n_negotiate_impl (offsets 972 to 1036), from the case lemmas of         *)
(* s2n_l972_cases.ml:                                                        *)
(*                                                                           *)
(*   A0 the EncryptedExtensions, the Certificate and the CertificateVerify   *)
(*      (s2n_l972_a0_lift.ml)                                                *)
(*   A1 the HelloRetryRequest (s2n_l972_a1_lift.ml)                          *)
(*   A2 the ServerHello (s2n_l972_sh_lift.ml)                                *)
(*   B  the change_cipher_spec record of the server (s2n_l972_ccs_lift.ml)   *)
(*   C  the Finished of the server (s2n_l972_fin_lift.ml)                    *)
(*                                                                           *)
(* The case is a property of the position in the tables (t0, m0) and of the *)
(* event in flight (e, ct), which the invariant of the entry state gives:    *)
(* S2N_L972_COVER (from the class of the entry at the event in flight,       *)
(* S2N_L972_ENT_CLASS) says that the position that the fields of the         *)
(* connection give and the event in flight are in one of the cases, and      *)
(* S2N_L972_COVER_INV takes the premises of that lemma from the invariant.   *)
(* The case of the HelloRetryRequest has one more premise, that the message  *)
(* in flight has no cookie extension (tls_hrr_nocookie of the trace with the *)
(* flight): the invariant has it as the second clause of s2n_srv_fl_pos, so  *)
(* that the cover gives it with the case. Every state of the precondition    *)
(* is then in one of the five cases, each of which implies the lemma, and so *)
(* does the lemma (S2N_L972_ENSURES_CASES5).                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_cases.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_ent_class_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_lib.ml";;

(* ------------------------------------------------------------------------- *)
(* A lemma of states is the combination of lemmas for the cases of its       *)
(* antecedent: if every state of the precondition is in one of five cases    *)
(* (propositions that do not depend on the state) and each case implies the  *)
(* lemma, so does the lemma.                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_L972_ENSURES_CASES5 = prove
 (`!step (P:A->bool) Q (C:A->A->bool)
    (c1:bool) (c2:bool) (c3:bool) (c4:bool) (c5:bool).
     (!s. P s ==> c1 \/ c2 \/ c3 \/ c4 \/ c5) /\
     (c1 ==> ensures step P Q C) /\ (c2 ==> ensures step P Q C) /\
     (c3 ==> ensures step P Q C) /\ (c4 ==> ensures step P Q C) /\
     (c5 ==> ensures step P Q C)
     ==> ensures step P Q C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(c1:bool) \/ c2 \/ c3 \/ c4 \/ c5` MP_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (fun th ->
    FIRST_X_ASSUM(fun imp ->
      MP_TAC(REWRITE_RULE[ensures] (MP imp th)) THEN
      DISCH_THEN(MP_TAC o SPEC `s:A`) THEN ASM_REWRITE_TAC[] THEN
      NO_TAC) ORELSE ALL_TAC)));;

(* ------------------------------------------------------------------------- *)
(* The cover of the cases (from S2N_L972_ENT_CLASS).                         *)
(* ------------------------------------------------------------------------- *)

let S2N_L972_COVER = prove(S2N_L972_COVER_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `sm = 2`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> concl th = `ht = val(word t0:int32)`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> concl th = `mn = val(word m0:int32)`)) THEN
  MP_TAC(SPECL [`val(word t0:int32)`; `val(word m0:int32)`; `tr:tls_ev list`;
                `e:tls_ev`] S2N_L972_ENT_CLASS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[s2n_l972_case_a; s2n_l972_case_a0; s2n_l972_case_a1;
              s2n_l972_case_a2; s2n_l972_case_b; s2n_l972_case_c;
              s2n_l972_entry] THEN
  ASM_MESON_TAC[distinctness "tls_ev"]);;

(* ------------------------------------------------------------------------- *)
(* The case of the state: the position and the event in flight of the        *)
(* invariant at the entry are in one of the cases (S2N_L972_COVER), and      *)
(* the message of the HelloRetryRequest has no cookie.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_L972_COVER_INV_STMT =
 `!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg) (conn:int64)
    (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64) (io:int64)
    (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h1:H) (gS:tls_ghost) (s:armstate)
    (e:tls_ev) (ct:num) (t0:num) (m0:num).
    s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
      conn recvf sendf rctx sctx io iol inpf outpf live h1 gS s /\
    tls_g_fl gS = [e] /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__handshake_type))) s = word t0 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__message_number))) s = word m0 /\
    read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__state_machine))) s = word 2 /\
    ((?m. e = EvMsg F m) /\ ct = 22 \/ e = EvCcs F /\ ct = 20)
    ==> s2n_l972_case_a0 t0 m0 e ct \/
        (s2n_l972_case_a1 t0 m0 e ct /\
         tls_hrr_nocookie (tls_ev_msgs (APPEND (tls_g_tr gS) (tls_g_fl
           gS)))) \/
        s2n_l972_case_a2 t0 m0 e ct \/ s2n_l972_case_b t0 m0 e ct \/
        s2n_l972_case_c t0 m0 e ct`;;

let () = if frees S2N_L972_COVER_INV_STMT <> []
         then failwith "S2N_L972_COVER_INV_STMT: free variables";;

let S2N_L972_VAL_WORD2 = prove
 (`val(word 2:int32) = 2`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let l972_cover_head (n:string) (th:thm) : bool =
  try fst(dest_const(fst(strip_comb(concl th)))) = n with Failure _ -> false;;

(* the facts of the fields of the connection and of the position of the      *)
(* flight, with the three fields of the state replaced by their values *)
let l972_cover_prep : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_cover_prep: no " ^ name) in
  let inv = snd (find (fun (_,t) -> l972_cover_head "s2n_drv_inv" t) asl) in
  let parts = CONJUNCTS (MATCH_MP S2N_IMW_INV_PARTS inv) in
  let fin = find (l972_cover_head "s2n_srv_fields_in") parts in
  let flp = find (l972_cover_head "s2n_srv_fl_pos") parts in
  let eq_ht = fnd "ht" (fun c -> c = `read (memory :> bytes32 (word_add conn
    (word 2028))) s = word t0`) in
  let eq_mn = fnd "mn" (fun c -> c = `read (memory :> bytes32 (word_add conn
    (word 2032))) s = word m0`) in
  let eq_sm = fnd "sm" (fun c -> c = `read (memory :> bytes32 (word_add conn
    (word 2060))) s = word 2`) in
  let eq_fl = fnd "fl" (fun c -> c = `tls_g_fl gS = [e:tls_ev]`) in
  let rs = [eq_ht; eq_mn; eq_sm; eq_fl; S2N_L972_VAL_WORD2; NOT_CONS_NIL] in
  let ff = List.concat (map (fun th -> CONJUNCTS (REWRITE_RULE rs th))
             (CONJUNCTS (MATCH_MP S2N_IMW_FIELDS_FACTS fin))) in
  let fl1 = REWRITE_RULE rs (MATCH_MP S2N_IMW_FLPOS_FACTS flp) in
  let nc = REWRITE_RULE rs (MATCH_MP S2N_IMW_FLPOS_NC flp) in
  MAP_EVERY ASSUME_TAC (ff @ [fl1; nc]) (asl,w);;

let S2N_L972_COVER_INV = prove(S2N_L972_COVER_INV_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  l972_cover_prep THEN
  MP_TAC(SPECL [`t0:num`; `m0:num`; `e:tls_ev`; `ct:num`;
                `tls_g_tr gS`; `2`; `val(word t0:int32)`;
                `val(word m0:int32)`] S2N_L972_COVER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [REFL_TAC; FIRST_ASSUM ACCEPT_TAC]; ALL_TAC]
     THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(REWRITE_RULE[s2n_l972_case_a] th))
    THENL
   [ASM_REWRITE_TAC[];
    (* the HelloRetryRequest: the message has no cookie (the clause of the
       flight in the invariant) *)
    DISJ2_TAC THEN DISJ1_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `s2n_l972_case_a1 t0 m0 e ct`)) THEN
    REWRITE_TAC[s2n_l972_case_a1] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC) (K ALL_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun x -> x = `s2n_srv_fl_nc`)) (concl th))) THEN
    REWRITE_TAC[s2n_srv_fl_nc] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The tail of the write pass from the case lemmas.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_IMW_L972 = prove(S2N_IMW_L972_STMT,
  let vs = fst(strip_forall S2N_IMW_L972_STMT) in
  let ap th = MP_TAC(ISPECL vs th) THEN ANTS_TAC THENL
    [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
                       MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MATCH_MP_TAC S2N_L972_ENSURES_CASES5 THEN
  MAP_EVERY EXISTS_TAC
   [`s2n_l972_case_a0 t0 m0 e ct`;
    `s2n_l972_case_a1 t0 m0 e ct /\
     tls_hrr_nocookie (tls_ev_msgs (APPEND (tls_g_tr gS) (tls_g_fl gS)))`;
    `s2n_l972_case_a2 t0 m0 e ct`; `s2n_l972_case_b t0 m0 e ct`;
    `s2n_l972_case_c t0 m0 e ct`] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL S2N_L972_COVER_INV) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    DISCH_TAC THEN ap S2N_IMW_L972_A0;
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL vs S2N_IMW_L972_A1) THEN ANTS_TAC THENL
     [CONJ_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                      FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    DISCH_TAC THEN ap S2N_IMW_L972_A2;
    DISCH_TAC THEN ap S2N_IMW_L972_B;
    DISCH_TAC THEN ap S2N_IMW_L972_C]);;
