(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The callees of s2n_connection_free with the connection a live block.      *)
(*                                                                           *)
(* The connection is itself a live block of the allocator, so the theorems   *)
(* of its callees, which want the structures they write apart from the       *)
(* owned regions, do not apply to it in the model of the caller. They are    *)
(* used as they are in the model with the connection's block carved out      *)
(* (utils/alloc_inblock.ml), once for the whole of s2n_connection_free up to *)
(* the final s2n_free_object (see s2n_connection_free_proof.ml), so no       *)
(* in-block form of each callee is needed. Their frames are fine for the     *)
(* caller (fields of the connection, the TLS block, the stack, AWS-LC's      *)
(* region and the owned regions), with one exception:                        *)
(*                                                                           *)
(*  - s2n_connection_wipe_keys keeps nothing of AWS-LC's region (ka,kl) but  *)
(*    the decoders of its own objects, while the later frees need the        *)
(*    digest contexts, the AEAD and the cipher objects. Its theorem is       *)
(*    strengthened here without simulation: S2N_CIB_WIPE_KEYS_KEEP adds that *)
(*    zo of the final region is zo m for any zo that the frees of keys,      *)
(*    X.509 objects and DH keys keep (ko, xo and dho determine zo). The      *)
(*    theorem is instantiated with the decoders gated by zo mm = zo m0       *)
(*    (outside, every object is freed or absent; S2N_CIB_GATE_* show that    *)
(*    the contracts still hold), and its post for an object q that is none   *)
(*    of the six keys (S2N_CIB_FRESH_WORD) then forces zo m' = zo m.         *)
(*                                                                           *)
(*  - s2n_crypto_parameters_free does not keep the decoders of keys, X.509   *)
(*    objects and DH keys, so the post of s2n_connection_free does not       *)
(*    state them.                                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_wipe_keys_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* A nonzero word not in a list of at most six.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CIB_FRESH_WORD = prove
 (`!l:int64 list. LENGTH l <= 6 ==> ?q. ~(q = word 0) /\ ~MEM q l`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM; DE_MORGAN_THM]) THEN
  SUBGOAL_THEN
   `set_of_list [word 1:int64; word 2; word 3; word 4; word 5; word 6;
                 word 7] SUBSET set_of_list l`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_SET_OF_LIST; MEM] THEN X_GEN_TAC `x:int64` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:int64`) THEN
    FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`set_of_list [word 1:int64; word 2; word 3; word 4; word 5; word 6;
                  word 7]`; `set_of_list(l:int64 list)`] CARD_SUBSET) THEN
  ASM_REWRITE_TAC[FINITE_SET_OF_LIST] THEN
  MP_TAC(ISPEC `l:int64 list` CARD_SET_OF_LIST_LE) THEN
  MP_TAC(ISPEC `[word 1:int64; word 2; word 3; word 4; word 5; word 6;
                 word 7]` HAS_SIZE_SET_OF_LIST) THEN
  REWRITE_TAC[PAIRWISE; ALL] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[HAS_SIZE; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Gated decoders: the decoder itself where zo agrees with zo m0, and        *)
(* outside the domain of the free contracts elsewhere.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CIB_ENSURES_POST = prove
 (`!P Q C Q'. ensures arm P Q C ==> (!s. Q s ==> Q' s) ==> ensures arm P Q' C`,
  MESON_TAC[ENSURES_POSTCONDITION_THM]);;

let S2N_CIB_GATE_TAC obj =
  let is_contract th =
    let c = snd(strip_forall(concl th)) in
    is_forall(concl th) && is_imp c &&
    (match fst(strip_comb(rand c)) with
       Const("ensures",_) -> true | _ -> false) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[evp_pkey_free_contract; x509_store_ctx_free_contract;
              openssl_sk_pop_free_ex_contract; dh_free_contract] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_CASES_TAC `(zo:num->Z) m = zo m0` THENL
   [ALL_TAC;
    SUBGOAL_THEN (vsubst [obj,`x:int64`] `(x:int64) = word 0`)
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
      ASM_REWRITE_TAC[] THEN TRY COND_CASES_TAC THEN
      REWRITE_TAC[option_DISTINCT; option_INJ; KEX_OBJ_DISTINCT];
      ALL_TAC]] THEN
  (FIRST_X_ASSUM(MP_TAC o SPEC_ALL o check is_contract) THEN
  ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) -> if is_imp w && is_imp(lhand w) then
     ANTS_TAC THENL
      [FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
       ASM_REWRITE_TAC[];
       ALL_TAC]
    else ALL_TAC) THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP S2N_CIB_ENSURES_POST) THEN
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
  REWRITE_TAC[evp_kex_frame; x509_frame; dh_frame] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m':num` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(zo:num->Z) m' = zo m` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_CIB_GATE_PKEY_FREE = prove
 (`!f ea el ev sk ka kl (kv:num->int64->kex_obj option) (ko:num->K)
    (zo:num->Z) m0.
     evp_pkey_free_contract f ea el ev sk ka kl kv ko /\
     (!m1 m2. ko m1 = ko m2 ==> zo m1 = zo m2)
     ==> evp_pkey_free_contract f ea el ev sk ka kl
          (\mm q. if zo mm = zo m0 then kv mm q
                  else if kv m0 q = NONE then SOME(Kex_buffer 0) else NONE)
          ko`,
  S2N_CIB_GATE_TAC `pkey:int64`);;

let S2N_CIB_GATE_X509_STORE_CTX_FREE = prove
 (`!f ea el ev sk ka kl (xv:num->int64->x509_obj option) (xo:num->K)
    (zo:num->Z) m0.
     x509_store_ctx_free_contract f ea el ev sk ka kl xv xo /\
     (!m1 m2. xo m1 = xo m2 ==> zo m1 = zo m2)
     ==> x509_store_ctx_free_contract f ea el ev sk ka kl
          (\mm q. if zo mm = zo m0 then xv mm q else NONE) xo`,
  S2N_CIB_GATE_TAC `ctx:int64`);;

let S2N_CIB_GATE_SK_POP_FREE = prove
 (`!f ea el ev sk ka kl (xv:num->int64->x509_obj option) (xo:num->K) pc xff
    (zo:num->Z) m0.
     openssl_sk_pop_free_ex_contract f ea el ev sk ka kl xv xo pc xff /\
     (!m1 m2. xo m1 = xo m2 ==> zo m1 = zo m2)
     ==> openssl_sk_pop_free_ex_contract f ea el ev sk ka kl
          (\mm q. if zo mm = zo m0 then xv mm q else NONE) xo pc xff`,
  S2N_CIB_GATE_TAC `p:int64`);;

let S2N_CIB_GATE_DH_FREE = prove
 (`!f ea el ev sk ka kl (dhv:num->int64->bool) (dho:num->K)
    (zo:num->Z) m0.
     dh_free_contract f ea el ev sk ka kl dhv dho /\
     (!m1 m2. dho m1 = dho m2 ==> zo m1 = zo m2)
     ==> dh_free_contract f ea el ev sk ka kl
          (\mm q. zo mm = zo m0 /\ dhv mm q) dho`,
  S2N_CIB_GATE_TAC `dh:int64`);;

(* ------------------------------------------------------------------------- *)
(* The keeping variant of s2n_connection_wipe_keys.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_CIB_WIPE_KEYS_KEEP_STMT =
  let stmt = S2N_CONNECTION_WIPE_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let vs,bod = strip_forall stmt in
  let ant,ens = dest_imp bod in
  let e3,c = dest_comb ens in
  let e2,q = dest_comb e3 in
  let sv,qb = dest_abs q in
  let extra = vsubst [sv,`s:armstate`]
   `(zo:num->Z)(read (memory :> bytes(ka:int64,kl:num)) s) = zo (m:num)` in
  let q' = mk_abs(sv,mk_conj(qb,extra)) in
  let ties =
   `(!m1 m2. (ko:num->K) m1 = ko m2 ==> (zo:num->Z) m1 = zo m2) /\
    (!m1 m2. (xo:num->K) m1 = xo m2 ==> zo m1 = zo m2) /\
    (!m1 m2. (dho:num->K) m1 = dho m2 ==> zo m1 = zo m2)` in
  list_mk_forall(vs @ [`zo:num->Z`],
    mk_imp(mk_conj(ties,ant),mk_comb(mk_comb(e2,q'),c)));;

let S2N_CIB_WIPE_KEYS_KEEP = prove
 (S2N_CIB_WIPE_KEYS_KEEP_STMT,
  let vs = fst(strip_forall
    S2N_CONNECTION_WIPE_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT) in
  let kv' = `\mm q. if (zo:num->Z) mm = zo m then
                      (kv:num->int64->kex_obj option) mm q
                    else if kv m q = NONE then SOME(Kex_buffer 0) else NONE`
  and xv' = `\mm q. if (zo:num->Z) mm = zo m then
                      (xv:num->int64->x509_obj option) mm q else NONE`
  and dhv' = `\mm q. (zo:num->Z) mm = zo m /\ (dhv:num->int64->bool) mm q` in
  let ilist = map (fun v ->
    if v = `kv:num->int64->kex_obj option` then kv'
    else if v = `xv:num->int64->x509_obj option` then xv'
    else if v = `dhv:num->int64->bool` then dhv' else v) vs in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))) THEN
  MP_TAC(SPECL ilist
    S2N_CONNECTION_WIPE_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[s2n_evp_keys_freeable]) THEN
    REWRITE_TAC[s2n_evp_keys_freeable] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST
     [MATCH_MP_TAC S2N_CIB_GATE_PKEY_FREE THEN ASM_REWRITE_TAC[] THEN NO_TAC;
      MATCH_MP_TAC S2N_CIB_GATE_X509_STORE_CTX_FREE THEN
      ASM_REWRITE_TAC[] THEN NO_TAC;
      MATCH_MP_TAC S2N_CIB_GATE_SK_POP_FREE THEN ASM_REWRITE_TAC[] THEN
      NO_TAC;
      MATCH_MP_TAC S2N_CIB_GATE_DH_FREE THEN ASM_REWRITE_TAC[] THEN NO_TAC;
      MAP_EVERY X_GEN_TAC [`m1:num`; `m2:num`] THEN
      DISCH_THEN(fun th0 -> ASSUM_LIST(fun ths ->
        MAP_EVERY (fun th -> try STRIP_ASSUME_TAC(MATCH_MP th th0)
                             with Failure _ -> ALL_TAC) ths)) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP S2N_CIB_ENSURES_POST) THEN
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[] THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [SIMP_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(zo:num->Z) m' = zo m`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [MP_TAC(SPEC `[epk1:int64; epk2; k1; k2; k3; k4]` S2N_CIB_FRESH_WORD) THEN
    REWRITE_TAC[LENGTH; ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:int64` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:int64` o check (fun th ->
      is_forall(concl th) && free_in `epk1:int64` (concl th) &&
      free_in `kv:num->int64->kex_obj option` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(zo:num->Z) m' = zo m` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THEN
    MESON_TAC[option_DISTINCT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `h':H` THEN ASM_REWRITE_TAC[]);;
