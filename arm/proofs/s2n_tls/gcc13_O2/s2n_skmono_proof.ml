(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the lemmas of s2n_skmono_spec.ml: the contract of an EVP         *)
(* function of AWS-LC or of the allocator for a window sk of stack gives     *)
(* the contract for every larger window w. S2N_SKM_CONTAINED: the window of  *)
(* sk lies inside that of w; S2N_SKM_NONOV, S2N_SKM_NONOV_RIGHT and          *)
(* S2N_SKM_ALL: a region apart from the window of w is apart from that of    *)
(* sk (alone, in either order, and for a list of regions).                   *)
(* S2N_SKM_CONTRACT_TAC def proves the lemma for a contract with definition  *)
(* def: unfold both contracts, instantiate the contract for sk at the state  *)
(* variables of that for w, prove its precondition from the one for w with   *)
(* the lemmas about windows, and subsume the frame (the window of sk and the *)
(* regions of the contract are subsumed by those of w).                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_skmono_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The windows.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_SKM_CONTAINED = prove
 (`!(sp:int64) sk n. sk <= n
     ==> contained (word_sub sp (word sk),sk) (word_sub sp (word n),n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  EXISTS_TAC `i + (n - sk)` THEN CONJ_TAC THENL
   [UNDISCH_TAC `i < sk` THEN UNDISCH_TAC `sk <= n` THEN ARITH_TAC;
    SUBGOAL_THEN `word n:int64 = word_add (word sk) (word(n - sk))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM WORD_ADD] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `sk <= n` THEN ARITH_TAC;
      REWRITE_TAC[GSYM WORD_ADD] THEN CONV_TAC WORD_RULE]]);;

let S2N_SKM_NONOV = prove
 (`!(sp:int64) sk n (b:int64) (l:num).
     sk <= n /\ nonoverlapping (word_sub sp (word n),n) (b,l)
     ==> nonoverlapping (word_sub sp (word sk),sk) (b,l)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`word_sub sp (word n):int64`; `n:num`; `b:int64`;
                        `l:num`] THEN
  ASM_SIMP_TAC[S2N_SKM_CONTAINED] THEN
  REWRITE_TAC[CONTAINED] THEN GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]);;

let S2N_SKM_NONOV_RIGHT = prove
 (`!(sp:int64) sk n (b:int64) (l:num).
     sk <= n /\ nonoverlapping (b,l) (word_sub sp (word n),n)
     ==> nonoverlapping (b,l) (word_sub sp (word sk),sk)`,
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN REWRITE_TAC[S2N_SKM_NONOV]);;

let S2N_SKM_ALL = prove
 (`!(sp:int64) sk n (L:(int64#num)list).
     sk <= n /\ ALL (nonoverlapping (word_sub sp (word n),n)) L
     ==> ALL (nonoverlapping (word_sub sp (word sk),sk)) L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(INST [`nonoverlapping (word_sub (sp:int64) (word n),n)`,
               `P:int64#num->bool`;
               `nonoverlapping (word_sub (sp:int64) (word sk),sk)`,
               `Q:int64#num->bool`; `L:(int64#num)list`,
               `l:(int64#num)list`]
         (INST_TYPE [`:int64#num`,`:A`] MONO_ALL)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC S2N_SKM_NONOV THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The subsumption of the frames. The memory components of the frame of the  *)
(* contract for sk are subsumed by those of the frame for w, given the       *)
(* containment of the windows as an assumption (SUBSUMED_ASSIGNS_TAC of the  *)
(* library proves containment by arithmetic on numerals only).               *)
(* ------------------------------------------------------------------------- *)

let S2N_SKM_SUBSUMED_ASSIGNS_TAC =
  MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
  (MATCH_MP_TAC SUBSUMED_ID_EXTENSIONALLY_VALID_COMPONENT THEN
   CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV THEN NO_TAC) ORELSE
  CONV_TAC(BINOP_CONV(RAND_CONV COMPONENT_CANON_CONV)) THEN
  REPEAT(MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS) THEN
  TRY(MATCH_ACCEPT_TAC SUBSUMED_ASSIGNS_SUBCOMPONENT) THEN
  GEN_REWRITE_TAC (BINOP_CONV o TRY_CONV)
   [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
    ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
  MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
  (FIRST_ASSUM(fun th -> ACCEPT_TAC(REWRITE_RULE[contained] th)) ORELSE
   CONTAINED_TAC);;

let S2N_SKM_SUBSUMED_MAYCHANGE_TAC =
  let lemma_step = prove
   (`(D ,, D = D ==> C1 subsumed D) /\
     (D ,, D = D ==> C2 subsumed D)
     ==> (D ,, D = D ==> (C1 ,, C2) subsumed D)`,
    MESON_TAC[SUBSUMED_FOR_SEQ])
  and lemma_start = prove
   (`D ,, D = D /\
     (D ,, D = D ==> C1 subsumed D) /\
     (D ,, D = D ==> C2 subsumed D)
    ==> (C1 ,, C2) subsumed D`,
    MESON_TAC[SUBSUMED_FOR_SEQ]) in
  let rec tac gl =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; SUBSUMED_ID_MAYCHANGE_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [SUBSUMED_ID_MAYCHANGE_TAC; tac]) ORELSE
    S2N_SKM_SUBSUMED_ASSIGNS_TAC) gl in
  MATCH_ACCEPT_TAC SUBSUMED_TRIVIAL ORELSE (
  CONV_TAC(BINOP_CONV MAYCHANGE_CANON_CONV) THEN
  TRY(MATCH_MP_TAC lemma_start THEN CONJ_TAC THENL
       [MAYCHANGE_IDEMPOT_TAC THEN NO_TAC; CONJ_TAC] THEN
      REPEAT(MATCH_MP_TAC lemma_step THEN CONJ_TAC) THEN
      DISCH_THEN(K ALL_TAC)) THEN
  ((POP_ASSUM_LIST(K ALL_TAC) THEN tac) ORELSE tac));;

(* ------------------------------------------------------------------------- *)
(* The tactic for the contracts and the lemmas.                              *)
(* ------------------------------------------------------------------------- *)

let s2n_skm_is_ensures th =
  match strip_comb(concl th) with
    Const("ensures",_),_ -> true | _ -> false;;

let S2N_SKM_CONTRACT_TAC def =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[def; ALL]) THEN
  REWRITE_TAC[def; ALL] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) then MP_TAC(SPEC_ALL th) else failwith "") THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           MATCH_MP_TAC S2N_SKM_NONOV THEN EXISTS_TAC `w:num` THEN
           ASM_REWRITE_TAC[];
           MATCH_MP_TAC S2N_SKM_NONOV_RIGHT THEN EXISTS_TAC `w:num` THEN
           ASM_REWRITE_TAC[];
           MATCH_MP_TAC S2N_SKM_ALL THEN EXISTS_TAC `w:num` THEN
           ASM_REWRITE_TAC[]];
    DISCH_TAC THEN
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    FIRST_ASSUM(fun th ->
      if s2n_skm_is_ensures th then EXISTS_TAC(rand(concl th))
      else failwith "") THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`stackpointer:int64`; `sk:num`; `w:num`]
                  S2N_SKM_CONTAINED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
            [FIRST [MATCH_ACCEPT_TAC SUBSUMED_REFL;
                    S2N_SKM_SUBSUMED_MAYCHANGE_TAC];
             ALL_TAC]) THEN
    (MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
     S2N_SKM_SUBSUMED_MAYCHANGE_TAC)];;

let S2N_SKM_EVP_PKEY_NEW = prove
 (S2N_SKM_EVP_PKEY_NEW_STMT,
  S2N_SKM_CONTRACT_TAC evp_pkey_new_contract);;

let S2N_SKM_EVP_PKEY_SET_TYPE = prove
 (S2N_SKM_EVP_PKEY_SET_TYPE_STMT,
  S2N_SKM_CONTRACT_TAC evp_pkey_set_type_contract);;

let S2N_SKM_EVP_PKEY_SET1_TLS_ENCODEDPOINT = prove
 (S2N_SKM_EVP_PKEY_SET1_TLS_ENCODEDPOINT_STMT,
  S2N_SKM_CONTRACT_TAC evp_pkey_set1_tls_encodedpoint_contract);;

let S2N_SKM_EVP_PKEY_CTX_NEW_ID = prove
 (S2N_SKM_EVP_PKEY_CTX_NEW_ID_STMT,
  S2N_SKM_CONTRACT_TAC evp_pkey_ctx_new_id_contract);;

let S2N_SKM_EVP_PKEY_CTX_INIT = prove
 (S2N_SKM_EVP_PKEY_CTX_INIT_STMT,
  S2N_SKM_CONTRACT_TAC evp_pkey_ctx_init_contract);;

let S2N_SKM_EVP_PKEY_CTX_SET_EC_PARAMGEN_CURVE_NID = prove
 (S2N_SKM_EVP_PKEY_CTX_SET_EC_PARAMGEN_CURVE_NID_STMT,
  S2N_SKM_CONTRACT_TAC evp_pkey_ctx_set_ec_paramgen_curve_nid_contract);;

let S2N_SKM_EVP_PKEY_PARAMGEN = prove
 (S2N_SKM_EVP_PKEY_PARAMGEN_STMT,
  S2N_SKM_CONTRACT_TAC evp_pkey_paramgen_contract);;

let S2N_SKM_EVP_PKEY_CTX_FREE = prove
 (S2N_SKM_EVP_PKEY_CTX_FREE_STMT,
  S2N_SKM_CONTRACT_TAC evp_pkey_ctx_free_contract);;

let S2N_SKM_EVP_PKEY_FREE = prove
 (S2N_SKM_EVP_PKEY_FREE_STMT,
  S2N_SKM_CONTRACT_TAC evp_pkey_free_contract);;

let S2N_SKM_MALLOC = prove
 (S2N_SKM_MALLOC_STMT,
  S2N_SKM_CONTRACT_TAC malloc_contract);;

let S2N_SKM_FREE = prove
 (S2N_SKM_FREE_STMT,
  S2N_SKM_CONTRACT_TAC free_contract);;

let S2N_SKM_EVP_PKEY_CTX_NEW = prove
 (S2N_SKM_EVP_PKEY_CTX_NEW_STMT,
  S2N_SKM_CONTRACT_TAC evp_pkey_ctx_new_contract);;

let S2N_SKM_EVP_PKEY_KEYGEN = prove
 (S2N_SKM_EVP_PKEY_KEYGEN_STMT,
  S2N_SKM_CONTRACT_TAC evp_pkey_keygen_contract);;

let S2N_SKM_EVP_PKEY_DERIVE_SET_PEER = prove
 (S2N_SKM_EVP_PKEY_DERIVE_SET_PEER_STMT,
  S2N_SKM_CONTRACT_TAC evp_pkey_derive_set_peer_contract);;

let S2N_SKM_EVP_PKEY_GET1_EC_KEY = prove
 (S2N_SKM_EVP_PKEY_GET1_EC_KEY_STMT,
  S2N_SKM_CONTRACT_TAC evp_pkey_get1_ec_key_contract);;

let S2N_SKM_EVP_PKEY_GET1_TLS_ENCODEDPOINT = prove
 (S2N_SKM_EVP_PKEY_GET1_TLS_ENCODEDPOINT_STMT,
  S2N_SKM_CONTRACT_TAC evp_pkey_get1_tls_encodedpoint_contract);;
