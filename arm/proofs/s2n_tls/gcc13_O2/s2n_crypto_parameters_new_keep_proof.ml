(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_crypto_parameters_new_keep_spec.ml, with the  *)
(* lemmas and tactics of s2n_crypto_parameters_new_proof.ml. The committed   *)
(* theorem says nothing about AWS-LC's region (ka,kl) on the error reports,  *)
(* so the main proof is simulated again (the main part of that file, with    *)
(* its tactics), but the callees are not: the middle part S2N_CPN_MID, the   *)
(* cleanup of a partial struct S2N_CPN_FREE_PART and the theorem of          *)
(* s2n_crypto_parameters_free get keeping variants (xv m' = xv m next to     *)
(* each read of the region in their postconditions, the two ties of xv as    *)
(* hypotheses) without simulation, by instantiating them with decoders gated *)
(* by the X.509 objects: the original decoder at the contents mm with        *)
(* xv mm = xv m (m the contents at the start), a fixed other function at the *)
(* others. Every AWS-LC function keeps its decoder ko or ko', so keeps xv,   *)
(* so the gated decoders meet the same contracts (the lemmas S2N_CPNK_GATE_  *)
(* and S2N_CPNK_GATE0_); a postcondition that a gated decoder is unchanged   *)
(* at an address then forces xv m' = xv m, since outside the gate the        *)
(* decoder differs there from the original one at m:                         *)
(*                                                                           *)
(*  - the middle part, whose contracts create objects (no decoder can be     *)
(*    gated to NONE): the cipher decoder gated at the address 0 only         *)
(*    (s2n_cpnk_g0), where no AEAD contract changes it and every outcome of  *)
(*    the middle part keeps it;                                              *)
(*                                                                           *)
(*  - the two cleanups, whose contracts only free objects: the AEAD decoder  *)
(*    gated to the complement of its values at m, the block and cipher       *)
(*    decoders gated to NONE (s2n_cpnk_ag, s2n_cpnk_bg, s2n_cpnk_cg), at an  *)
(*    address that the postcondition keeps (S2N_CPNK_FRESH2).                *)
(*                                                                           *)
(* The end of each path of the main proof gets the added conjunct from the   *)
(* chain of xv equations of the calls (none on the error reports, which      *)
(* leave the region at m).                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_crypto_parameters_new_keep_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_crypto_parameters_new_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The gated decoders, for the contents m0 at the start.                     *)
(* ------------------------------------------------------------------------- *)

let s2n_cpnk_g0 = new_definition
 `s2n_cpnk_g0 (xv:num->int64->x509_obj option) (m0:num)
              (cipv:num->int64->C option) =
    \mm x. if xv mm = xv m0 \/ ~(x = word 0) then cipv mm x
           else if cipv m0 (word 0) = NONE then SOME(ARB:C) else NONE`;;

let s2n_cpnk_ag = new_definition
 `s2n_cpnk_ag (xv:num->int64->x509_obj option) (m0:num)
              (aeadv:num->int64->(num#byte list)option) =
    \mm x. if xv mm = xv m0 then aeadv mm x
           else if aeadv m0 x = NONE then SOME(0,[]) else NONE`;;

let s2n_cpnk_bg = new_definition
 `s2n_cpnk_bg (xv:num->int64->x509_obj option) (m0:num)
              (blkv:num->int64->num option) =
    \mm x. if xv mm = xv m0 then blkv mm x else NONE`;;

let s2n_cpnk_cg = new_definition
 `s2n_cpnk_cg (xv:num->int64->x509_obj option) (m0:num)
              (cipv:num->int64->C option) =
    \mm x. if xv mm = xv m0 then cipv mm x else NONE`;;

(* ------------------------------------------------------------------------- *)
(* Facts about the gated decoders.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_CPNK_G0_NZ = prove
 (`!(xv:num->int64->x509_obj option) m0 (cipv:num->int64->C option) m x.
     ~(x = word 0) ==> s2n_cpnk_g0 xv m0 cipv m x = cipv m x`,
  SIMP_TAC[s2n_cpnk_g0]);;

let S2N_CPNK_CG_NONE = prove
 (`!(xv:num->int64->x509_obj option) m0 (cipv:num->int64->C option) m x.
     cipv m x = NONE ==> s2n_cpnk_cg xv m0 cipv m x = NONE`,
  REWRITE_TAC[s2n_cpnk_cg] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_CPNK_BG_NONE = prove
 (`!(xv:num->int64->x509_obj option) m0 (blkv:num->int64->num option) m x.
     blkv m x = NONE ==> s2n_cpnk_bg xv m0 blkv m x = NONE`,
  REWRITE_TAC[s2n_cpnk_bg] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_CPNK_AG_NONE = prove
 (`!(xv:num->int64->x509_obj option) m0
    (aeadv:num->int64->(num#byte list)option) m x.
     xv m = xv m0 /\ aeadv m x = NONE
     ==> s2n_cpnk_ag xv m0 aeadv m x = NONE`,
  SIMP_TAC[s2n_cpnk_ag]);;

(* The gate is passed where the X.509 objects are those at m0               *)

let S2N_CPNK_REACH_G0 = prove
 (`!(cipv:num->int64->C option) (xv:num->int64->x509_obj option) m0 m.
     s2n_cpnk_g0 xv m0 cipv m (word 0) = s2n_cpnk_g0 xv m0 cipv m0 (word 0)
     ==> xv m = xv m0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cpnk_g0] THEN
  ASM_CASES_TAC `(xv:num->int64->x509_obj option) m = xv m0` THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THEN ASM_MESON_TAC[]);;

let S2N_CPNK_REACH_AG = prove
 (`!(aeadv:num->int64->(num#byte list)option) (x:int64)
    (xv:num->int64->x509_obj option) m0 m.
     s2n_cpnk_ag xv m0 aeadv m x = s2n_cpnk_ag xv m0 aeadv m0 x
     ==> xv m = xv m0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cpnk_ag] THEN
  ASM_CASES_TAC `(xv:num->int64->x509_obj option) m = xv m0` THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT] THEN ASM_MESON_TAC[]);;

(* An address other than two given ones                                      *)

let S2N_CPNK_FRESH2 = prove
 (`!a b:int64. ?x. ~(x = a) /\ ~(x = b)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `~(word 0:int64 = word 1) /\ ~(word 0:int64 = word 2) /\
                ~(word 1:int64 = word 2)` STRIP_ASSUME_TAC THENL
   [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  ASM_CASES_TAC `word 0:int64 = a \/ word 0:int64 = b` THENL
   [ALL_TAC; EXISTS_TAC `word 0:int64` THEN ASM_MESON_TAC[]] THEN
  ASM_CASES_TAC `word 1:int64 = a \/ word 1:int64 = b` THENL
   [ALL_TAC; EXISTS_TAC `word 1:int64` THEN ASM_MESON_TAC[]] THEN
  EXISTS_TAC `word 2:int64` THEN ASM_MESON_TAC[]);;

(* The frames of the AEAD contracts with the gated decoders                  *)

let S2N_CPNK_AF_G0 = prove
 (`!(aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->L)
    (xv:num->int64->x509_obj option) m0 m xa xb xc m'.
     aead_frame aeadv blkv cipv ko m xa xb xc m' /\ ~(word 0 IN xc) /\
     (!m1 m2. ko m1 = ko m2 ==> xv m1 = xv m2)
     ==> aead_frame aeadv blkv (s2n_cpnk_g0 xv m0 cipv) ko m xa xb xc m'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aead_frame; s2n_cpnk_g0] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(xv:num->int64->x509_obj option) m' = xv m` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:int64` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[]);;

let S2N_CPNK_AF_G = prove
 (`!(aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->L)
    (xv:num->int64->x509_obj option) m0 m xa xb xc m'.
     aead_frame aeadv blkv cipv ko m xa xb xc m' /\
     (!m1 m2. ko m1 = ko m2 ==> xv m1 = xv m2)
     ==> aead_frame (s2n_cpnk_ag xv m0 aeadv) (s2n_cpnk_bg xv m0 blkv)
                    (s2n_cpnk_cg xv m0 cipv) ko m xa xb xc m'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[aead_frame; s2n_cpnk_ag; s2n_cpnk_bg; s2n_cpnk_cg] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(xv:num->int64->x509_obj option) m' = xv m` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN X_GEN_TAC `q:int64` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* The ties of the gated decoders with the digest decoder ko                 *)

let S2N_CPNK_TIE_G0 = prove
 (`!(ko:num->K) (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option)
    (xv:num->int64->x509_obj option) m0.
     (!m1 m2. ko m1 = ko m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. ko m1 = ko m2 ==> xv m1 = xv m2)
     ==> (!m1 m2. ko m1 = ko m2
                  ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                      s2n_cpnk_g0 xv m0 cipv m1 = s2n_cpnk_g0 xv m0 cipv m2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`m1:num`; `m2:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(aeadv:num->int64->(num#byte list)option) m1 = aeadv m2 /\
    (blkv:num->int64->num option) m1 = blkv m2 /\
    (cipv:num->int64->C option) m1 = cipv m2 /\
    (xv:num->int64->x509_obj option) m1 = xv m2`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[s2n_cpnk_g0]);;

let S2N_CPNK_TIE_G = prove
 (`!(ko:num->K) (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option)
    (xv:num->int64->x509_obj option) m0.
     (!m1 m2. ko m1 = ko m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. ko m1 = ko m2 ==> xv m1 = xv m2)
     ==> (!m1 m2. ko m1 = ko m2
                  ==> s2n_cpnk_ag xv m0 aeadv m1 =
                      s2n_cpnk_ag xv m0 aeadv m2 /\
                      s2n_cpnk_bg xv m0 blkv m1 = s2n_cpnk_bg xv m0 blkv m2 /\
                      s2n_cpnk_cg xv m0 cipv m1 = s2n_cpnk_cg xv m0 cipv m2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`m1:num`; `m2:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(aeadv:num->int64->(num#byte list)option) m1 = aeadv m2 /\
    (blkv:num->int64->num option) m1 = blkv m2 /\
    (cipv:num->int64->C option) m1 = cipv m2 /\
    (xv:num->int64->x509_obj option) m1 = xv m2`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[s2n_cpnk_ag; s2n_cpnk_bg; s2n_cpnk_cg]);;

(* ------------------------------------------------------------------------- *)
(* The AEAD contracts with the gated decoders.                               *)
(* ------------------------------------------------------------------------- *)

(* ensures with the postcondition of th weakened to that of the goal         *)

let S2N_CPNK_POST_TAC (th:thm) : tactic =
  MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC (rand(rator(concl th))) THEN
  CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC th];;

(* A contract instance: its antecedent from the assumptions and from tac     *)

let S2N_CPNK_INSTANCE_TAC (vs:term list) (tac:tactic) : tactic =
  MAP_EVERY X_GEN_TAC vs THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL vs) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN tac; ALL_TAC] THEN
  DISCH_THEN(fun th -> S2N_CPNK_POST_TAC th) THEN
  X_GEN_TAC `x:armstate` THEN REWRITE_TAC[];;

let S2N_CPNK_GATE0_CNEW = prove
 (`!f ea el ev sk ka kl (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->L)
    (xv:num->int64->x509_obj option) m0.
     evp_cipher_ctx_new_contract f ea el ev sk ka kl aeadv blkv cipv ko /\
     (!m1 m2. ko m1 = ko m2 ==> xv m1 = xv m2)
     ==> evp_cipher_ctx_new_contract f ea el ev sk ka kl aeadv blkv
          (s2n_cpnk_g0 xv m0 cipv) ko`,
  REPEAT GEN_TAC THEN REWRITE_TAC[evp_cipher_ctx_new_contract] THEN
  STRIP_TAC THEN
  S2N_CPNK_INSTANCE_TAC [`m:num`; `stackpointer:int64`; `returnaddress:int64`]
   ALL_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `r:int64` (X_CHOOSE_THEN `m':num` STRIP_ASSUME_TAC))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`r:int64`; `m':num`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[S2N_CPNK_AF_G0; S2N_CPNK_G0_NZ; NOT_IN_EMPTY; IN_SING]);;

let S2N_CPNK_GATE0_MALLOC = prove
 (`!f ea el ev sk ka kl (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->L)
    (xv:num->int64->x509_obj option) m0.
     openssl_malloc_contract f ea el ev sk ka kl aeadv blkv cipv ko /\
     (!m1 m2. ko m1 = ko m2 ==> xv m1 = xv m2)
     ==> openssl_malloc_contract f ea el ev sk ka kl aeadv blkv
          (s2n_cpnk_g0 xv m0 cipv) ko`,
  REPEAT GEN_TAC THEN REWRITE_TAC[openssl_malloc_contract] THEN
  STRIP_TAC THEN
  S2N_CPNK_INSTANCE_TAC
   [`n:int64`; `m:num`; `stackpointer:int64`; `returnaddress:int64`]
   ALL_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `r:int64` (X_CHOOSE_THEN `m':num` STRIP_ASSUME_TAC))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`r:int64`; `m':num`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[S2N_CPNK_AF_G0; NOT_IN_EMPTY]);;

let S2N_CPNK_GATE0_ZERO = prove
 (`!f ea el ev sk ka kl (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->L)
    (xv:num->int64->x509_obj option) m0.
     evp_aead_ctx_zero_contract f ea el ev sk ka kl aeadv blkv cipv ko /\
     (!m1 m2. ko m1 = ko m2 ==> xv m1 = xv m2)
     ==> evp_aead_ctx_zero_contract f ea el ev sk ka kl aeadv blkv
          (s2n_cpnk_g0 xv m0 cipv) ko`,
  REPEAT GEN_TAC THEN REWRITE_TAC[evp_aead_ctx_zero_contract] THEN
  STRIP_TAC THEN
  S2N_CPNK_INSTANCE_TAC
   [`ctx:int64`; `n:num`; `m:num`; `stackpointer:int64`;
    `returnaddress:int64`] ALL_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m':num` STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[S2N_CPNK_AF_G0; NOT_IN_EMPTY]);;

let S2N_CPNK_GATE0_CFREE = prove
 (`!f ea el ev sk ka kl (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->L)
    (xv:num->int64->x509_obj option) m0.
     evp_cipher_ctx_free_contract f ea el ev sk ka kl aeadv blkv cipv ko /\
     (!m1 m2. ko m1 = ko m2 ==> xv m1 = xv m2)
     ==> evp_cipher_ctx_free_contract f ea el ev sk ka kl aeadv blkv
          (s2n_cpnk_g0 xv m0 cipv) ko`,
  REPEAT GEN_TAC THEN REWRITE_TAC[evp_cipher_ctx_free_contract] THEN
  STRIP_TAC THEN
  S2N_CPNK_INSTANCE_TAC
   [`ctx:int64`; `m:num`; `stackpointer:int64`; `returnaddress:int64`]
   (FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    ASM_CASES_TAC `ctx:int64 = word 0` THEN ASM_SIMP_TAC[S2N_CPNK_G0_NZ]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m':num` STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[S2N_CPNK_AF_G0; S2N_CPNK_G0_NZ; NOT_IN_EMPTY; IN_SING]);;

let S2N_CPNK_GATE_CFREE = prove
 (`!f ea el ev sk ka kl (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->L)
    (xv:num->int64->x509_obj option) m0.
     evp_cipher_ctx_free_contract f ea el ev sk ka kl aeadv blkv cipv ko /\
     (!m1 m2. ko m1 = ko m2 ==> xv m1 = xv m2)
     ==> evp_cipher_ctx_free_contract f ea el ev sk ka kl
          (s2n_cpnk_ag xv m0 aeadv) (s2n_cpnk_bg xv m0 blkv)
          (s2n_cpnk_cg xv m0 cipv) ko`,
  REPEAT GEN_TAC THEN REWRITE_TAC[evp_cipher_ctx_free_contract] THEN
  STRIP_TAC THEN
  S2N_CPNK_INSTANCE_TAC
   [`ctx:int64`; `m:num`; `stackpointer:int64`; `returnaddress:int64`]
   (FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    REWRITE_TAC[s2n_cpnk_cg] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m':num` STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[S2N_CPNK_AF_G; S2N_CPNK_CG_NONE]);;

let S2N_CPNK_GATE_AFREE = prove
 (`!f ea el ev sk ka kl (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->L)
    (xv:num->int64->x509_obj option) m0.
     evp_aead_ctx_free_contract f ea el ev sk ka kl aeadv blkv cipv ko /\
     (!m1 m2. ko m1 = ko m2 ==> xv m1 = xv m2)
     ==> evp_aead_ctx_free_contract f ea el ev sk ka kl
          (s2n_cpnk_ag xv m0 aeadv) (s2n_cpnk_bg xv m0 blkv)
          (s2n_cpnk_cg xv m0 cipv) ko`,
  REPEAT GEN_TAC THEN REWRITE_TAC[evp_aead_ctx_free_contract] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`ctx:int64`; `m:num`; `stackpointer:int64`; `returnaddress:int64`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `~(ctx:int64 = word 0)
                ==> (xv:num->int64->x509_obj option) m = xv m0`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    REWRITE_TAC[s2n_cpnk_bg] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ctx:int64`; `m:num`; `stackpointer:int64`; `returnaddress:int64`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    REWRITE_TAC[s2n_cpnk_ag; s2n_cpnk_bg] THEN
    ASM_CASES_TAC `(xv:num->int64->x509_obj option) m = xv m0` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  DISCH_THEN(fun th -> S2N_CPNK_POST_TAC th) THEN
  X_GEN_TAC `x:armstate` THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m':num` STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(ctx:int64 = word 0)
                ==> (xv:num->int64->x509_obj option) m' = xv m0`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(xv:num->int64->x509_obj option) m' = xv m` SUBST1_TAC
    THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `xv:num->int64->x509_obj option`)) (concl th)))
      THEN ASM_MESON_TAC[S2N_CPN_AEAD_KO];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ASM_MESON_TAC[S2N_CPNK_AF_G; S2N_CPNK_AG_NONE; S2N_CPNK_BG_NONE]);;

(* ------------------------------------------------------------------------- *)
(* The keeping variant of a callee statement: the decoder xv as its last     *)
(* variable, the ties of xv with ko and ko' added to its hypotheses, and     *)
(* xv m' = xv m next to each read (memory :> bytes(ka,kl)) s = m' of its     *)
(* postcondition with m' a variable other than m.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CPNK_KEEPIFY stmt =
  let vs,bod = strip_forall stmt in
  let ant,ens = dest_imp bod in
  let f,args = strip_comb ens in
  let arm,pre,post,frame = match args with
      [a;b;c;d] -> a,b,c,d | _ -> failwith "S2N_CPNK_KEEPIFY" in
  let m = find (fun v -> fst(dest_var v) = "m") vs in
  let xv = `xv:num->int64->x509_obj option` in
  let s,pbody = dest_abs post in
  let rd = vsubst [s,`s:armstate`]
    `read (memory :> bytes(ka:int64,kl:num)) s` in
  let rec ins tm =
    match tm with
      Comb(Comb(Const("=",_),l),r) when l = rd && is_var r && r <> m ->
        mk_conj(tm,mk_eq(mk_comb(xv,r),mk_comb(xv,m)))
    | Comb(a,b) -> mk_comb(ins a,ins b)
    | Abs(v,b) -> mk_abs(v,ins b)
    | _ -> tm in
  let ties = `(!m1 m2. (ko:num->K) m1 = ko m2
                       ==> (xv:num->int64->x509_obj option) m1 = xv m2) /\
              (!m1 m2. (ko':num->L) m1 = ko' m2
                       ==> (xv:num->int64->x509_obj option) m1 = xv m2)` in
  list_mk_forall(vs @ [xv],
    mk_imp(mk_conj(ant,ties),
           list_mk_comb(f,[arm;pre;mk_abs(s,ins pbody);frame])));;

(* ------------------------------------------------------------------------- *)
(* The ends of the derivations: the X.509 objects of the region at the state *)
(* s from the gated decoder that the outcome keeps, then the gates removed   *)
(* from the facts and the goal proved from them.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_CPNK_KAVAL (asl,w) =
  let rd = `read (memory :> bytes(ka:int64,kl:num)) s` in
  rand(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = rd)
                      asl)));;

let S2N_CPNK_REACHED_TAC (defs:thm list) (tac:tactic) : tactic =
  W(fun (asl,w as g) ->
    let mv = S2N_CPNK_KAVAL g in
    let xvt = `xv:num->int64->x509_obj option` in
    SUBGOAL_THEN (mk_eq(mk_comb(xvt,mv),mk_comb(xvt,`m:num`)))
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE(defs @ [ETA_AX; th])) THEN
                ASSUME_TAC th) THENL
     [tac; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN
    W(fun (asl,w) ->
      if is_exists w then
        let vs = fst(strip_exists w)
        and fvs = freesl(map (concl o snd) asl) in
        if forall (fun v -> mem v fvs) vs then MAP_EVERY EXISTS_TAC vs
        else S2N_CPN_EXISTS_MATCH_TAC
      else ALL_TAC) THEN
    ASM_REWRITE_TAC[]);;

(* The middle part: the cipher decoder gated at 0, kept there                *)

let S2N_CPNK_REACH0_TAC =
  S2N_CPNK_REACHED_TAC [s2n_cpnk_g0]
   (MATCH_MP_TAC S2N_CPNK_REACH_G0 THEN
    EXISTS_TAC `cipv:num->int64->C option` THEN
    FIRST
     [FIRST_ASSUM(fun th -> ACCEPT_TAC(AP_THM th `word 0:int64`));
      FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
                            ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
                            ASM_REWRITE_TAC[] THEN NO_TAC)]);;

(* The cleanups: the AEAD decoder gated, kept at an address other than a, b  *)

let S2N_CPNK_REACHAG_TAC (a:term) (b:term) =
  S2N_CPNK_REACHED_TAC [s2n_cpnk_ag; s2n_cpnk_bg; s2n_cpnk_cg]
   (X_CHOOSE_THEN `y:int64` STRIP_ASSUME_TAC
     (ISPECL [a;b] S2N_CPNK_FRESH2) THEN
    MATCH_MP_TAC S2N_CPNK_REACH_AG THEN
    MAP_EVERY EXISTS_TAC
     [`aeadv:num->int64->(num#byte list)option`; `y:int64`] THEN
    FIRST_ASSUM(fun th -> MP_TAC(SPEC `y:int64` th) THEN
                          ANTS_TAC THENL
                           [ASM_REWRITE_TAC[];
                            DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]));;

(* ------------------------------------------------------------------------- *)
(* The keeping variant of the middle part.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_CPNK_MID_STMT = S2N_CPNK_KEEPIFY S2N_CPN_MID_STMT;;

let S2N_CPNK_MID = prove
 (S2N_CPNK_MID_STMT,
  let vs = fst(strip_forall S2N_CPN_MID_STMT) in
  let ilist = map (fun v ->
    if v = `cipv:num->int64->C option`
    then `s2n_cpnk_g0 (xv:num->int64->x509_obj option) (m:num)
                      (cipv:num->int64->C option)`
    else v) vs in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL ilist S2N_CPN_MID) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST (map (fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC)
               [S2N_CPNK_GATE0_CNEW; S2N_CPNK_GATE0_MALLOC;
                S2N_CPNK_GATE0_ZERO; S2N_CPNK_GATE0_CFREE;
                S2N_CPNK_TIE_G0]);
    ALL_TAC] THEN
  DISCH_THEN(fun th -> S2N_CPNK_POST_TAC th) THEN
  X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THENL
   [DISJ1_TAC; DISJ2_TAC THEN DISJ1_TAC; DISJ2_TAC THEN DISJ2_TAC] THEN
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN S2N_CPNK_REACH0_TAC);;

(* ------------------------------------------------------------------------- *)
(* The keeping variant of s2n_crypto_parameters_free (its theorem).          *)
(* ------------------------------------------------------------------------- *)

let S2N_CPNK_GATED_ILIST vs =
  map (fun v ->
    if v = `aeadv:num->int64->(num#byte list)option`
    then `s2n_cpnk_ag (xv:num->int64->x509_obj option) (m:num)
                      (aeadv:num->int64->(num#byte list)option)`
    else if v = `blkv:num->int64->num option`
    then `s2n_cpnk_bg (xv:num->int64->x509_obj option) (m:num)
                      (blkv:num->int64->num option)`
    else if v = `cipv:num->int64->C option`
    then `s2n_cpnk_cg (xv:num->int64->x509_obj option) (m:num)
                      (cipv:num->int64->C option)`
    else v) vs;;

let S2N_CPNK_GATED_ANTS_TAC =
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST (map (fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC)
             [S2N_CPNK_GATE_CFREE; S2N_CPNK_GATE_AFREE; S2N_CPNK_TIE_G] @
         [REWRITE_TAC[s2n_cpnk_ag; s2n_cpnk_bg; s2n_cpnk_cg] THEN
          ASM_REWRITE_TAC[] THEN NO_TAC]);;

let S2N_CPNK_FREE_STMT =
  S2N_CPNK_KEEPIFY
   S2N_CRYPTO_PARAMETERS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let S2N_CPNK_FREE = prove
 (S2N_CPNK_FREE_STMT,
  let vs = fst(strip_forall
    S2N_CRYPTO_PARAMETERS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL (S2N_CPNK_GATED_ILIST vs)
    S2N_CRYPTO_PARAMETERS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ANTS_TAC THENL [S2N_CPNK_GATED_ANTS_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) = `h':H`)) THEN
  DISCH_THEN(fun th -> S2N_CPNK_POST_TAC th) THEN
  X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `pp:int64 = word 0 \/ p:int64 = word 0` THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN S2N_CPNK_REACHAG_TAC `ac1:int64` `ac2:int64`);;

(* ------------------------------------------------------------------------- *)
(* The keeping variant of the cleanup of a partial struct.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_CPNK_FREE_PART_STMT = S2N_CPNK_KEEPIFY (concl S2N_CPN_FREE_PART);;

let S2N_CPNK_FREE_PART = prove
 (S2N_CPNK_FREE_PART_STMT,
  let vs = fst(strip_forall(concl S2N_CPN_FREE_PART)) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL (S2N_CPNK_GATED_ILIST vs) S2N_CPN_FREE_PART) THEN
  ANTS_TAC THENL [S2N_CPNK_GATED_ANTS_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> S2N_CPNK_POST_TAC th) THEN
  X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  S2N_CPNK_REACHAG_TAC `word 0:int64` `word 0:int64`);;

(* ------------------------------------------------------------------------- *)
(* The main proof: that of s2n_crypto_parameters_new_proof.ml with the       *)
(* keeping callees, the ties among the assumptions and the X.509 objects of  *)
(* the region at the end of each path from the chain of xv equations of the  *)
(* calls (none on the error reports, whose region is m).                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CPNK_MID_TH = S2N_CPN_CALLEE 1168 S2N_CPNK_MID;;

let S2N_CPNK_FREE_TH =
  S2N_CPN_CALLEE 1168 (REWRITE_RULE[s2n_hmac_ctxs_gcc13_O2] S2N_CPNK_FREE);;

let S2N_CPNK_FREEP_TH = S2N_CPN_CALLEE 1168 S2N_CPNK_FREE_PART;;

let S2N_CPNK_MID_TAC ex k =
  S2N_CPN_SIMA_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_CPNK_MID_TH)
   ["p", `p:int64`; "mds", `mds:num->int64`;
    "H", `H:num->byte list->byte list`; "HL", `HL:num->num`; "m", `m:num`;
    "pc", `pc:num`; "stackpointer", `stackpointer:int64`;
    "tga", `tga:int64`; "mcf", `mcf:int64`; "msf", `msf:int64`;
    "mmf", `mmf:int64`; "nwf", `nwf:int64`; "dif", `dif:int64`;
    "mdf", `mdf:int64`; "duf", `duf:int64`; "szf", `szf:int64`;
    "fnf", `fnf:int64`; "xff", `xff:int64`; "cpf", `cpf:int64`;
    "cnf", `cnf:int64`; "mlf", `mlf:int64`; "zf", `zf:int64`;
    "cff", `cff:int64`; "sk", `sk:num`; "ka", `ka:int64`; "kl", `kl:num`;
    "mdr", `mdr:num->int64->num->byte list->bool`; "ko", `ko:num->K`;
    "aeadv", `aeadv:num->int64->(num#byte list)option`;
    "blkv", `blkv:num->int64->num option`;
    "cipv", `cipv:num->int64->C option`; "ko'", `ko':num->L`;
    "tlsb", `tlsb:int64`; "ea", `ea:int64`; "el", `el:num`;
    "ev", `ev:num`; "xv", `xv:num->int64->x509_obj option`] k;;

let S2N_CPNK_FREE_TAC ex k =
  W(fun (asl,w) ->
    let s = rand w in
    let pp = `word_add stackpointer (word 1200):int64` in
    let lv = S2N_CPN_MEMVAL asl pp s in
    if lv = `word 0:int64` then
      S2N_CPN_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
                       S2N_CPN_FREE_NULL)
       ["pp", pp; "pc", `pc:num`; "returnaddress", `read X30 s`;
        "stackpointer", `read SP s`] k
    else
      let v k = S2N_CPN_MEMVAL asl (S2N_CPN_PADDR k) s in
      let common =
        [`pc:num`; `read X30 s`; `stackpointer:int64`;
         `regions:(int64#num)list`; `align:num`;
         `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
         `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`;
         `sk:num`; `tga:int64`; `msf:int64`; `fcf:int64`; `cff:int64`;
         `aff:int64`; `ka:int64`; `kl:num`;
         `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
         `aeadv:num->int64->(num#byte list)option`;
         `blkv:num->int64->num option`; `cipv:num->int64->C option`;
         `ko':num->L`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
         `xv:num->int64->x509_obj option`] in
      let mcur = `read (memory :> bytes(ka,kl)) s` in
      S2N_CPN_LIST_EXPAND_TAC THEN S2N_CPN_LIVE_FREE_H1_TAC THEN
      (if v 56 = `word(pc + 1017680):int64` then
         S2N_CPN_SUB_TAC (ex,S2N_CPNK_FREE_TH)
          ([pp; `p:int64`] @
           map v [8; 16; 24; 32; 88; 144; 200; 256; 520; 576; 632; 688] @
           [mcur; `h1:H`; `cont:int64#num->num`;
            `(free:H->int64->H) h1 p`] @ common) k THEN
         REPEAT S2N_CPN_COND_TAC
       else
         S2N_CPN_SUB_TAC (ex,S2N_CPNK_FREEP_TH)
          ([pp; `p:int64`] @
           map v [56; 112; 168; 224; 88; 144; 200; 256;
                  488; 544; 600; 656; 520; 576; 632; 688] @
           [mcur; `h1:H`; `cont:int64#num->num`] @ common) k));;

let S2N_CPNK_MAIN_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`new_params:int64`; `v0:int64`; `h:H`; `cont:int64#num->num`;
    `p:int64`; `h1:H`; `mds:num->int64`; `H:num->byte list->byte list`;
    `HL:num->num`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 1232 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `mcf:int64`;
    `nwf:int64`; `fcf:int64`; `dif:int64`; `mdf:int64`; `duf:int64`;
    `szf:int64`; `fnf:int64`; `xff:int64`; `cpf:int64`; `cnf:int64`;
    `mlf:int64`; `zf:int64`; `cff:int64`; `aff:int64`; `ka:int64`;
    `kl:num`; `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko':num->L`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `xv:num->int64->x509_obj option`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS;
              WORD_RULE `word_sub (word_add (x:int64) (word 1232)) (word 64) =
                         word_add x (word 1168)`] THEN
  DISCH_THEN(fun th0 ->
    let th,ties = CONJ_PAIR th0 in
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let mc,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    MAP_EVERY ASSUME_TAC (CONJUNCTS ties) THEN
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC model THEN ASSUME_TAC mc THEN ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;

(* The added conjunct at the end of a path: the contents of the region and   *)
(* the chain of xv equations of the calls                                    *)

let S2N_CPNK_XV_END_TAC =
  W(fun (asl,w) ->
    let xvt = `xv:num->int64->x509_obj option` in
    let rdth tm =
      snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = tm) asl) in
    let eqs = mapfilter (fun (_,th) ->
      let c = concl th in
      if is_eq c && is_comb(lhand c) && rator(lhand c) = xvt &&
         is_comb(rand c) && rator(rand c) = xvt then th else fail()) asl in
    let chain_tac = (REWRITE_TAC eqs THEN NO_TAC) ORELSE MESON_TAC eqs in
    if is_exists w then
      let _,bod = dest_exists w in
      let th = rdth(lhand(lhand bod)) in
      EXISTS_TAC (rand(concl th)) THEN
      CONJ_TAC THENL [ACCEPT_TAC th; chain_tac]
    else
      REWRITE_TAC[rdth(rand(lhand w))] THEN chain_tac);;

(* The added conjunct, wherever the tactics before have put it among the     *)
(* conjuncts of the postcondition, proved and rewritten to T                 *)

let S2N_CPNK_XV_SPLIT_TAC =
  W(fun (asl,w) ->
    let rdka t =
      match t with
        Comb(Comb(Const("read",_),c),_) ->
          c = `memory :> bytes(ka:int64,kl:num)`
      | _ -> false in
    let is_xv c =
      (is_exists c &&
       (let _,b = dest_exists c in
        is_conj b && is_eq(lhand b) && rdka(lhand(lhand b)))) ||
      (is_eq c && is_comb(lhand c) &&
       rator(lhand c) = `xv:num->int64->x509_obj option` &&
       rdka(rand(lhand c))) in
    let c = find is_xv (conjuncts w) in
    SUBGOAL_THEN c (fun th -> REWRITE_TAC[th]) THENL
     [S2N_CPNK_XV_END_TAC; ALL_TAC]);;

let S2N_CPNK_FINAL2_TAC =
  W(fun (asl,w) -> S2N_CPN_ALLOC_FINAL_TAC (rand w)) THEN
  S2N_CPNK_XV_SPLIT_TAC THEN ASM_REWRITE_TAC[];;

let S2N_CPNK_OK_MAIN_END_TAC =
  W(fun (asl,w) -> S2N_CPN_ALLOC_FINAL_TAC (rand w)) THEN
  S2N_CPNK_XV_SPLIT_TAC THEN
  S2N_CPN_THAW_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  S2N_CPN_EXISTS_MATCH_TAC THEN S2N_CPN_LIST_EXPAND_TAC THEN
  ASM_REWRITE_TAC[];;

let S2N_CPNK_FAIL_MAIN_END_TAC =
  W(fun (asl,w) -> S2N_CPN_ALLOC_FINAL_TAC (rand w)) THEN
  S2N_CPNK_XV_SPLIT_TAC THEN
  S2N_CPN_FAIL_AWS_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  S2N_CPN_EXISTS_MATCH_TAC THEN ASM_REWRITE_TAC[];;

let S2N_CPNK_BLOCK_END_TAC =
  W(fun (asl,w) ->
    if exists (fun (_,th) -> is_forall(concl th) &&
         (let (v,b) = dest_forall(concl th) in
          type_of v = `:armstate` && is_imp b && is_eq(lhand b) &&
          lhand(lhand b) = mk_comb(`read (memory :> bytes(p:int64,952))`,v)))
         asl
    then S2N_CPNK_OK_MAIN_END_TAC else S2N_CPNK_FAIL_MAIN_END_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CRYPTO_PARAMETERS_NEW_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CRYPTO_PARAMETERS_NEW_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CRYPTO_PARAMETERS_NEW_GCC13_O2_EXEC in
  S2N_CPNK_MAIN_SETUP_TAC THEN
  (* A NULL new_params: the error report *)
  ASM_CASES_TAC `new_params:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    S2N_CPN_PREP2_TAC THEN S2N_CPN_RUN2 [] THEN S2N_CPNK_FINAL2_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~(new_params:int64 = word 0)`] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(new_params:int64 = word 0)`)) THEN
    REWRITE_TAC[ASSUME `~(new_params:int64 = word 0)`] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))) THEN
  (* A pointer already there: the error report *)
  ASM_CASES_TAC `v0:int64 = word 0` THENL
   [ALL_TAC;
    REWRITE_TAC[ASSUME `~(v0:int64 = word 0)`] THEN
    S2N_CPN_PREP2_TAC THEN S2N_CPN_RUN2 [] THEN S2N_CPNK_FINAL2_TAC] THEN
  ASM_CASES_TAC `p:int64 = word 0` THENL
   [(* The allocation fails *)
    REWRITE_TAC[ASSUME `v0:int64 = word 0`; ASSUME `p:int64 = word 0`] THEN
    S2N_CPN_ALLOC_PREP_TAC THEN S2N_CPN_RUN2 [] THEN S2N_CPNK_FINAL2_TAC;
    ALL_TAC] THEN
  (* The new block: the middle part and the cleanup *)
  REWRITE_TAC[ASSUME `v0:int64 = word 0`; ASSUME `~(p:int64 = word 0)`] THEN
  S2N_CPN_BLOCK_PREP_TAC THEN
  S2N_CPN_RUN2
   [layout "s2n_blob_zero", S2N_CPN_BZ_TAC ex;
    402144, S2N_CPNK_MID_TAC ex;
    layout "s2n_crypto_parameters_free", S2N_CPNK_FREE_TAC ex] THEN
  S2N_CPNK_BLOCK_END_TAC);;
