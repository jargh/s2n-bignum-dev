(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the statement of s2n_hsl_ch_kex_spec.ml. The client curve not    *)
(* NULL (the key share was kept: kind 3) gives the share of the key from the *)
(* closure facts of the callbacks; the client curve NULL gives peer = 0, and *)
(* then either the hello has no share for the group chosen, or it has a      *)
(* legal share that is not valid (H_ACC), which is the exit class X4 of the  *)
(* first hello (H_RETRY excludes the second).                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_kex_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The shares of a hello and their groups.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HCX_MEM_FST = prove
 (`!(g:int16) (ks:(int16#byte list)list).
     tls_mem_fst g ks <=> ?k. MEM (g,k) ks`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_mem_fst; MEM];
    SPEC_TAC(`h:int16#byte list`,`h:int16#byte list`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int16`; `b:byte list`] THEN
    REWRITE_TAC[tls_mem_fst; MEM; PAIR_EQ] THEN
    ASM_REWRITE_TAC[] THEN
    EQ_TAC THENL
     [STRIP_TAC THENL
       [EXISTS_TAC `b:byte list` THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `k:byte list` THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `k:byte list` STRIP_ASSUME_TAC) THENL
       [DISJ1_TAC THEN ASM_REWRITE_TAC[];
        DISJ2_TAC THEN EXISTS_TAC `k:byte list` THEN ASM_REWRITE_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* The client key and the group chosen (S2N_HCC_KEX).                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HCC_KEX = prove
 (S2N_HCC_KEX_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["SH";"K1";"K2";"ECV";"CASE3";"LEG";"ACC";"RETRY"] (CONJUNCTS th)))
      THEN
  ABBREV_TAC `cur = read (memory :> bytes64
     (word_add conn (word (s2n_connection__kex_params__client_ecc_evp_params +
                           s2n_ecc_evp_params__negotiated_curve)))) s` THEN
  ABBREV_TAC `peer = read (memory :> bytes64
     (word_add conn (word (s2n_connection__kex_params__client_ecc_evp_params +
                           s2n_ecc_evp_params__evp_pkey)))) s` THEN
  ABBREV_TAC `curp = read (memory :> bytes64
     (word_add conn (word (s2n_connection__kex_params__server_ecc_evp_params +
                           s2n_ecc_evp_params__negotiated_curve)))) s` THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_CASES_TAC `cur = word 0:int64` THENL
   [
    USE_THEN "K1" (fun k1 -> LABEL_TAC "PZ" (MP k1 (ASSUME `cur = word
      0:int64`))) THEN
    ASM_CASES_TAC `ms:(byte list)list = []` THENL
     [ALL_TAC;
      USE_THEN "RETRY" (fun r -> FIRST_ASSUM(fun ne -> MP_TAC(MP r ne))) THEN
      ASM_REWRITE_TAC[]] THEN
    ASM_CASES_TAC `tls_has_share ch (read (memory :> bytes16 curp) s)` THENL
     [
      DISJ1_TAC THEN
      REWRITE_TAC[tls_exit_ch] THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC
        THEN
      DISJ1_TAC THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISJ2_TAC THEN REWRITE_TAC[tls_x4] THEN
      USE_THEN "ACC" (fun acc -> LABEL_TAC "ACC0" (MP acc (ASSUME `cur = word
        0:int64`))) THEN
      USE_THEN "SH" (fun sh -> USE_THEN "ACC0" (fun a0 ->
        LABEL_TAC "ACC1" (REWRITE_RULE[sh; tls_opt_ex; GSYM EX_MEM;
          EXISTS_PAIR_THM] a0))) THEN
      FIRST_ASSUM(fun th -> if concl th = `tls_has_share ch (read (memory :>
        bytes16 curp) s)`
        then LABEL_TAC "HAS" th else failwith "no") THEN
      CONJ_TAC THENL
       [USE_THEN "HAS" (fun h -> USE_THEN "SH" (fun sh ->
          MP_TAC(REWRITE_RULE[tls_has_share; sh; tls_opt_has; S2N_HCX_MEM_FST]
            h))) THEN
        DISCH_THEN(X_CHOOSE_THEN `k:byte list` (LABEL_TAC "MEMK")) THEN
        USE_THEN "SH" (fun sh ->
          REWRITE_TAC[sh; tls_opt_ex; GSYM EX_MEM; EXISTS_PAIR_THM]) THEN
        MAP_EVERY EXISTS_TAC [`read (memory :> bytes16 curp) s`; `k:byte list`]
          THEN
        CONJ_TAC THENL
         [CONJ_TAC THENL
           [USE_THEN "LEG" ACCEPT_TAC;
            DISCH_TAC THEN
            USE_THEN "ACC1" (fun a -> USE_THEN "LEG" (fun leg -> USE_THEN
              "MEMK" (fun mk ->
              MP_TAC(REWRITE_RULE[NOT_EXISTS_THM; DE_MORGAN_THM] a) THEN
              DISCH_THEN(MP_TAC o SPECL [`read (memory :> bytes16 curp) s`;
                `k:byte list`]) THEN
              ASM_REWRITE_TAC[])))];
          USE_THEN "MEMK" ACCEPT_TAC];
        USE_THEN "ACC0" ACCEPT_TAC];
      DISJ2_TAC THEN REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[]];
    USE_THEN "K2" (fun k2 -> MP_TAC(MP k2 (ASSUME `~(cur = word 0:int64)`)))
      THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "PNZ")
      (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `k:byte list`
        (fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
          (zip ["JLT";"CURJ";"MEMJ";"KVJ"] (CONJUNCTS th)))))) THEN
    USE_THEN "CASE3" (fun c3 ->
      LABEL_TAC "CP" (MP c3 (ASSUME `~(cur = word 0:int64)`))) THEN
    USE_THEN "ECV" (fun ecv -> LABEL_TAC "ECVJ" (MP (SPEC `j:num` ecv) (ASSUME
      `j < nc`))) THEN
    SUBGOAL_THEN `read (memory :> bytes16 curp) s = (eids:num->int16) j`
      (LABEL_TAC "GRP") THENL
     [USE_THEN "CP" (fun cp -> USE_THEN "CURJ" (fun cj -> USE_THEN "ECVJ" (fun
       ev ->
        REWRITE_TAC[cp; cj] THEN ACCEPT_TAC(CONJUNCT1 ev))));
      ALL_TAC] THEN
    DISJ2_TAC THEN REPEAT CONJ_TAC THENL
     [
      DISCH_TAC THEN USE_THEN "PNZ" (fun p -> POP_ASSUM(fun e ->
        MP_TAC(REWRITE_RULE[p] e) THEN REWRITE_TAC[]));
      USE_THEN "GRP" (fun g -> REWRITE_TAC[g]) THEN REWRITE_TAC[tls_has_share]
        THEN
      USE_THEN "SH" (fun sh -> REWRITE_TAC[sh; tls_opt_has; S2N_HCX_MEM_FST])
        THEN
      USE_THEN "PNZ" (fun p -> REWRITE_TAC[p]) THEN
      EXISTS_TAC `k:byte list` THEN USE_THEN "MEMJ" ACCEPT_TAC;
      DISCH_TAC THEN
      USE_THEN "SH" (fun sh -> REWRITE_TAC[sh; tls_opt_all]) THEN
      REWRITE_TAC[GSYM EX_MEM; EXISTS_PAIR_THM] THEN
      MAP_EVERY EXISTS_TAC [`(eids:num->int16) j`; `k:byte list`] THEN
      CONJ_TAC THENL
       [USE_THEN "KVJ" (fun kvj -> USE_THEN "ECVJ" (fun ev -> USE_THEN "GRP"
         (fun g ->
          REWRITE_TAC[g; REWRITE_RULE[CONJUNCT2 ev] kvj; s2n_kex_pub])));
        USE_THEN "MEMJ" ACCEPT_TAC]]]);;
