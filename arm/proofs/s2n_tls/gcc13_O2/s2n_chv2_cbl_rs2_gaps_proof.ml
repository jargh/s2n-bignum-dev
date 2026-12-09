(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The gaps of the callbacks of the ClientHello, proved from the invariant   *)
(* of the landing D1b-xiv: the facts that the statements of                  *)
(* s2n_chv2_cbl_gaps_spec.ml and s2n_chv2_cbl_rs2_spec.ml assume.            *)
(*                                                                           *)
(*  S2N_CHV2_GAP_APV   the actual protocol version at the entry is 0 or 34:  *)
(*                     before the first hello it is 0 (the first conjunct of *)
(*                     s2n_int_fresh), after it 34 (the conjunct for the     *)
(*                     states with a hello in the trace, same definition);   *)
(*  S2N_CHV2_GAP_RENEG the renegotiation bit of the byte at 2056 is clear    *)
(*                     (s2n_cfg_ok, every state);                            *)
(*  S2N_CHV2_GAP_KP    the pointer to the KEM preferences of the policy is   *)
(*                     not NULL (s2n_cfg_rel) and the 32 bytes that it       *)
(*                     points to lie in the image or in its data segment     *)
(*                     (the last region of s2n_pol_regions, a static object, *)
(*                     s2n_pol_static).                                      *)
(* The thunks of the assumed statements are rebound to the proved theorems:  *)
(* LOAD THIS FILE BEFORE s2n_chv2_cbl_aux_proof.ml and s2n_chv2_cbl_proof.ml *)
(* (their tactics call the thunks), as for s2n_chv2_kt_inst_gaps_proof.ml,   *)
(* which this file needs for the tactics that introduce the invariant        *)
(* (S2N_KT_G_START). The gaps S2N_CHV2_GAP_ACT and S2N_CHV2_GAP_SN of the    *)
(* old summary S2N_KT_RS stay assumed: the lemmas for S2N_KT_RS2 do not use  *)
(* them.                                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_gaps_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_cbl_gaps_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_cbl_rs2_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The actual protocol version: 0 before the first hello, 34 after it.       *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_GAP_APV_TAC =
  S2N_KT_G_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_cfg_ok;
                  s2n_srv_int_core; s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 c0e 163 1 = val(actual0:byte)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `163`; `1`; `s:armstate`]
      S2N_KT_G_BYTES_SUB) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                    ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM S2N_KT_G_VAL_BYTE8] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) = []` THENL
   [DISJ1_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_imp(concl th) &&
         lhand(concl th) =
          `FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
             (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) = []` &&
         can (find_term (fun t -> t = `actual0:byte`)) (concl th)
      then MP_TAC(MP th (ASSUME
        `FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
           (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) = []`))
      else NO_TAC) THEN
    DISCH_THEN(fun th ->
      MP_TAC(find (fun t -> concl t = `actual0:byte = word 0`)
                  (CONJUNCTS th))) THEN
    DISCH_THEN(MP_TAC o AP_TERM `val:byte->num`) THEN
    ASM_REWRITE_TAC[VAL_WORD_0];
    DISJ2_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_imp(concl th) &&
         lhand(concl th) =
          `~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
             (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) = [])` &&
         rand(concl th) = `actual0:byte = word 34`
      then MP_TAC(MP th (ASSUME
        `~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
           (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) = [])`))
      else NO_TAC) THEN
    DISCH_THEN(MP_TAC o AP_TERM `val:byte->num`) THEN
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV];;

let S2N_CHV2_GAP_APV =
  let th = prove(S2N_CHV2_GAP_APV_STMT, S2N_CHV2_GAP_APV_TAC) in
  fun () -> th;;

(* ------------------------------------------------------------------------- *)
(* The renegotiation bit is clear.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_GAP_RENEG_TAC =
  S2N_KT_G_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_cfg_ok;
                  s2n_srv_int_core; s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN
   `word(s2n_elp_bytes_gcc13_O2 c0e s2n_connection__handshake__renegotiation
          1):byte =
    read (memory :> bytes8 (word_add conn
            (word s2n_connection__handshake__renegotiation))) (s:armstate)`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `2056`; `1`;
                  `s:armstate`] S2N_KT_G_BYTES_SUB) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                    ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM S2N_KT_G_VAL_BYTE8; WORD_VAL];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `~bit 3 (read (memory :> bytes8 (word_add conn
         (word 2056))) (s:armstate))` then ACCEPT_TAC th else NO_TAC);;

let S2N_CHV2_GAP_RENEG =
  let th = prove(S2N_CHV2_GAP_RENEG_STMT, S2N_CHV2_GAP_RENEG_TAC) in
  fun () -> th;;

(* ------------------------------------------------------------------------- *)
(* The KEM preferences of the policy: not NULL, in the image or its data.    *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_GAP_KP_TAC =
  S2N_KT_G_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_cfg_rel;
                  s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `~(read (memory :> bytes64 (word_add (if override:int64
           = word 0 then cpolicy:int64 else override) (word 16)))
           (s:armstate) = word 0)` then ACCEPT_TAC th else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_policy_of (conn:int64) (s:armstate) =
          (if override:int64 = word 0 then cpolicy:int64 else override)`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_policy_of; LET_DEF; LET_END_DEF] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. MEM r (s2n_pol_regions (conn:int64) (s:armstate))
        ==> (SND r = 0 \/ (~(FST r = word 0) /\
             EX (contained r) [word pc,846976; word(pc + 1016080),205832]))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `s2n_pol_static pc (conn:int64) (s:armstate)` then
        MP_TAC(CONJUNCT1(REWRITE_RULE[s2n_pol_static] th)) else NO_TAC) THEN
    REWRITE_TAC[ALL_MEM] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `MEM (s2n_fp_blk (read (memory :> bytes64 (word_add
           (if override:int64 = word 0 then cpolicy:int64 else override)
           (word 16))) (s:armstate)) 32)
        (s2n_pol_regions (conn:int64) s)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND; MEM] THEN
    ASM_REWRITE_TAC[PAIR_EQ; MEM]; ALL_TAC] THEN
  FIRST_ASSUM(fun st ->
    if is_forall(concl st) then
      FIRST_ASSUM(fun mem ->
        if is_comb(concl mem) && rator(concl mem) =
             `MEM (s2n_fp_blk (read (memory :> bytes64 (word_add
               (if override:int64 = word 0 then cpolicy:int64 else override)
               (word 16))) (s:armstate)) 32)`
        then
          MP_TAC(MP (SPEC `s2n_fp_blk (read (memory :> bytes64 (word_add
               (if override:int64 = word 0 then cpolicy:int64 else override)
               (word 16))) (s:armstate)) 32` st) mem)
        else NO_TAC)
    else NO_TAC) THEN
  REWRITE_TAC[s2n_fp_blk; FST; SND] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[s2n_cdx_env_gcc13_O2; EX] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN MESON_TAC[];;

let S2N_CHV2_GAP_KP =
  let th = prove(S2N_CHV2_GAP_KP_STMT, S2N_CHV2_GAP_KP_TAC) in
  fun () -> th;;
