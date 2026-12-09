(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE WIPE OF THE SECRETS AT THE END OF THE HANDSHAKE IN THE TAIL OF        *)
(* s2n_negotiate_impl: the lift S2N_IMR_CLEAN of                             *)
(* s2n_negotiate_impl_tail_spec.ml (the call of s2n_tls13_secrets_clean).    *)
(*                                                                           *)
(* The callee, for a connection with a TLS 1.3 version (above 33), zeroes    *)
(* the first hl bytes of the slots of the extract secret, of the client's    *)
(* early secret and of the client's and the server's handshake secrets (hl   *)
(* the length of the digests of the PRF of the stored cipher suite) and      *)
(* sets the type of the extract secret to 0; it writes nothing else of the   *)
(* connection. The lift takes the head invariant at the end of the handshake *)
(* (the trace is complete, nothing is in flight, nothing is pending in       *)
(* handshake.io) to the invariant s2n_imt_done: the part of the invariant    *)
(* that does not read the window of the callee (s2n_imt_kc) is kept, by the  *)
(* transfer lemmas of the zone of the window (S2N_IMT_CLEAN_BLIND: the       *)
(* zone has the slots from the offset 184 to 376 and the type of the extract *)
(* secret as holes); the secrets are those of the invariant between calls    *)
(* (S2N_IMT_SECRETS_AFTER: the slots that are wiped are zeros, the others    *)
(* are those that the invariant before the call gave, in the window form or  *)
(* wiped already); the application keys follow from the AEAD contexts and    *)
(* the record layer of the kept part (S2N_IMT_KEYS_OF).                      *)
(*                                                                           *)
(* The hypothesis left is the callee statement.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_tail_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_secrets_clean_spec.ml";;

(* ---- the zone of the window of s2n_tls13_secrets_clean and its table ---- *)
let imt_clean_cp = `[(0,184); (376,196); (576,3704)]:(num#num)list`;;
let imt_clean_k =
  `[word 0:int64,4096; word pc,846976; word(pc + 1016080),205832;
    ka:int64,kl:num; io:int64,iol:num]`;;
let imt_clean_sel = `[1632;1672;1712;1752;1816]:num list`;;
let (imt_clean_tbl, imt_clean_extra, imt_clean_tie, imt_clean_unc) =
  imt_build_table false imt_clean_cp imt_clean_k imt_clean_sel;;
let () =
  if sort (<) imt_clean_unc <>
     sort (<) ["s2n_int_secrets (SECRETS)"; "s2n_drv_secrets (SECRETS)"]
  then failwith "the zone of the window of the wipe: the uncovered parts";;

(* the slots that the call does not wipe *)
let imt_kept_slots = new_definition
 `imt_kept_slots (conn:int64) (hl:num) : (int64#num)list =
    [word_add conn (word s2n_tls13_secret_client_app),hl;
     word_add conn (word s2n_tls13_secret_server_app),hl;
     word_add conn (word s2n_tls13_secret_resumption),hl;
     word_add conn (word s2n_tls13_secret_exporter),hl;
     word_add conn (word s2n_connection__handshake__server_finished),hl;
     word_add conn (word s2n_connection__handshake__client_finished),hl]`;;

let S2N_IMT_BYTELIST_KEEP = prove
 (`!(a:int64) n (s:armstate) (s':armstate).
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
     ==> read (memory :> bytelist(a,n)) s' = read (memory :> bytelist(a,n)) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; S2N_IMT_BYTELIST_READ] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* the slots that the call does not wipe, at the end of the handshake *)
let S2N_IMT_DRV_KEPT = prove
 (`!P (conn:int64) ss ms (s:armstate) H c hl.
     tls_nfin ms = 2 /\ tls_sent_sh ms /\ s2n_drv_secrets P conn ss ms s /\
     H = tls_p_H P /\ c = tls_ms_suite ms /\ hl = tls_suite_hl c
     ==> read (memory :> bytelist
           (word_add conn (word s2n_tls13_secret_server_app),hl)) s =
         tls_s_ap_secret H c ss (tls_ms_to_sfin ms) /\
         read (memory :> bytelist
           (word_add conn (word s2n_tls13_secret_client_app),hl)) s =
         tls_c_ap_secret H c ss (tls_ms_to_sfin ms) /\
         read (memory :> bytelist
           (word_add conn (word s2n_tls13_secret_exporter),hl)) s =
         tls_exp_master H c ss (tls_ms_to_sfin ms) /\
         read (memory :> bytelist
           (word_add conn (word s2n_tls13_secret_resumption),hl)) s =
         tls_res_master H c ss ms /\
         read (memory :> bytelist
           (word_add conn (word s2n_connection__handshake__server_finished),
            hl)) s =
         tls_finished_key H c (tls_s_hs_secret H c ss (tls_sh_prefix ms)) /\
         read (memory :> bytelist
           (word_add conn (word s2n_connection__handshake__client_finished),
            hl)) s =
         tls_finished_key H c (tls_c_hs_secret H c ss (tls_sh_prefix ms))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `s2n_drv_secrets P conn ss ms (s:armstate)` THEN
  REWRITE_TAC[s2n_drv_secrets] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_int_secrets; s2n_rel_secrets; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[s2n_tls13_secret_slot_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `tls_nfin ms = 2`;
                              ASSUME `tls_sent_sh ms`; ARITH]) THEN
  ASM_REWRITE_TAC[]);;

(* the secrets after the wiping: the slots of the call are zeros, the others *)
(* are those that the invariant before the call (window form) gave           *)
let S2N_IMT_SECRETS_AFTER = prove
 (`!P (conn:int64) ss ms (s:armstate) (s':armstate) H c hl.
     tls_nfin ms = 2 /\ tls_sent_sh ms /\ s2n_drv_secrets P conn ss ms s /\
     H = tls_p_H P /\ c = tls_ms_suite ms /\ hl = tls_suite_hl c /\
     s2n_agree (imt_kept_slots conn hl) s s' /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__secrets__extract_secret_type))) s' = word 0 /\
     read (memory :> bytes(word_add conn (word s2n_tls13_secret_extract),hl))
       s' = 0 /\
     read (memory :> bytes(word_add conn (word s2n_tls13_secret_client_early),
                           hl)) s' = 0 /\
     read (memory :> bytes(word_add conn (word s2n_tls13_secret_client_hs),
                           hl)) s' = 0 /\
     read (memory :> bytes(word_add conn (word s2n_tls13_secret_server_hs),
                           hl)) s' = 0
     ==> s2n_int_secrets P conn ss ms s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `conn:int64`; `ss:byte list`;
                `ms:(byte list)list`; `s:armstate`; `H:tls_hashf`;
                `c:int16`; `hl:num`] S2N_IMT_DRV_KEPT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  UNDISCH_TAC `s2n_agree (imt_kept_slots conn hl) s s'` THEN
  REWRITE_TAC[s2n_agree; imt_kept_slots; ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun th' ->
    ASSUME_TAC(MATCH_MP S2N_IMT_BYTELIST_KEEP th')) (CONJUNCTS th)) THEN
  ASSUME_TAC(MATCH_MP S2N_IMT_ZERO_BYTES (ASSUME
    `read (memory :> bytes(word_add conn (word s2n_tls13_secret_extract),hl))
       s' = 0`)) THEN
  ASSUME_TAC(MATCH_MP S2N_IMT_ZERO_BYTES (ASSUME
    `read (memory :> bytes(word_add conn
       (word s2n_tls13_secret_client_hs),hl)) s' = 0`)) THEN
  ASSUME_TAC(MATCH_MP S2N_IMT_ZERO_BYTES (ASSUME
    `read (memory :> bytes(word_add conn
       (word s2n_tls13_secret_server_hs),hl)) s' = 0`)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_int_secrets; s2n_rel_secrets; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[s2n_tls13_secret_slot_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM(ASSUME `c = tls_ms_suite ms`);
              GSYM(ASSUME `hl = tls_suite_hl c`);
              GSYM(ASSUME `H = tls_p_H P`)] THEN
  ASM_REWRITE_TAC[ARITH; VAL_WORD_0]);;

(* the live blocks (conn,4280) and (sec,952) are in regions, and apart      *)
let S2N_IMT_CL_BLOCKS_TAC =
  SUBGOAL_THEN `EX (contained (conn:int64,4280)) regions` ASSUME_TAC THENL
   [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`;
                  `h:H`; `s:armstate`; `conn:int64`; `4280`]
                 S2N_IMW_LIVE_REGION) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (sec:int64,952)) regions` ASSUME_TAC THENL
   [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`;
                  `h:H`; `s:armstate`; `sec:int64`; `952`]
                 S2N_IMW_LIVE_REGION) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (conn:int64,4280) (sec:int64,952)`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`;
                  `h:H`; `s:armstate`] S2N_NEGW_LIVE_PAIRWISE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`(live:H->(int64#num)list) h`; `(conn:int64,4280)`;
                  `(sec:int64,952)`] S2N_HSL_PAIRWISE_NONOV) THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC];;

(* the facts of the antecedent of s2n_tls13_secrets_clean about regions *)
let S2N_IMT_CL_NOV_TAC =
  S2N_IMT_CL_BLOCKS_TAC THEN
  imt_block_nov_tac `EX (contained (conn:int64,4280)) regions` THEN
  imt_block_nov_tac `EX (contained (sec:int64,952)) regions` THEN
  SUBGOAL_THEN `contained (word_sub (stackpointer:int64) (word 112),112)
                  (word_sub stackpointer (word(sk + n)),sk + n)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_STACK_SUB THEN CONJ_TAC THENL
     [UNDISCH_TAC `240 <= n` THEN ARITH_TAC;
      MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `sk + n <= val(stackpointer:int64)` THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(fun cont -> if concl cont =
    `contained (word_sub (stackpointer:int64) (word 112),112)
               (word_sub stackpointer (word(sk + n)),sk + n)`
    then imt_sub_tac cont else NO_TAC) THEN
  SUBGOAL_THEN `contained (sec:int64,8) (sec,952)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`sec:int64`; `0`; `8`; `952`] S2N_HSL_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_ASSUM(fun cont -> if concl cont = `contained (sec:int64,8) (sec,952)`
    then imt_sub_tac cont else NO_TAC) THEN
  SUBGOAL_THEN `contained (word 0:int64,1) (word 0:int64,4096)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_ASSUM(fun cont -> if concl cont =
    `contained (word 0:int64,1) (word 0:int64,4096)`
    then imt_sub_tac cont else NO_TAC) THEN
  FIRST_ASSUM(fun cont -> if concl cont =
    `contained (word_add (cs:int64) (word 96),4)
               (word (pc + 1016080):int64,205832)`
    then imt_sub_tac cont else NO_TAC);;

(* ---- the frame of the wipe: the bytes outside its window ---- *)
let S2N_IMT_CL_AGREE = prove
 (`!(sp:int64) (tlsb:int64) (conn:int64) sk n (s:armstate) s'.
     112 <= sk + n /\ sk + n < 2 EXP 64 /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r)
        [word_sub sp (word 112),112; word_add conn (word 184),192;
         word_add conn (word 572),4; tlsb,36])) s s'
     ==> !a. ALL (nonoverlapping (a,1))
              [word_sub sp (word(sk + n)),sk + n; tlsb,36;
               word_add conn (word 184),192; word_add conn (word 572),4]
             ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    check (fun th -> has_const_named "ALL" (concl th))) THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nonoverlapping (a:int64,1)
                  (word_sub (sp:int64) (word 112),112)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMT_NOV_SYM THEN MATCH_MP_TAC S2N_IMT_SUB_NOV THEN
    EXISTS_TAC `(word_sub (sp:int64) (word(sk + n)),sk + n)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_HSL_STACK_SUB THEN ASM_ARITH_TAC;
      MATCH_MP_TAC S2N_IMT_NOV_SYM THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`[word_sub (sp:int64) (word 112),112;
                   word_add (conn:int64) (word 184),192;
                   word_add conn (word 572),4; tlsb:int64,36]`;
                 `a:int64`; `s:armstate`; `s':armstate`]
                (CONJUNCT2(CONJUNCT2 S2N_HSL_FRAME_KEEP))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[]; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_IMT_CLEAN_BLIND_STMT =
  let (vs,hs) = imt_vs_hyps in
  let hs3 = [el 0 hs; el 1 hs; el 2 hs] in
  let kc = s2n_imr_fit vs (mk_comb(imt_kc_txt,`s:armstate`)) in
  let agr = s2n_imr_fit vs
   `s2n_agree (imt_kept_slots conn
      (tls_suite_hl (tls_ms_suite (tls_ev_msgs (tls_g_tr g))))) s s'` in
  let kcj = s2n_imr_fit vs (mk_abs(`s':armstate`,
              mk_conj(mk_comb(imt_kc_txt,`s':armstate`),agr))) in
  let w = s2n_imr_fit vs
   `[word_sub stackpointer (word(sk + n)),sk + n;
     tlsb,libs2n_tls_size; word_add conn (word 184),192;
     word_add conn (word 572),4]` in
  let concl_ = s2n_imr_fit vs
    (list_mk_comb(`s2n_hsl_blind`,[kcj; w; `s:armstate`])) in
  list_mk_forall(vs,mk_imp(list_mk_conj (hs3 @ [kc]),concl_));;
let () = if frees S2N_IMT_CLEAN_BLIND_STMT <> []
         then failwith "S2N_IMT_CLEAN_BLIND_STMT: frees";;

(* ---- stages of the proof of the blindness of the kept parts (CLEAN) ---- *)
let imt_cl_unfold_tac : tactic =
  negw_fl_unfold "s2n_imt_kc" [s2n_imt_kc] THEN
  negw_fl_unfold "s2n_drv_mem" [s2n_drv_mem];;

let imt_cl_env_tac : tactic =
  blind_mem_tac THEN
  MP_TAC(SPEC_ALL S2N_NEGW_ZONE_APART2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  MP_TAC(SPEC_ALL S2N_IKH_ENV_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC];;

let imt_cl_intro_tac : tactic =
  REWRITE_TAC[s2n_hsl_blind] THEN X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  BETA_TAC;;

let imt_clean_z = vsubst [imt_clean_cp,`CP:(num#num)list`;
                          imt_clean_k,`K:(int64#num)list`];;
let imt_clean_cpb =
  imt_clean_z `ALL (\p. FST p + SND p <= s2n_connection_size) CP`;;
let imt_cl_hb0 = `FILTER (\b. ~(MEM b ([]:(int64#num)list)))
                    ((live:H->(int64#num)list) (h:H))`;;

(* the stack window and the thread-local block are apart from the zone *)
let imt_cl_zf2_tac : tactic =
  SUBGOAL_THEN imt_clean_cpb ASSUME_TAC THENL
   [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN
   (imt_clean_z `s2n_ikh_zf (conn:int64) CP K (FILTER (\b. ~(MEM b
       ([]:(int64#num)list))) ((live:H->(int64#num)list) (h:H)))
       [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
        tlsb:int64,(libs2n_tls_size:num)]`) ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
       `conn:int64`; imt_clean_cp; imt_clean_k; `live:H->(int64#num)list`;
       `h:H`; `[]:(int64#num)list`;
       `[word_sub (stackpointer:int64) (word(sk + n)),sk + n;
         tlsb:int64,(libs2n_tls_size:num)]`] S2N_IKH_ZF_OLD) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th ->
          if negw_has_head "s2n_zf" th
          then MP_TAC(REWRITE_RULE[s2n_zf; ALL] th) THEN
               REWRITE_TAC[s2n_zf; ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
          else NO_TAC);
        FIRST_ASSUM(fun th ->
          if is_comb(concl th) && ikh_head_is "ALL" (concl th) &&
             can (find_term (fun t -> t = `blocked:int64`)) (concl th) &&
             ikh_has_const "nonoverlapping" (concl th)
          then MP_TAC(REWRITE_RULE[ALL] th) THEN
               REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]
          else NO_TAC);
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[ALL; MEM; s2n_negw_known] THEN CONV_TAC NUM_REDUCE_CONV];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* the two fields of the connection that the call writes are apart from the *)
(* zone                                                                     *)
let imt_cl_field_tac (wk:int) (wn:int) : tactic =
  SUBGOAL_THEN
   (imt_clean_z (subst [mk_small_numeral wk,`184`; mk_small_numeral wn,`192`]
     `ALL (nonoverlapping (word_add (conn:int64) (word 184),192))
        (s2n_ikh_zone conn CP K (FILTER (\b. ~(MEM b ([]:(int64#num)list)))
          ((live:H->(int64#num)list) (h:H))))`)) ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; imt_clean_cp; imt_clean_k;
       `live:H->(int64#num)list`; `h:H`; `[]:(int64#num)list`;
       mk_small_numeral wk; mk_small_numeral wn] S2N_IKH_ZF_FIELD) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV;
        CONV_TAC NUM_REDUCE_CONV;
        FIRST_ASSUM(fun th ->
          if negw_has_head "PAIRWISE" th then ACCEPT_TAC th else NO_TAC);
        FIRST_ASSUM(fun th ->
          if aconv (concl th) `MEM (conn:int64,s2n_connection_size)
              ((live:H->(int64#num)list) (h:H))` then ACCEPT_TAC th
          else NO_TAC);
        FIRST_ASSUM(MP_TAC o check (fun th -> match concl th with
            Comb(Comb(Const("ALL",_),
                 Abs(_,Comb(Comb(Const("nonoverlapping",_),_),_))),_)
              -> true | _ -> false)) THEN
        REWRITE_TAC[s2n_negw_known]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let imt_clean_sel = `[1632;1672;1712;1752;1816]:num list`;;

(* the whole window apart from the zone; the agreement outside it *)
let imt_cl_win_tac : tactic =
  SUBGOAL_THEN
   (imt_clean_z `s2n_ikh_zf (conn:int64) CP K (FILTER (\b. ~(MEM b
      ([]:(int64#num)list))) ((live:H->(int64#num)list) (h:H)))
      [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
       tlsb:int64,(libs2n_tls_size:num);
       word_add (conn:int64) (word 184),192;
       word_add conn (word 572),4]`) ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if negw_has_head "s2n_ikh_zf" th
      then MP_TAC(REWRITE_RULE[s2n_ikh_zf; ALL] th) else NO_TAC) THEN
    REWRITE_TAC[s2n_ikh_zf; ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_negw_agree [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
      tlsb:int64,(libs2n_tls_size:num);
      word_add (conn:int64) (word 184),192;
      word_add conn (word 572),4] (s:armstate) (s':armstate)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_negw_agree] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC];;

(* the package of the facts about the blocks, and the stuffers *)
let imt_cl_pkg_tac : tactic =
  SUBGOAL_THEN
   (imt_clean_z `s2n_ikh_pkg (conn:int64) CP K (FILTER (\b. ~(MEM b
      ([]:(int64#num)list))) ((live:H->(int64#num)list) (h:H)))
      [1632;1672;1712;1752;1816] (pc:num) (ka:int64) (kl:num) (cfg:tls_cfg)
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (s:armstate)`)
     ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `cfg:tls_cfg`;
        `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`; `conn:int64`;
        imt_clean_cp; imt_clean_k; `live:H->(int64#num)list`; `h:H`;
        `[]:(int64#num)list`; imt_clean_sel; `s:armstate`] S2N_IKH_PKG_OF) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun hp -> if negw_has_head "s2n_int_heap" hp
                    then ACCEPT_TAC hp else NO_TAC);
        REWRITE_TAC[MEM]; REWRITE_TAC[MEM]; REWRITE_TAC[MEM];
        REWRITE_TAC[ALL];
        REWRITE_TAC[s2n_ikh_apart; ALL]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_int_hio" th
    then MP_TAC(MATCH_MP S2N_IKH_HIO_FACTS th) THEN STRIP_TAC
    else NO_TAC) THEN
  SUBGOAL_THEN `s2n_iwf_bufs (conn:int64) (live:H->(int64#num)list) (h:H)
                  (s:armstate)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if negw_has_head "s2n_int_bufs" th
      then MP_TAC(REWRITE_RULE[S2N_IWF_BUFS_SPLIT] th) THEN STRIP_TAC
           THEN FIRST_ASSUM ACCEPT_TAC
      else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_hsl_int_bufs_nohio (conn:int64)
                  (live:H->(int64#num)list) (h:H) (s:armstate)`
    ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if negw_has_head "s2n_int_bufs" th
      then MP_TAC(REWRITE_RULE[S2N_HSL_INT_BUFS_SPLIT] th) THEN STRIP_TAC
           THEN FIRST_ASSUM ACCEPT_TAC
      else NO_TAC);
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_iwf_bufs" th
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (CONV_RULE (DEPTH_CONV NUM_ADD_CONV)
              (REWRITE_RULE [s2n_iwf_bufs; ALL; LET_DEF; LET_END_DEF] th)))
    else NO_TAC) THEN
  SUBGOAL_THEN `ALL (\hb:int64#num. ~(FST hb = word 0)) ([]:(int64#num)list)`
    ASSUME_TAC THENL [REWRITE_TAC[ALL]; ALL_TAC] THEN
  ASSUME_TAC(SPEC `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`
               S2N_IMT_MS_CH_SID_LEN);;

(* the slots that the call does not wipe are in the zone of its window *)
let S2N_IMT_KEPT_ZC = prove
 (`!(conn:int64) (L:(int64#num)list) hl pc (ka:int64) kl (io:int64) iol.
     hl <= 48
     ==> s2n_ikh_zc conn [(0,184); (376,196); (576,3704)]
           [word 0:int64,4096; word pc,846976; word(pc + 1016080),205832;
            ka,kl; io,iol] L (imt_kept_slots conn hl)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[imt_kept_slots; S2N_IKH_ZC_CONS; S2N_IKH_ZC_NIL] THEN
  REPEAT CONJ_TAC THEN DISJ2_TAC THEN MATCH_MP_TAC S2N_IKH_ZONE_CONN THEN
  REWRITE_TAC[EX; FST; SND] THEN ASM_ARITH_TAC);;

let imt_clean_tie_th = match imt_clean_tie with Some th -> th
                       | None -> failwith "imt_clean_tie";;
let imt_cl_final =
  imt_final_tac imt_clean_tbl imt_clean_extra imt_clean_tie_th;;


(* the kept slots agree: the zone lemma and the agreement outside the window *)
let imt_cl_agree_tac : tactic =
  MP_TAC(ISPECL [`conn:int64`; imt_clean_cp; imt_clean_k;
    `FILTER (\b. ~(MEM b ([]:(int64#num)list)))
       ((live:H->(int64#num)list) (h:H))`;
    `[word_sub (stackpointer:int64) (word(sk + n)),sk + n;
      tlsb:int64,(libs2n_tls_size:num);
      word_add (conn:int64) (word 184),192; word_add conn (word 572),4]`;
    `imt_kept_slots (conn:int64)
       (tls_suite_hl (tls_ms_suite (tls_ev_msgs (tls_g_tr g))))`;
    `s:armstate`; `s':armstate`] S2N_IKH_ZC_AGREE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> if negw_has_head "s2n_ikh_zf" th &&
         can (find_term (fun t -> t = `word_add (conn:int64) (word 572)`))
           (concl th) then ACCEPT_TAC th
         else NO_TAC);
      MP_TAC(SPECL [`conn:int64`;
        `FILTER (\b. ~(MEM b ([]:(int64#num)list)))
           ((live:H->(int64#num)list) (h:H))`;
        `tls_suite_hl (tls_ms_suite (tls_ev_msgs (tls_g_tr g)))`;
        `pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`]
        S2N_IMT_KEPT_ZC) THEN
      REWRITE_TAC[S2N_IMT_HL_LE];
      FIRST_ASSUM(fun th -> if negw_has_head "s2n_negw_agree" th &&
         can (find_term (fun t -> t = `word_add (conn:int64) (word 572)`))
           (concl th) then ACCEPT_TAC th
         else NO_TAC)];
    DISCH_THEN ACCEPT_TAC];;

let imt_cl_final2 : tactic = fun (asl,w) ->
  (if has_const_named "s2n_agree" w then imt_cl_agree_tac
   else imt_cl_final) (asl,w);;

let S2N_IMT_CLEAN_BLIND = prove(S2N_IMT_CLEAN_BLIND_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN imt_cl_unfold_tac THEN imt_cl_env_tac THEN
  imt_cl_intro_tac THEN imt_cl_zf2_tac THEN imt_cl_field_tac 184 192 THEN
  imt_cl_field_tac 572 4 THEN imt_cl_win_tac THEN imt_cl_pkg_tac THEN
  REWRITE_TAC[s2n_imt_kc; s2n_drv_mem] THEN REPEAT CONJ_TAC THEN
  imt_cl_final2);;

(* ---- the lift of s2n_tls13_secrets_clean ---- *)
let s2n_imt_clean_thm =
  SPECL [`conn:int64`; `sec:int64`; `cs:int64`; `alg:int32`; `ver:byte`;
         `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
         `imp "__tls_get_addr":int64`; `imp "memset":int64`; `tlsb:int64`;
         `ea:int64`; `el:num`; `ev:num`]
        S2N_TLS13_SECRETS_CLEAN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_IMT_CLEAN_INTRO_TAC =
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))
  THEN S2N_IMW_ENV_TAC THEN
  GHOST_INTRO_TAC `sec:int64`
    `read (memory :> bytes64 (word_add conn (word s2n_connection__secure)))`
  THEN
  GHOST_INTRO_TAC `cs:int64`
    `read (memory :> bytes64
       (word_add sec (word s2n_crypto_parameters__cipher_suite)))` THEN
  GHOST_INTRO_TAC `alg:int32`
    `read (memory :> bytes32 (word_add cs (word s2n_cipher_suite__prf_alg)))`
  THEN
  GHOST_INTRO_TAC `ver:byte`
    `read (memory :> bytes8
       (word_add conn (word s2n_connection__actual_protocol_version)))`;;

(* ---- the facts about the connection at the end of the handshake ---- *)
let S2N_IMT_END_FACTS = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg (conn:int64) recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate) HL
    (sec:int64) (cs:int64) (alg:int32) (ver:byte).
     tls_in_done P cfg g /\ tls_g_fl g = [] /\
     s2n_imt_kc pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     s2n_hash_sizes_law HL /\
     nonoverlapping (word 0:int64,4096)
                    (word(pc + libs2n_data),libs2n_data_size) /\
     read (memory :> bytes64
       (word_add conn (word s2n_connection__secure))) s = sec /\
     read (memory :> bytes64
       (word_add sec (word s2n_crypto_parameters__cipher_suite))) s = cs /\
     read (memory :> bytes32
       (word_add cs (word s2n_cipher_suite__prf_alg))) s = alg /\
     read (memory :> bytes8
       (word_add conn (word s2n_connection__actual_protocol_version))) s = ver
     ==> tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2 /\
         tls_sent_sh (tls_ev_msgs (tls_g_tr g)) /\
         ver = word 34 /\ ~(sec = word 0) /\ ~(cs = word 0) /\
         contained (cs,s2n_cipher_suite_size)
                   (word(pc + libs2n_data),libs2n_data_size) /\
         contained (word_add cs (word s2n_cipher_suite__prf_alg),4)
                   (word(pc + libs2n_data),libs2n_data_size) /\
         (val alg = 4 \/ val alg = 5) /\
         EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 =
         tls_suite_hl (tls_ms_suite (tls_ev_msgs (tls_g_tr g))) /\
         MEM (conn,s2n_connection_size) (live h) /\
         MEM (sec,s2n_crypto_parameters_size) (live h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_imt_kc" th
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (REWRITE_RULE[ASSUME `tls_g_fl g = []`; APPEND_NIL]
             (REWRITE_RULE[s2n_imt_kc; s2n_drv_mem] th)))
    else NO_TAC) THEN
  ASSUME_TAC(MATCH_MP TLS_IN_DONE_NFIN (ASSUME `tls_in_done P cfg g`)) THEN
  ASSUME_TAC(MATCH_MP S2N_IMT_IN_DONE_SENT_SH
               (ASSUME `tls_in_done P cfg g`)) THEN
  SUBGOAL_THEN `~(sec:int64 = word 0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`P:tls_prims`; `ka:int64`; `kl:num`;
                  `aeadv:num->int64->(num#byte list)option`;
                  `blkv:num->int64->num option`; `cipv:num->int64->C option`;
                  `conn:int64`; `tls_ev_msgs (tls_g_tr g)`; `tls_g_ss g`;
                  `s:armstate`] S2N_IMT_SEC_NONNULL) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `conn:int64`; `s:armstate`; `sec:int64`; `cs:int64`]
               S2N_IMT_SUITE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`cfg:tls_cfg`; `conn:int64`; `tls_ev_msgs (tls_g_tr g)`;
                `s:armstate`; `sec:int64`; `cs:int64`; `alg:int32`;
                `HL:num->num`] S2N_IMT_PRF_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];
                  DISCH_THEN(fun th ->
                    MAP_EVERY ASSUME_TAC (CONJUNCTS th))] THEN
  SUBGOAL_THEN `ver:byte = word 34` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      hsl_is_app "s2n_srv_fields_in" th)) THEN
    REWRITE_TAC[s2n_srv_fields_in; LET_DEF; LET_END_DEF] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) &&
      lhand(concl th) = `tls_sent_sh (tls_ev_msgs (tls_g_tr g))`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> hsl_is_app "s2n_srv_heap" th)) THEN
  REWRITE_TAC[s2n_srv_heap; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the facts of the head at the end of the handshake, with the ghosts *)
let S2N_IMT_CL_FACTS_TAC =
  FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_drv_head" th
    then STRIP_ASSUME_TAC(REWRITE_RULE[S2N_IMT_HEAD_SPLIT] th)
    else NO_TAC) THEN
  MP_TAC(s2n_imw_spec S2N_IMT_END_FACTS ["P",imwP]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

(* the secrets at s' from the callee's postcondition and the kept slots *)
let S2N_IMT_CL_SECRETS_TAC =
  SUBGOAL_THEN `33 < val (ver:byte)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
      lhand(concl th) = `33 < val (ver:byte)`
    then MP_TAC(MP th (ASSUME `33 < val (ver:byte)`)) else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if concl th =
    `EL (val (alg:int32)) s2n_hmac_digest_sizes_gcc13_O2 =
     tls_suite_hl (tls_ms_suite (tls_ev_msgs (tls_g_tr g)))`
    then REWRITE_TAC[th] else NO_TAC) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [imwP; `conn:int64`; `tls_g_ss g`;
                `tls_ev_msgs (tls_g_tr g)`; `s:armstate`; `s':armstate`;
                `tls_p_H (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps)`;
                `tls_ms_suite (tls_ev_msgs (tls_g_tr g))`;
                `tls_suite_hl (tls_ms_suite (tls_ev_msgs (tls_g_tr g)))`]
         S2N_IMT_SECRETS_AFTER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC;
           FIRST_ASSUM(fun th -> if hsl_is_app "s2n_drv_secrets" th
             then ACCEPT_TAC th else NO_TAC)];
    DISCH_TAC];;

(* the application keys at s' *)
let S2N_IMT_CL_KEYS_TAC =
  FIRST_ASSUM(fun th ->
    if hsl_is_app "s2n_imt_kc" th && rand(concl th) = `s':armstate`
    then STRIP_ASSUME_TAC(MATCH_MP S2N_IMT_KC_KEYS_PARTS th) else NO_TAC) THEN
  MP_TAC(SPECL [imwP; `aeadv:num->int64->(num#byte list)option`; `ka:int64`;
                `kl:num`; `blkv:num->int64->num option`;
                `cipv:num->int64->C option`; `conn:int64`;
                `tls_g_tr g`; `tls_g_ri g`; `tls_g_ro g`; `tls_g_ss g`;
                `s':armstate`] S2N_IMT_KEYS_OF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC];;

let S2N_IMT_CL_ANT_TAC =
  X_GEN_TAC `s:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN
  S2N_IMT_CL_FACTS_TAC THEN S2N_IMT_CL_NOV_TAC THEN S2N_IMT_GOT_TAC THEN
  S2N_IMT_ANT_END_TAC;;

(* the pieces of the connection that the call writes: in the block of the *)
(* connection, which is a live block and in the regions                    *)
let imt_cl_f1 = `word_add (conn:int64) (word 184),192`;;
let imt_cl_f2 = `word_add (conn:int64) (word 572),4`;;

let S2N_IMT_CL_PIECES_TAC =
  SUBGOAL_THEN `EX (contained (conn:int64,4280)) ((live:H->(int64#num)list)
    (h:H))` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(conn:int64,4280)` THEN
    ASM_REWRITE_TAC[CONTAINED_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `contained (word_add (conn:int64) (word 184),192) (conn,4280)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `contained (word_add (conn:int64) (word 572),4) (conn,4280)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MAP_EVERY (fun piece ->
    SUBGOAL_THEN
      (mk_comb(mk_comb(`EX:((int64#num)->bool)->(int64#num)list->bool`,
                  mk_comb(`contained:(int64#num)->(int64#num)->bool`, piece)),
                  `(live:H->(int64#num)list) (h:H)`)) ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSL_EX_CONTAINED_SUB THEN
      EXISTS_TAC `(conn:int64,4280)` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
      (mk_comb(mk_comb(`EX:((int64#num)->bool)->(int64#num)list->bool`,
                  mk_comb(`contained:(int64#num)->(int64#num)->bool`, piece)),
                  `regions:(int64#num)list`)) ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HSL_EX_CONTAINED_SUB THEN
      EXISTS_TAC `(conn:int64,4280)` THEN CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> if concl th =
           `EX (contained (conn:int64,4280)) regions` then ACCEPT_TAC th
           else NO_TAC);
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC]) [imt_cl_f1; imt_cl_f2];;

(* the frame of the callee as regions, and the bytes outside its window *)
let S2N_IMT_CL_FRAME_AGREE_TAC =
  SUBGOAL_THEN
   `(MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r)
       [word_sub (stackpointer:int64) (word 112),112;
        word_add (conn:int64) (word 184),192; word_add conn (word 572),4;
        tlsb:int64,36])) s s'` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if hsl_is_c_frame th then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `tlsb:int64`; `conn:int64`; `sk:num`;
                `n:num`; `s:armstate`; `s':armstate`] S2N_IMT_CL_AGREE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `240 <= n` THEN ARITH_TAC;
      MP_TAC(ISPEC `stackpointer:int64` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `sk + n <= val(stackpointer:int64)` THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_TAC];;

(* the kept parts at s' and the kept slots, from the blindness lemma *)
let S2N_IMT_CL_BLIND_TAC =
  MP_TAC(s2n_imw_spec S2N_IMT_CLEAN_BLIND ["P",imwP; "s",`s:armstate`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_TAC] THEN
  hsl_with_asm hsl_is_agree (fun ag ->
    FIRST_ASSUM(fun bth -> if hsl_is_app "s2n_hsl_blind" bth then
      MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
        (MP (SPEC `s':armstate` (REWRITE_RULE[s2n_hsl_blind] bth)) ag))
      else NO_TAC)) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

(* heap_repr h s' and the bytes (ea,el) *)
let imt_cl_w' = `[word_sub (stackpointer:int64) (word 112),112;
                  word_add (conn:int64) (word 184),192;
                  word_add conn (word 572),4; tlsb:int64,36]`;;

let S2N_IMT_CL_COMMON_TAC =
  FIRST_ASSUM(fun cont -> if concl cont =
    `contained (word_add (conn:int64) (word 184),192) (conn,4280)`
    then imt_sub_tac cont else NO_TAC) THEN
  FIRST_ASSUM(fun cont -> if concl cont =
    `contained (word_add (conn:int64) (word 572),4) (conn,4280)`
    then imt_sub_tac cont else NO_TAC) THEN
  SUBGOAL_THEN
   `ALL (\w. ALL (nonoverlapping w) regions \/ EX (contained w)
      ((live:H->(int64#num)list) (h:H)))
      [word_sub (stackpointer:int64) (word(sk + n)),sk + n; tlsb:int64,36;
       word_add (conn:int64) (word 184),192; word_add conn (word 572),4]`
   ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THENL
     [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) s'` ASSUME_TAC THENL
   [hsl_with_asm (hsl_is_app "allocator_model") (fun am ->
     hsl_with_asm (hsl_is_head_var "heap_repr") (fun hr ->
      hsl_with_asm hsl_is_agree (fun ag ->
       hsl_with_asm (fun th -> hsl_is_app "ALL" th &&
                               has_const_named "EX" (concl th) &&
                               has_const_named "contained" (concl th))
        (fun win ->
          ACCEPT_TAC(MATCH_MP S2N_HSL_HEAP_KEEP
            (CONJ am (CONJ hr (CONJ win ag))))))));
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(ea:int64,el)) s' = ev` ASSUME_TAC THENL
   [MP_TAC(SPECL [imt_cl_w'; `ea:int64`; `el:num`; `s:armstate`;
                  `s':armstate`] S2N_HSL_FRAME_BYTES) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN S2N_IMT_NOV_ATOM_TAC;
        FIRST_ASSUM(fun th -> if hsl_is_w'_frame th then ACCEPT_TAC th
                              else NO_TAC)];
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;

(* the postcondition at s' *)
let S2N_IMT_CL_POST_TAC =
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         REWRITE_TAC[S2N_IMT_DONE_SPLIT] THEN REPEAT CONJ_TAC THEN
         FIRST_ASSUM ACCEPT_TAC];;

(* the frame of the statement: the frame of the callee is subsumed by it *)
let S2N_IMT_CL_FRAME_TAC =
  W(fun (asl,w) ->
    let cth = snd(find (fun (_,th) -> hsl_is_c_frame th) asl) in
    let c' = rator(rator(concl cth)) in
    let cwin = subst [`(word_sub (stackpointer:int64) (word (sk + n)),sk + n)`,
                      `(word_sub (stackpointer:int64) (word 112),112)`] c' in
    let sub = mk_comb(mk_comb(hsl_subsumed_tm, c'), cwin) in
    let stack_elem_tac =
      MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
      MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
      REWRITE_TAC[GSYM contained] THEN FIRST_ASSUM ACCEPT_TAC in
    SUBGOAL_THEN sub ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
      MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
      REWRITE_TAC[MAYCHANGE; SEQ_ID] THEN
      MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
       [stack_elem_tac; MATCH_ACCEPT_TAC SUBSUMED_REFL];
      ALL_TAC]) THEN
  W(fun (asl,w) ->
    let fc = rator(rator w) in
    let cth = snd(find (fun (_,th) -> hsl_is_c_frame th) asl) in
    let sub1 = snd(find (fun (_,th) ->
      try fst(dest_const(rator(rator(concl th)))) = "subsumed"
      with Failure _ -> false) asl) in
    let cwin = rand(concl sub1) in
    let sub2 = mk_comb(mk_comb(hsl_subsumed_tm, cwin), fc) in
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE fc in
    SUBGOAL_THEN sub2 (fun sth ->
      ACCEPT_TAC (MATCH_MP S2N_HSL_SUBSUME_APPLY
        (CONJ (MATCH_MP S2N_HSL_SUBSUME_APPLY (CONJ cth sub1)) sth))) THEN
    ALLOC_SUBSUMED_TAC idem);;

let S2N_IMT_CL_AFTER_TAC =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IMT_CL_FACTS_TAC THEN S2N_IMT_CL_NOV_TAC THEN S2N_IMT_CL_PIECES_TAC THEN
  S2N_IMT_CL_FRAME_AGREE_TAC THEN S2N_IMT_CL_BLIND_TAC THEN
  S2N_IMT_CL_SECRETS_TAC THEN S2N_IMT_CL_KEYS_TAC THEN
  S2N_IMT_CL_COMMON_TAC THEN
  CONJ_TAC THENL [S2N_IMT_CL_POST_TAC; S2N_IMT_CL_FRAME_TAC];;

let S2N_IMT_CLEAN_TAC =
  S2N_IMT_CLEAN_INTRO_TAC THEN HSL_LIFT_TAC s2n_imt_clean_thm THEN
  CONJ_TAC THENL [S2N_IMT_CL_ANT_TAC; S2N_IMT_CL_AFTER_TAC];;

let S2N_IMR_CLEAN = prove(S2N_IMR_CLEAN_STMT, S2N_IMT_CLEAN_TAC);;
