(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the tails A2, A1 and B of s2n_pg_tails_spec.ml (the end of      *)
(* s2n_process_client_hello, from 0x51828 back to 0x51794): each is the      *)
(* proof of the committed tail of the same name in                           *)
(* s2n_process_client_hello_proof.ml, for the statement of the tail of the   *)
(* spec file, with the tactics of s2n_pg_tails_tac.ml. A file that proves a  *)
(* tail rebinds its name; the next tail (the one proved earlier in this      *)
(* file, or the assumed one of the spec file) is the callee of its proof.    *)
(* The tails C, D and E are proved in s2n_pgc_tail_c.ml, s2n_pgc_tail_d.ml   *)
(* and s2n_pgc_tail_e.ml.                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_tac.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pgc_common.ml";;

(* ------------------------------------------------------------------------- *)
(* Tail A2, from 0x51828: the call of s2n_select_certs_for_server_auth and   *)
(* the epilogue.                                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_PGC_A2_CT = `s2n_scfsa_cert_type_gcc13_O2 pc scheme alg`;;

let S2N_PGC_A2_COMPAT = `s2n_compatible_cert_gcc13_O2 ex wc
  (em(s2n_scfsa_cert_type_gcc13_O2 pc scheme alg))
  (wm(s2n_scfsa_cert_type_gcc13_O2 pc scheme alg))
  (dc(s2n_scfsa_cert_type_gcc13_O2 pc scheme alg)) = word 0`;;

let s2n_pgc_a2_ct_tm sch = subst [sch,`scheme:int64`] S2N_PGC_A2_CT;;

let S2N_PGC_A2_FLOW sch extra =
  S2N_PGT_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_PGT_UNGUARD THEN
  extra THEN
  ARM_STEPS_TAC S2N_PGT_EXEC (1--3) THEN
  S2N_SUBROUTINE_SIM_TAC
  (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PGT_EXEC,
   S2N_SELECT_CERTS_FOR_SERVER_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  [`conn:int64`; `word_add conn (word 1432):int64`; sch;
   `alg:int32`; `ex:byte`; `wc:byte`;
   subst [s2n_pgc_a2_ct_tm sch,`ct:num`] `read (memory :> bytes64 (word_add
     conn (word (1440 + 8 * ct)))) s:int64`;
   subst [s2n_pgc_a2_ct_tm sch,`ct:num`] `read (memory :> bytes64 (word_add
     conn (word (1472 + 8 * ct)))) s:int64`;
   `config:int64`;
   subst [s2n_pgc_a2_ct_tm sch,`ct:num`] `read (memory :> bytes64 (word_add
     config (word (24 + 8 * ct)))) s:int64`;
   `pc:num`; `read X30 s`; `read SP s`;
   `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 4 THEN
  ARM_STEPS_TAC S2N_PGT_EXEC (5--8) THEN
  S2N_FINAL_TAC THEN REWRITE_TAC[s2n_prch_sc_post_gcc13_O2] THEN
  ASM_REWRITE_TAC[];;

let S2N_PGG_TAIL_A2 = prove(S2N_PGG_TAIL_A2_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN ASM_CASES_TAC `scheme:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN S2N_PGC_A2_FLOW `word 0:int64` ALL_TAC;
    ASM_CASES_TAC `4 <= s2n_scfsa_cert_type_gcc13_O2 pc scheme alg` THENL
     [S2N_PGC_A2_FLOW `scheme:int64` ALL_TAC;
      ASM_CASES_TAC S2N_PGC_A2_COMPAT THENL
       [S2N_PGC_A2_FLOW `scheme:int64` (S2N_PGT_INST_LT4 S2N_PGC_A2_CT);
        S2N_PGC_A2_FLOW `scheme:int64` (S2N_PGT_INST_LT4
          S2N_PGC_A2_CT)]]]);;

(* ------------------------------------------------------------------------- *)
(* Tail A1, from 0x5181c: the call of s2n_signature_algorithm_select.        *)
(* ------------------------------------------------------------------------- *)

(* proof of the tail A1: from 0x5181c, the call of                           *)
(* s2n_signature_algorithm_select                                            *)
let S2N_PGC_A1_ILIST =
  [`conn:int64`; `sec:int64`; `a_cs:int64`; `mode:int32`; `a_v:byte`;
   `a_kex:int64`; `a_auth:int32`; `a_eph:byte`; `a_cur:int64`;
   `a_ptype:int32`; `config:int64`; `override:int64`; `cpolicy:int64`;
   `a_prefs:int64`; `a_count:num`; `a_sarr:int64`; `a_sch:num->int64`;
   `a_iana:num->int16`; `a_hash:num->int32`; `a_alg:num->int32`;
   `a_minv:num->byte`; `a_maxv:num->byte`; `a_lnid:num->int16`;
   `a_curve:num->int64`; `a_cnid:num->int32`; `a_cflags:byte`;
   `fflags:byte`; `fex6:byte`; `fwc6:byte`; `fem6:num->int64`;
   `fwm6:num->int64`;
   `dc:num->int64`; `a_pk:num->int64`; `a_ch:num->int64`; `a_hd:num->int64`;
   `a_hpt:num->int32`; `a_hnid:num->int32`; `a_ss:int16 list`;
   `a_ok:num->bool`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_PGC_A1_SA_THM =
  REWRITE_RULE[s2n_sig_scheme_list_gcc13_O2]
   S2N_SIGNATURE_ALGORITHM_SELECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_PGC_A1_PRE =
  S2N_PGT_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_PGT_UNGUARD THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_sig_scheme_list_gcc13_O2]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  S2N_PGT_SPLIT_CONJS THEN
  ARM_STEPS_TAC (S2N_PGT_EXEC) (1--2) THEN
  S2N_PGT_SUBWIN_TAC 208 THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_PGT_EXEC, S2N_PGC_A1_SA_THM)
   S2N_PGC_A1_ILIST 3 THEN
  S2N_PGC_DROP_WIN 208;;

let S2N_PGC_A2_ILIST_A1 =
  let sl = `read (memory :> bytes64 (word_add conn (word 1416))) s:int64` in
  [`conn:int64`; sl; `alg4:int32`;
   `fex6:byte`; `fwc6:byte`; `fem6:num->int64`; `fwm6:num->int64`;
   `config:int64`; `dc:num->int64`; `pc:num`; `returnaddress:int64`;
   `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
   `ev:num`; `x29_init:int64`; `x19_init:int64`; `x20_init:int64`];;

let S2N_PGC_A1_APPLY_A2_RAW =
  S2N_CONTRACT_SIM_TAC (S2N_PGT_EXEC) S2N_PGG_TAIL_A2
    S2N_PGC_A2_ILIST_A1 5;;

(* the frame of the tail is conditional: split on its conditions             *)
let S2N_PGC_A1_APPLY_A2 sch =
  let alg = `alg4:int32` in
  let ct = subst [sch,`x:int64`; alg,`a:int32`]
    `s2n_scfsa_cert_type_gcc13_O2 pc (x:int64) (a:int32)` in
  let c1 = subst [ct,`ct:num`] `4 <= (ct:num)` in
  let c2 = subst [ct,`ct:num`]
    `s2n_compatible_cert_gcc13_O2 fex6 fwc6 ((fem6:num->int64) (ct:num))
      ((fwm6:num->int64) ct) ((dc:num->int64) ct) = word 0` in
  S2N_PGT_NAME_READ `alg4:int32`
    (subst [sch,`x:int64`] `read (memory :> bytes32 (word_add (x:int64) (word
      20))) s4:int32`) THEN
  ASM_CASES_TAC c1 THENL
   [S2N_PGC_A1_APPLY_A2_RAW;
    ASM_CASES_TAC c2 THEN S2N_PGC_A1_APPLY_A2_RAW];;

(* the scheme x is not NULL and is a member: instantiate the facts for SC   *)
(* (there are two, for the window and for the frame; the copies with the ALL *)
(* lists expanded, made at the start, are dropped first)                     *)
let s2n_pgc_is_qfact th =
  let c = concl th in
  is_forall c && can (find_term (fun u -> is_const u && fst(dest_const u)
    = "nonoverlapping")) c &&
  (let v,b = dest_forall c in
   type_of v = `:int64` && is_imp b && is_conj(lhand b));;

let s2n_pgc_has_all th =
  can (find_term (fun u -> is_const u && fst(dest_const u) = "ALL"))
    (concl th);;

let S2N_PGC_A1_INST_X x mem_tac =
  let one =
    FIRST_X_ASSUM(fun th ->
      if s2n_pgc_is_qfact th && s2n_pgc_has_all th then MP_TAC(SPEC x th)
      else failwith "no") THEN
    ANTS_TAC THENL [mem_tac; DISCH_THEN(STRIP_ASSUME_TAC o
      REWRITE_RULE[ALL])] in
  REPEAT(FIRST_X_ASSUM(fun th ->
    if s2n_pgc_is_qfact th && not(s2n_pgc_has_all th) then ALL_TAC
    else NO_TAC)) THEN
  one THEN one;;

let S2N_PGC_A1_DROP_OKDEF =
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_forall c && is_iff(snd(dest_forall c)) &&
       rator(lhand(snd(dest_forall c))) = `a_ok:num->bool`
    then ALL_TAC else NO_TAC);;

let S2N_PGC_A1_END =
  S2N_FINAL_TAC THEN
  REWRITE_TAC[s2n_prch_sa_err_gcc13_O2; s2n_prch_sa_stored_gcc13_O2] THEN
  ASM_REWRITE_TAC[];;

let S2N_PGC_A1_SLOT_NORM =
  S2N_PGT_REWRITE_MENTIONING "s2n_sig_scheme_slot_gcc13_O2"
   [s2n_sig_scheme_slot_gcc13_O2; ASSUME `~(mode:int32 = word 1)`];;

(* v <= 32: the legacy default scheme                                        *)
let S2N_PGC_A1_LEAF_V32 auth_case =
  S2N_PGC_A1_PRE THEN S2N_PGC_A1_SLOT_NORM THEN ARM_STEPS_TAC
    (S2N_PGT_EXEC) [4] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(word(pc + 1026864):int64 = word 0) /\ ~(word(pc +
    1027200):int64 = word 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC S2N_PGT_WORD_PC_NZ THEN ASM_ARITH_TAC; ALL_TAC]
     THEN
  (if auth_case then
     S2N_PGC_A1_INST_X `word(pc + 1026864):int64` (ASM_REWRITE_TAC[] THEN
       CONJ_TAC THENL [ASM_REWRITE_TAC[]; DISJ1_TAC THEN REFL_TAC])
   else
     S2N_PGC_A1_INST_X `word(pc + 1027200):int64` (ASM_REWRITE_TAC[] THEN
       CONJ_TAC THENL [ASM_REWRITE_TAC[]; DISJ2_TAC THEN DISJ1_TAC THEN
       REFL_TAC])) THEN
  S2N_PGC_A1_APPLY_A2 (if auth_case then `word(pc + 1026864):int64` else
    `word(pc + 1027200):int64`) THEN
  S2N_PGC_A1_END;;

let S2N_PGC_A1_ERR_LEAF =
  S2N_PGC_A1_PRE THEN ARM_STEPS_TAC (S2N_PGT_EXEC) (4--9) THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[s2n_prch_sa_err_gcc13_O2] THEN
  ASM_REWRITE_TAC[s2n_prch_code_gcc13_O2; distinctness "option"];;

let S2N_PGC_A1_OK_NZ =
  SUBGOAL_THEN `!(k:num). (a_ok:num->bool) k ==> ~((a_sch:num->int64) k = word
    0)` ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(fun th ->
      let c = concl th in
      if is_forall c && is_iff(snd(dest_forall c)) &&
         rator(lhand(snd(dest_forall c))) = `a_ok:num->bool`
      then MP_TAC(SPEC `k:num` th) else NO_TAC) THEN
    REWRITE_TAC[s2n_sig_scheme_ok_gcc13_O2] THEN CONV_TAC TAUT;
    ALL_TAC];;

(* offered scheme: the slot is a_sch i for the i that the callee found       *)
let S2N_PGC_A1_OFFERED =
  S2N_PGC_A1_PRE THEN S2N_PGC_A1_SLOT_NORM THEN
  ARM_STEPS_TAC (S2N_PGT_EXEC) [4] THEN
  SUBGOAL_THEN `~((a_sch:num->int64) i = word 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      let c = concl th in
      if not(is_forall c) && not(is_iff c) &&
         can (find_term (fun u -> u = `s2n_sig_scheme_ok_gcc13_O2`)) c &&
         can (find_term (fun u -> u = `(a_sch:num->int64) i`)) c
      then ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[s2n_sig_scheme_ok_gcc13_O2] th))
      else NO_TAC);
    ALL_TAC] THEN
  S2N_PGC_A1_INST_X `(a_sch:num->int64) i`
   (ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN DISJ2_TAC THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]) THEN
  S2N_PGC_A1_APPLY_A2 `(a_sch:num->int64) i` THEN S2N_PGC_A1_END THEN
  EXISTS_TAC `i:num` THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC];;

(* no offered scheme but a valid one: the fallback                           *)
let S2N_PGC_A1_FB = `s2n_sig_fallback_gcc13_O2 a_ok (\i. (a_sch:num->int64) i
  = word(pc + data_s2n_rsa_pkcs1_sha1) \/ a_sch i = word(pc +
  data_s2n_ecdsa_sha1)) a_sch a_count`;;

let S2N_PGC_A1_FALLBACK =
  S2N_PGC_A1_PRE THEN S2N_PGC_A1_SLOT_NORM THEN
  ARM_STEPS_TAC (S2N_PGT_EXEC) [4] THEN S2N_PGC_A1_OK_NZ THEN
  SUBGOAL_THEN (mk_neg(mk_eq(S2N_PGC_A1_FB,`word 0:int64`))) ASSUME_TAC THENL
   [MP_TAC(SPECL [`a_ok:num->bool`;
      `\i. (a_sch:num->int64) i = word(pc + data_s2n_rsa_pkcs1_sha1) \/ a_sch i
        = word(pc + data_s2n_ecdsa_sha1)`;
      `a_sch:num->int64`; `a_count:num`] S2N_SIG_FALLBACK_GCC13_O2_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a_ok:num->bool`;
      `\i. (a_sch:num->int64) i = word(pc + data_s2n_rsa_pkcs1_sha1) \/ a_sch i
        = word(pc + data_s2n_ecdsa_sha1)`;
      `a_sch:num->int64`; `a_count:num`] S2N_PGT_FALLBACK_MEM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  S2N_PGC_A1_INST_X S2N_PGC_A1_FB
   (ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN DISJ2_TAC THEN
    FIRST_ASSUM ACCEPT_TAC) THEN
  S2N_PGC_A1_APPLY_A2 S2N_PGC_A1_FB THEN S2N_PGC_A1_END;;

let S2N_PGG_TAIL_A1 = prove(S2N_PGG_TAIL_A1_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN S2N_PGT_EXPAND_COPIES THEN
  ASM_CASES_TAC `val (a_v:byte) <= 32` THENL
   [ASM_CASES_TAC `a_auth:int32 = word 1` THENL
     [S2N_PGC_A1_LEAF_V32 true; S2N_PGC_A1_LEAF_V32 false];
    ASM_CASES_TAC `override:int64 = word 0 /\ cpolicy:int64 = word 0` THENL
     [S2N_PGC_A1_ERR_LEAF;
      ASM_CASES_TAC `a_prefs:int64 = word 0` THENL
       [S2N_PGC_A1_ERR_LEAF;
        ASM_CASES_TAC `?i. i < a_count /\ a_ok i /\ MEM ((a_iana:num->int16) i)
          (a_ss:int16 list)` THENL
         [S2N_PGC_A1_OFFERED;
          ASM_CASES_TAC `?i. i < a_count /\ (a_ok:num->bool) i` THENL
           [S2N_PGC_A1_FALLBACK; S2N_PGC_A1_ERR_LEAF]]]]]);;

(* ------------------------------------------------------------------------- *)
(* Tail B, from 0x51794: the test of the chosen PSK.                         *)
(* ------------------------------------------------------------------------- *)

(* proof of the tail B: from 0x51794, the test of the chosen PSK             *)
let S2N_PGC_B_A1_THM = REWRITE_RULE[s2n_sig_scheme_list_gcc13_O2]
  S2N_PGG_TAIL_A1;;

let S2N_PGC_B_ILIST = S2N_PGT_ILIST S2N_PGG_TAIL_A1;;

let S2N_PGC_B_APPLY_A1 =
  S2N_CONTRACT_SIM_TAC (S2N_PGT_EXEC) S2N_PGC_B_A1_THM S2N_PGC_B_ILIST
    4;;

let S2N_PGC_B_PRE =
  S2N_PGT_UNGUARD THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_PGT_UNGUARD THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_sig_scheme_list_gcc13_O2]) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  S2N_PGT_SPLIT_CONJS;;

let S2N_PGG_TAIL_B = prove(S2N_PGG_TAIL_B_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN S2N_PGT_EXPAND_COPIES THEN
  ASM_CASES_TAC `psk:int64 = word 0` THEN S2N_PGT_VALS THENL
   [S2N_PGC_B_PRE THEN ARM_STEPS_TAC S2N_PGT_EXEC (1--3) THEN
    S2N_PGC_B_APPLY_A1 THEN S2N_FINAL_TAC;
    S2N_PGC_B_PRE THEN ARM_STEPS_TAC S2N_PGT_EXEC (1--6) THEN
    S2N_FINAL_TAC]);;
