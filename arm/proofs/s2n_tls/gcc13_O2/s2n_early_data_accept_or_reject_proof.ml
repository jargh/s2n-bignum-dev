(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_early_data_accept_or_reject_spec.ml, and      *)
(* lemmas about the final state of early data.                               *)
(*                                                                           *)
(* The proof splits, at the level of the ensures and in the order of the     *)
(* code, on the conditions of the paths: a NULL conn, the state not 1, a     *)
(* pending decision, the validation (NULL secure or PSK, or the rest of      *)
(* s2n_early_data_ok_gcc13_O2, whose definition is expanded in the goal and  *)
(* in the theorem of s2n_early_data_validate, S2N_EDAOR_VALIDATE), a client, *)
(* the flag early_data_expected, a NULL configuration and no callback. Each  *)
(* path is simulated from the start by S2N_EDAOR_GO_TAC (S2N_RUN_TAC with    *)
(* the callees, s2n_connection_set_early_data_state for the state nx (4 or   *)
(* 3), whose changes from 1 are allowed, S2N_EDAOR_TRANSITIONS, resolving    *)
(* the branches it stops at); the callback is called through its contract,   *)
(* as in s2n_extension_send_proof.ml (S2N_EDAOR_CALLBACK_TAC). The contract  *)
(* does not give the result of the callback or the state it leaves, so these *)
(* are named after the call (the low half of x0r and e1), the path splits on *)
(* the sign of the result and on the state, and they are the witnesses of    *)
(* the existential of the postcondition.                                     *)
(*                                                                           *)
(* The lemmas (about the definitions):                                       *)
(*                                                                           *)
(*  - S2N_EARLY_DATA_ACCEPT_OR_REJECT_ACCEPTED_GCC13_O2: the final state is  *)
(*    3 only if the initial state was 3, or it was 1, no decision was        *)
(*    pending, the validation succeeded, the connection is not a client and  *)
(*    expects early data, the configuration is not NULL, and there is no     *)
(*    callback or the callback left the state 3;                             *)
(*  - S2N_EARLY_DATA_ACCEPT_OR_REJECT_INVARIANT_GCC13_O2: the function keeps *)
(*    s2n_early_data_invariant_gcc13_O2 (it changes neither the chosen PSK   *)
(*    nor the handshake type, by its frame);                                 *)
(*  - S2N_EARLY_DATA_ACCEPT_OR_REJECT_TLS13_GCC13_O2: so, if the invariant   *)
(*    holds on entry, the final state is 3 only with a chosen PSK and        *)
(*    without HELLO_RETRY_REQUEST, which is the condition (a) of             *)
(*    S2N_CONN_SET_HANDSHAKE_TYPE_TLS13_COMPLETE_GCC13_O2 of                 *)
(*    s2n_conn_set_handshake_type_proof.ml for the state that                *)
(*    s2n_establish_session passes on to s2n_conn_set_handshake_type.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_accept_or_reject_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EARLY_DATA_ACCEPT_OR_REJECT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_early_data_accept_or_reject"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The changes of state of early data that the function makes, a 32-bit      *)
(* argument register with a constant value, and the theorem of               *)
(* s2n_early_data_validate with the condition of success expanded.           *)
(* ------------------------------------------------------------------------- *)

let S2N_EDAOR_TRANSITIONS = prove
 (`s2n_early_data_transition_gcc13_O2 (word 1) (word 4) /\
   s2n_early_data_transition_gcc13_O2 (word 1) (word 3)`,
  REWRITE_TAC[s2n_early_data_transition_gcc13_O2;
              s2n_early_data_previous_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EL; HD; TL; num_CONV `4`; num_CONV `3`; num_CONV `2`;
              num_CONV `1`]);;

let S2N_EDAOR_WREG_TAC sname reg v =
  let s = mk_var(sname,`:armstate`) in
  SUBGOAL_THEN
   (mk_eq(list_mk_comb(`read:(armstate,int32)component->armstate->int32`,
                       [reg; s]), v)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
    THEN ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC];;

let S2N_EDAOR_VALIDATE =
  REWRITE_RULE[s2n_early_data_ok_gcc13_O2]
   S2N_EARLY_DATA_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* ------------------------------------------------------------------------- *)
(* The simulation: S2N_RUN_TAC with the callees (nx the new state for        *)
(* s2n_connection_set_early_data_state), repeated after resolving the        *)
(* branches it stops at (S2N_EDAOR_GO_TAC); the call of the callback through *)
(* its contract, the labelled assumption name (as in                         *)
(* s2n_extension_send_proof.ml), with its W0 result as the low half of X0.   *)
(* ------------------------------------------------------------------------- *)

let S2N_EDAOR_PC_LEMMAS = [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0];;

let S2N_EDAOR_RUN_TAC nx =
  let ex = S2N_EARLY_DATA_ACCEPT_OR_REJECT_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let sim th =
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let subs =
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_early_data_validate",
    (fun k ->
      sim S2N_EDAOR_VALIDATE
       [`conn:int64`; `secure:int64`; `psk:int64`; `widx:int16`;
        `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`; `ap:num`;
        `scs:int64`; `maxed:int32`; `pv:byte`; `cs:int64`; `pdata:int64`;
        `psz:int32`; `pal:byte list`; `pc:num`; `read X30 s`; `read SP s`;
        `tga:int64`; `slf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
        `ev:num`] k);
    layout "s2n_connection_set_early_data_state",
    (fun k ->
      S2N_EDAOR_WREG_TAC ("s"^string_of_int(k-1)) `W1` nx THEN
      sim S2N_CONNECTION_SET_EARLY_DATA_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
       [`conn:int64`; nx; `word 1:int32`; `pc:num`; `read X30 s`;
        `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
        `ev:num`] k)] in
  S2N_RUN_TAC (ex, subs);;

let S2N_EDAOR_PC_IS_COND (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`, rand w) in
  match List.filter (fun (_,th) -> is_eq(concl th) && lhand(concl th) = pct)
          asl with
    (_,th)::_ -> is_cond(rhs(concl th))
  | [] -> false;;

let rec S2N_EDAOR_GO_TAC nx g =
  (S2N_EDAOR_RUN_TAC nx THEN
   W(fun g ->
     if S2N_EDAOR_PC_IS_COND g then
       S2N_PC_TAC S2N_EDAOR_PC_LEMMAS THEN
       W(fun g -> if S2N_EDAOR_PC_IS_COND g
                  then FAIL_TAC "S2N_EDAOR_GO_TAC: unresolved branch"
                  else S2N_EDAOR_GO_TAC nx)
     else ALL_TAC)) g;;

let S2N_EDAOR_W0_TAC =
  RULE_ASSUM_TAC(fun th ->
    if can (find_term ((=) `W0`)) (concl th)
    then REWRITE_RULE[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32] th
    else th);;

let S2N_EDAOR_CALLBACK_TAC name ilist0 n =
  let svar = mk_var("s"^string_of_int(n-1),`:armstate`)
  and svar0 = mk_var("s",`:armstate`)
  and ex = S2N_EARLY_DATA_ACCEPT_OR_REJECT_GCC13_O2_EXEC in
  let ilist = map (vsubst[svar,svar0]) ilist0 in
  REMOVE_THEN name (fun th ->
    MP_TAC(SPECL ilist th) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst ex] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      NONOVERLAPPING_TAC;
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC ex ("s"^string_of_int n) THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC) THEN
    LABEL_TAC name th) THEN
  S2N_EDAOR_W0_TAC;;

(* ------------------------------------------------------------------------- *)
(* The paths: the start (with the callee-saved registers), the val forms of  *)
(* the pointers that are not NULL, and a whole path, with or without the     *)
(* callback (which returns at step 27).                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_EDAOR_INIT_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

let S2N_EDAOR_VALS_TAC =
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
    then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths);;

let S2N_EDAOR_PATH_TAC nx =
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN S2N_EDAOR_VALS_TAC THEN
  S2N_EDAOR_INIT_TAC THEN S2N_EDAOR_GO_TAC nx THEN S2N_FINAL_TAC;;

let S2N_EDAOR_CB_PATH_TAC =
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN S2N_EDAOR_VALS_TAC THEN
  S2N_EDAOR_INIT_TAC THEN S2N_EDAOR_GO_TAC `word 3:int32` THEN
  S2N_EDAOR_CALLBACK_TAC "cb" [`read X30 s`; `read SP s`] 27 THEN
  ABBREV_TAC `x0r = read X0 s27` THEN
  ABBREV_TAC `e1 = read (memory :> bytes32(word_add conn
                     (word s2n_connection__early_data_state))) s27` THEN
  ASM_CASES_TAC `bit 31 (word_zx (x0r:int64):int32)` THENL
   [ALL_TAC; ASM_CASES_TAC `e1:int32 = word 1`] THEN
  S2N_EDAOR_GO_TAC `word 3:int32` THEN S2N_FINAL_TAC THEN
  MAP_EVERY EXISTS_TAC [`word_zx (x0r:int64):int32`; `e1:int32`] THEN
  ASM_REWRITE_TAC[];;

let S2N_EDAOR_OK_TM =
  `widx:int16 = word 0 /\ ~(maxed:int32 = word 0) /\
   pv:byte = s2n_connection_protocol_version_gcc13_O2 actual mode cv sv /\
   cs:int64 = scs /\ s2n_early_data_alpn_ok_gcc13_O2 ap psz pdata pal`;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EARLY_DATA_ACCEPT_OR_REJECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EARLY_DATA_ACCEPT_OR_REJECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let reject = S2N_EDAOR_PATH_TAC `word 4:int32`
  and accept = S2N_EDAOR_PATH_TAC `word 3:int32` in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `eds:int32`; `async:int64`;
    `secure:int64`; `psk:int64`; `widx:int16`; `actual:byte`; `mode:int32`;
    `cv:byte`; `sv:byte`; `ap:num`; `scs:int64`; `maxed:int32`; `pv:byte`;
    `cs:int64`; `pdata:int64`; `psz:int32`; `pal:byte list`; `fl:int32`;
    `cfg:int64`; `cb:int64`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 288 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `slf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let strl,rest = CONJ_PAIR rest in
    let cbc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN ASSUME_TAC strl THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "cbc" cbc THEN MP_TAC rest) THEN
  (* A NULL conn *)
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [reject; ALL_TAC] THEN
  (* Not requested, or a decision pending *)
  ASM_CASES_TAC `eds:int32 = word 1` THEN
  ASM_REWRITE_TAC[s2n_early_data_aor_state_gcc13_O2] THENL
   [ALL_TAC; reject] THEN
  ASM_CASES_TAC `async:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; reject] THEN
  (* The validation fails: rejected *)
  REWRITE_TAC[s2n_early_data_ok_gcc13_O2] THEN
  ASSUME_TAC S2N_EDAOR_TRANSITIONS THEN
  ASM_CASES_TAC `secure:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `psk:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN reject;
    ALL_TAC] THEN
  ASM_CASES_TAC `psk:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [reject; ALL_TAC] THEN
  ASM_CASES_TAC S2N_EDAOR_OK_TM THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; reject] THEN
  (* A client, or a server that does not expect early data *)
  ASM_CASES_TAC `mode:int32 = word 1` THEN ASM_REWRITE_TAC[] THENL
   [reject; ALL_TAC] THEN
  ASM_CASES_TAC `bit 9 (fl:int32)` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; reject] THEN
  (* No configuration, or no callback: accepted *)
  ASM_CASES_TAC `cfg:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [reject; ALL_TAC] THEN
  ASM_CASES_TAC `cb:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [accept; ALL_TAC] THEN
  (* The callback, by its contract *)
  REMOVE_THEN "cbc" (fun th ->
    MP_TAC(MP th (CONJ (ASSUME `~(conn:int64 = word 0)`)
                   (CONJ (ASSUME `~(cfg:int64 = word 0)`)
                         (ASSUME `~(cb:int64 = word 0)`))))) THEN
  REWRITE_TAC[s2n_early_data_cb_contract_gcc13_O2] THEN
  DISCH_THEN(LABEL_TAC "cb") THEN
  S2N_EDAOR_CB_PATH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The final state of early data.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EARLY_DATA_ACCEPT_OR_REJECT_ACCEPTED_GCC13_O2 = prove
 (`!eds async ok mode fl cfg cb e.
     s2n_early_data_aor_state_gcc13_O2 eds async ok mode fl cfg cb e =
     word 3
     ==> eds = word 3 \/
         eds = word 1 /\ async = word 0 /\ ok /\
         ~(mode = word S2N_CLIENT) /\ bit 9 fl /\ ~(cfg = word 0) /\
         (cb = word 0 \/ e = word 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_early_data_aor_state_gcc13_O2] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  CONV_TAC WORD_REDUCE_CONV THEN ASM_MESON_TAC[]);;

let S2N_EARLY_DATA_ACCEPT_OR_REJECT_INVARIANT_GCC13_O2 = prove
 (`!eds async secure psk widx maxed pv ver cs scs ap psz pdata pal mode fl
    cfg cb e htype.
     s2n_early_data_invariant_gcc13_O2 eds psk htype
     ==> s2n_early_data_invariant_gcc13_O2
          (s2n_early_data_aor_state_gcc13_O2 eds async
            (s2n_early_data_ok_gcc13_O2 secure psk widx maxed pv ver cs scs
              ap psz pdata pal)
            mode fl cfg cb e)
          psk htype`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_early_data_invariant_gcc13_O2;
              s2n_early_data_aor_state_gcc13_O2] THEN
  STRIP_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_early_data_ok_gcc13_O2; DE_MORGAN_THM]) THEN
  ASM_MESON_TAC[]);;

let S2N_EARLY_DATA_ACCEPT_OR_REJECT_TLS13_GCC13_O2 = prove
 (`!eds async secure psk widx maxed pv ver cs scs ap psz pdata pal mode fl
    cfg cb e htype.
     s2n_early_data_invariant_gcc13_O2 eds psk htype
     ==> (s2n_early_data_aor_state_gcc13_O2 eds async
           (s2n_early_data_ok_gcc13_O2 secure psk widx maxed pv ver cs scs
             ap psz pdata pal)
           mode fl cfg cb e = word 3
          ==> ~(psk = word 0) /\ ~bit 4 htype)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP S2N_EARLY_DATA_ACCEPT_OR_REJECT_INVARIANT_GCC13_O2) THEN
  REWRITE_TAC[s2n_early_data_invariant_gcc13_O2] THEN MESON_TAC[]);;
