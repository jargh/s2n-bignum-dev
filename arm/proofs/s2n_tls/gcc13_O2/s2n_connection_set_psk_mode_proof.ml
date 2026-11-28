(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_set_psk_mode_spec.ml: the three    *)
(* error reports and the two stores of the success path. The conditions of  *)
(* the frame are split first as a whole, then the cases of the paths; the    *)
(* branches are resolved by S2N_PC_TAC from the case facts, with the 32-bit  *)
(* argument as the low half of X1 and the zero extensions of the loaded      *)
(* 32-bit fields removed.                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_set_psk_mode_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_SET_PSK_MODE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_connection_set_psk_mode"; "plt_tls_get_addr"];;

(* The simulation of a path up to the return, with the branches that the     *)
(* simulation does not resolve decided by S2N_PC_TAC                         *)

let S2N_SPM_DRIVE_TAC =
  let ex = S2N_CONNECTION_SET_PSK_MODE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let rec loop k =
    if k = 0 then ALL_TAC else
    run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl))) in
      if v = `returnaddress:int64` then ALL_TAC
      else S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
           loop (k - 1)) in
  loop 4;;

(* The 32-bit argument v of read W1 s0 = v as the low half of the ghost x1  *)
(* of X1: word_zx x1 replaces v if v is a variable (as S2N_WARG_TAC does),   *)
(* and is otherwise rewritten to v by the simulation                         *)

let S2N_SPM_WARG_TAC =
  let is_w1 th = is_eq(concl th) && lhand(concl th) = `read W1 s0` in
  W(fun (asl,w) ->
    let v = rand(concl(snd(find (is_w1 o snd) asl))) in
    SUBGOAL_THEN (mk_eq(`word_zx(x1:int64):int32`,v))
     (fun eth -> if is_var v then SUBST_ALL_TAC(SYM eth)
                 else ASSUME_TAC eth) THENL
     [FIRST_X_ASSUM(MP_TAC o check is_w1) THEN
      ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32] THEN
      MESON_TAC[];
      ALL_TAC]);;

(* Each negated equation among the assumptions also the other way round      *)

let S2N_SPM_NEG_SYM_TAC =
  ASSUM_LIST(MAP_EVERY (fun th ->
    if is_neg(concl th) && is_eq(dest_neg(concl th))
    then ASSUME_TAC(GSYM th) else ALL_TAC));;

let S2N_CONNECTION_SET_PSK_MODE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CONNECTION_SET_PSK_MODE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let finish =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_SPM_WARG_TAC THEN S2N_SPM_NEG_SYM_TAC THEN
    S2N_SPM_DRIVE_TAC THEN S2N_FINAL_TAC THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `mode:int32`; `w:int32`; `ty:int32`;
    `len:int32`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `~(mode:int32 = word 0) /\ ~(mode = word 1) \/
                 ~(len:int32 = word 0) /\ ~(ty:int32 = mode)` THEN
  ASM_REWRITE_TAC[] THENL
   [(* The errors: another mode, or a mode 0 or 1 that cannot be set *)
    FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THENL [finish; ALL_TAC] THEN
    ASM_CASES_TAC `mode:int32 = word 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN finish;
      ALL_TAC] THEN
    ASM_CASES_TAC `mode:int32 = word 1` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN finish;
      ASM_REWRITE_TAC[] THEN finish];
    (* The stores of the success path, for the mode 0 or 1, and no keys *)
    (* or keys of the type of the mode                                    *)
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN
    DISCH_THEN(fun th ->
      let m,l = CONJ_PAIR th in
      ASM_CASES_TAC `len:int32 = word 0` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC;
        MP_TAC l THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC] THEN
      DISJ_CASES_THEN SUBST_ALL_TAC m) THEN
    ASM_REWRITE_TAC[] THEN finish]);;
