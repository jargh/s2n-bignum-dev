(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_early_data_validate_recv_spec.ml: the message *)
(* type mt is abbreviated (below 2^32, as in s2n_is_early_data_io_proof.ml), *)
(* the conditions of the conditional frame (a NULL conn, the result of       *)
(* s2n_is_early_data_io and the four conditions of acceptance together) are  *)
(* split first, and each path is simulated by S2N_RUN_TAC, with the branches *)
(* on the four conditions resolved by case splits (BRANCH_TAC, as in         *)
(* s2n_connection_get_max_early_data_size_proof.ml); the path on which they  *)
(* all hold contradicts the case of the frame in which they do not.          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_validate_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EARLY_DATA_VALIDATE_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_early_data_validate_recv"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The bound of the message types and their comparison with a constant.      *)
(* ------------------------------------------------------------------------- *)

let S2N_EDVR_TYPE_BOUND = prove
 (`!sm hs t k. k < 32
               ==> s2n_conn_message_type_gcc13_O2 sm hs t k < 2 EXP 32`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_conn_message_type_gcc13_O2] THEN
  COND_CASES_TAC THENL
   [MP_TAC(SPEC `t:num` TLS13_HANDSHAKE_ROW_BOUND_GCC13_O2) THEN
    REWRITE_TAC[GSYM ALL_EL; TLS13_HANDSHAKE_ROW_LENGTH_GCC13_O2] THEN
    DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    REWRITE_TAC[s2n_conn_tls12_handshake_entry_gcc13_O2; MOD_LT_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let S2N_EDVR_EQ = prove
 (`!e k. e < 2 EXP 32 /\ k < 2 EXP 32
         ==> (val(word_sub (word_zx (word e:int64):int32) (word k)) = 0 <=>
              e = k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32;
              DIMINDEX_64] THEN
  SUBGOAL_THEN `e MOD 2 EXP 64 = e` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `e < 2 EXP 32` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `MIN 64 32 = 32`] THEN
  ASM_SIMP_TAC[MOD_LT]);;

(* ------------------------------------------------------------------------- *)
(* A branch on a condition c of the PC: split on c (in the form that the     *)
(* rewrites give it) unless it or its negation is an assumption, and resolve *)
(* the PC; it fails if the PC stays conditional.                             *)
(* ------------------------------------------------------------------------- *)

let s2n_edvr_pc (asl,w) =
  let l = mk_comb(`read PC:armstate->int64`,rand w) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

let S2N_EDVR_BRANCH_TAC ths =
  W(fun (asl,w) ->
    let c,_ = dest_cond(s2n_edvr_pc (asl,w)) in
    let c' = rhs(concl(REWRITE_CONV ths c)) in
    let known = exists (fun (_,th) -> let t = concl th in
                          t = c' || t = mk_neg c' ||
                          (is_neg c' && t = dest_neg c')) asl in
    (if known then ALL_TAC
     else ASM_CASES_TAC (if is_neg c' then dest_neg c' else c')) THEN
    S2N_PC_TAC ths THEN
    W(fun g -> if is_cond(s2n_edvr_pc g)
               then FAIL_TAC "S2N_EDVR_BRANCH_TAC: unresolved"
               else ALL_TAC));;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EARLY_DATA_VALIDATE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EARLY_DATA_VALIDATE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_EARLY_DATA_VALIDATE_RECV_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let io = S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
             S2N_IS_EARLY_DATA_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let mtype = S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
     S2N_CONN_GET_CURRENT_MESSAGE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_is_early_data_io",
    (fun k -> io [`conn:int64`; `fl:int32`; `mode:int32`; `eds:int32`;
                  `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`;
                  `pc:num`; `read X30 s`; `read SP s`] k);
    layout "s2n_conn_get_current_message_type",
    (fun k -> mtype [`conn:int64`; `sm:int32`; `htype:int32`; `mn:int32`;
                     `hs12:num`; `pc:num`; `read X30 s`] k)]) in
  let ths = [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] in
  let final =
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    TRY(FIRST_X_ASSUM(fun th ->
          if is_neg(concl th) && is_conj(dest_neg(concl th))
          then MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC
          else NO_TAC)) in
  let rec go g =
    (run THEN
     W(fun g' -> if is_cond(s2n_edvr_pc g')
                 then S2N_EDVR_BRANCH_TAC
                        (MATCH_MP S2N_EDVR_EQ
                          (CONJ (ASSUME `mt < 2 EXP 32`)
                                (ARITH_RULE `19 < 2 EXP 32`))::ths) THEN go
                 else final)) g in
  let init =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `fl:int32`; `mode:int32`; `eds:int32`;
    `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let hb,rest = CONJ_PAIR rest in
    let mb,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC hb THEN ASSUME_TAC mb THEN ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ABBREV_TAC
   `mt = s2n_conn_message_type_gcc13_O2 sm hs12 (val(htype:int32))
          (val(mn:int32))` THEN
  SUBGOAL_THEN `mt < 2 EXP 32` ASSUME_TAC THENL
   [EXPAND_TAC "mt" THEN MATCH_MP_TAC S2N_EDVR_TYPE_BOUND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL conn *)
    STRIP_TAC THEN init THEN go;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `s2n_early_data_io_gcc13_O2 mt fl mode eds` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `bit 9 (fl:int32) /\ mode:int32 = word S2N_SERVER /\ eds:int32 = word 3 /\
    mt = END_OF_EARLY_DATA` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN init THEN go);;
