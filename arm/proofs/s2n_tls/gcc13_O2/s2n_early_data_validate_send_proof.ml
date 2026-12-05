(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_early_data_validate_send_spec.ml: the message *)
(* type mt is abbreviated (below 2^32, as in s2n_early_data_validate_recv_   *)
(* proof.ml), the conditions of the conditional frame (a NULL conn and the   *)
(* result of s2n_is_early_data_io) are split first, and each path is         *)
(* simulated by S2N_RUN_TAC, with the branches on the three conditions of    *)
(* the request and on the remaining amount resolved by case splits           *)
(* (S2N_EDVS_BRANCH_TAC). The call of s2n_connection_get_remaining_early_    *)
(* data_size is that of its contract, which has two outcomes (0 and -1,      *)
(* split by the big step): the 32-bit result is read from X0 and the         *)
(* contents of the output after the call is named (S2N_EDVS_GHOST), as the   *)
(* callee changed it.                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_validate_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EARLY_DATA_VALIDATE_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_early_data_validate_send"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The bound of the message types, and the test of the state of early data   *)
(* (AND with 0xfffffffd, then CMP with 1: the state is 1 or 3).              *)
(* ------------------------------------------------------------------------- *)

let S2N_EDVS_TYPE_BOUND = prove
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

let S2N_EDVS_STATE = prove
 (`!eds:int32.
     val(word_sub (word_and eds (word 4294967293)) (word 1):int32) = 0 <=>
     eds = word 1 \/ eds = word 3`,
  GEN_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  BITBLAST_TAC);;

let S2N_EDVS_STATE2 = prove
 (`!eds:int32.
     word_and eds (word 4294967293) = word 1 <=> eds = word 1 \/ eds = word 3`,
  GEN_TAC THEN BITBLAST_TAC);;

(* ------------------------------------------------------------------------- *)
(* A branch on a condition c of the PC: split on c (in the form that the     *)
(* rewrites give it) unless it or its negation is an assumption, and resolve *)
(* the PC; it fails if the PC stays conditional.                             *)
(* ------------------------------------------------------------------------- *)

let s2n_edvs_pc (asl,w) =
  let l = mk_comb(`read PC:armstate->int64`,rand w) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

let S2N_EDVS_BRANCH_TAC ths =
  W(fun (asl,w) ->
    let c,_ = dest_cond(s2n_edvs_pc (asl,w)) in
    let c' = rhs(concl(REWRITE_CONV ths c)) in
    let known = exists (fun (_,th) -> let t = concl th in
                          t = c' || t = mk_neg c' ||
                          (is_neg c' && t = dest_neg c')) asl in
    (if known then ALL_TAC
     else ASM_CASES_TAC (if is_neg c' then dest_neg c' else c')) THEN
    S2N_PC_TAC ths THEN
    W(fun g -> if is_cond(s2n_edvs_pc g)
               then FAIL_TAC "S2N_EDVS_BRANCH_TAC: unresolved"
               else ALL_TAC));;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EDVS_EX = S2N_EARLY_DATA_VALIDATE_SEND_GCC13_O2_EXEC;;

(* The fact read Wn sk = word_zx v from read Xn sk = v *)

let S2N_EDVS_W k n =
  let sk = mk_var("s"^string_of_int k,`:armstate`) in
  let x = mk_comb(parse_term (Printf.sprintf "read X%d:armstate->int64" n),
                  sk)
  and w = mk_comb(parse_term (Printf.sprintf "read W%d:armstate->int32" n),
                  sk) in
  W(fun (asl,_) ->
    let v = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                              lhand(concl th) = x) asl))) in
    let tm = mk_eq(w,mk_comb(`word_zx:int64->int32`,v)) in
    SUBGOAL_THEN tm (fun th -> ASSUME_TAC(CONV_RULE(RAND_CONV
        (TRY_CONV WORD_REDUCE_CONV)) th)) THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN ASM_REWRITE_TAC[]; ALL_TAC]);;

(* The contents of the output (4 bytes at sp + 44 of the frame) at the state *)
(* sk, after the call: a variable remv (the callee changed it).              *)

let S2N_EDVS_GHOST k =
  let sv = mk_var("s"^string_of_int k,`:armstate`) in
  let rd = mk_comb(`read (memory :> bytes32 (word_add
            (word_sub (stackpointer:int64) (word 48)) (word 44))):armstate->
            int32`,sv) in
  SUBGOAL_THEN (mk_exists(`remv:int32`,mk_eq(rd,`remv:int32`))) MP_TAC THENL
   [EXISTS_TAC rd THEN REFL_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `remv:int32`);;

let S2N_EDVS_RUN =
  let ex = S2N_EDVS_EX in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let io = S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
             S2N_IS_EARLY_DATA_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let gr th = S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
                th) in
  let grcall k =
    W(fun (asl,_) ->
      gr (snd(find (fun (l,_) -> l = "grc") asl))
         [`read X1 s`; `read X30 s`; `read SP s`] k) THEN
    S2N_EDVS_W k 0 THEN S2N_EDVS_GHOST k in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_is_early_data_io",
    (fun k -> io [`conn:int64`; `fl:int32`; `mode:int32`; `eds:int32`;
                  `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`;
                  `pc:num`; `read X30 s`; `read SP s`] k);
    layout "s2n_connection_get_remaining_early_data_size", grcall]);;

let S2N_EDVS_GO =
  let ths = [WORD_ZX_ZX_32_64; S2N_EDVS_STATE; VAL_EQ_0; WORD_SUB_EQ_0;
            S2N_EDVS_STATE2] in
  let final = S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE) in
  let rec go g =
    (S2N_EDVS_RUN THEN
     W(fun g' -> if is_cond(s2n_edvs_pc g')
                 then S2N_EDVS_BRANCH_TAC ths THEN go
                 else final)) g in
  go;;

let S2N_EDVS_INIT =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `size:int32` `x1:int64`;;

let S2N_EDVS_PROOF =
  MAP_EVERY X_GEN_TAC [`conn:int64`; `size:int32`; `fl:int32`; `mode:int32`;
    `eds:int32`; `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`; `pc:num`;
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
   [EXPAND_TAC "mt" THEN MATCH_MP_TAC S2N_EDVS_TYPE_BOUND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL conn *)
    STRIP_TAC THEN S2N_EDVS_INIT THEN S2N_EDVS_GO;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `s2n_early_data_io_gcc13_O2 mt fl mode eds` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "s2n_edvs_remaining_contract_gcc13_O2"))
          (concl th) && not(is_forall(concl th))
    then LABEL_TAC "grc" (REWRITE_RULE[s2n_edvs_remaining_contract_gcc13_O2]
                           th)
    else NO_TAC) THEN
  S2N_EDVS_INIT THEN S2N_EDVS_GO;;

let S2N_EARLY_DATA_VALIDATE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EARLY_DATA_VALIDATE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_EDVS_PROOF);;
