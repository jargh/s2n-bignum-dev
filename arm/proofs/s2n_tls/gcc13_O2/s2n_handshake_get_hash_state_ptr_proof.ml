(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_handshake_get_hash_state_ptr_spec.ml: the     *)
(* error reports for NULL pointers, and the cases of the algorithm, 0 to 7   *)
(* and above 7, each a path simulated with S2N_HGHSP_RUN_TAC, which steps    *)
(* with S2N_RUN_TAC and resolves the branches of the switch from the value   *)
(* of the algorithm (the low half of the ghost x1 of X1) or its bound.       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_get_hash_state_ptr_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_HANDSHAKE_GET_HASH_STATE_PTR_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_handshake_get_hash_state_ptr"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Steps with S2N_RUN_TAC until the return, resolving the branches that it   *)
(* stops at by rewriting the PC with ths and the assumptions and reducing    *)
(* the words and numbers in it.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HGHSP_PC_COND (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  try let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
      is_cond(rhs(concl th))
  with Failure _ -> false;;

let S2N_HGHSP_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC ths THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV THENC NUM_REDUCE_CONV) THEN
    ASM_REWRITE_TAC ths THEN DISCH_TAC);;

let S2N_HGHSP_RUN_TAC run ths =
  let is_ev w =
    try fst(dest_const(fst(strip_comb w))) = "eventually"
    with Failure _ -> false in
  let rec tac g =
    (run THEN
     (fun (asl,w as g) ->
        if is_ev w && S2N_HGHSP_PC_COND g then
          (S2N_HGHSP_PC_TAC ths THEN
           (fun g' -> if S2N_HGHSP_PC_COND g' then ALL_TAC g'
                      else tac g')) g
        else ALL_TAC g)) g in
  tac;;

(* ------------------------------------------------------------------------- *)
(* The conditions of the branches of the switch (CMP with an immediate).     *)
(* ------------------------------------------------------------------------- *)

let S2N_HGHSP_SUB_EQ0 = prove
 (`!a:int32 k. word_sub a (word k) = word 0 <=> a = word k`,
  REWRITE_TAC[WORD_SUB_EQ_0]);;

let S2N_HGHSP_HI4 = GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
   (ISPECL [`a:int32`; `word 4:int32`] S2N_WORD_HI_LEMMA));;

let S2N_HGHSP_VAL_WORD = prove
 (`!a:int32 k. val a = k ==> a = word k`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[WORD_VAL]);;

let S2N_HGHSP_THS = [VAL_EQ_0; S2N_HGHSP_SUB_EQ0; S2N_HGHSP_HI4];;

(* ------------------------------------------------------------------------- *)
(* A path, once the cases are fixed: the algorithm is the low half of x1,    *)
(* and in the cases of a value k of it, the fact word_zx x1 = word k.        *)
(* ------------------------------------------------------------------------- *)

let S2N_HGHSP_PATH_TAC =
  let ex = S2N_HANDSHAKE_GET_HASH_STATE_PTR_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `alg:int32` `x1:int64` THEN
  TRY(FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_HGHSP_VAL_WORD o check (fun th ->
        is_eq(concl th) &&
        lhand(concl th) = `val(word_zx (x1:int64):int32)`))) THEN
  S2N_HGHSP_RUN_TAC run S2N_HGHSP_THS THEN
  S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HANDSHAKE_GET_HASH_STATE_PTR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_HANDSHAKE_GET_HASH_STATE_PTR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`conn:int64`; `alg:int32`; `out:int64`; `hs:int64`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN S2N_HGHSP_PATH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `hs:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN S2N_HGHSP_PATH_TAC; ALL_TAC] THEN
  (* An algorithm above 7 *)
  ASM_CASES_TAC `7 < val(alg:int32)` THENL
   [ASM_SIMP_TAC[ARITH_RULE `7 < a ==> ~(a <= 7) /\ ~(a = 0)`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `4 < val(alg:int32) /\ ~(alg:int32 = word 1) /\
                  ~(alg = word 2) /\ ~(alg = word 3) /\ ~(alg = word 4) /\
                  ~(alg = word 5) /\ ~(alg = word 6) /\ ~(alg = word 7)`
     STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(DISCH_THEN SUBST_ALL_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_binary "<" (concl th))) THEN
      CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN ARITH_TAC;
      ALL_TAC] THEN
    S2N_HGHSP_PATH_TAC;
    ALL_TAC] THEN
  (* The algorithms 0 to 7 *)
  SUBGOAL_THEN `val(alg:int32) = 0 \/ val alg = 1 \/ val alg = 2 \/
                val alg = 3 \/ val alg = 4 \/ val alg = 5 \/ val alg = 6 \/
                val alg = 7`
   MP_TAC THENL
   [UNDISCH_TAC `~(7 < val(alg:int32))` THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN S2N_HGHSP_PATH_TAC);;
