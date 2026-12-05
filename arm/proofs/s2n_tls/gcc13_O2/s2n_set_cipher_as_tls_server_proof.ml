(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_set_cipher_as_tls_server_spec.ml: the AND of  *)
(* w2 with 0xffff, the MOV of the entry length 2 to w3, and the tail call    *)
(* (B) of s2n_set_cipher_as_server, which returns to the caller's return     *)
(* address. The theorem of the callee is instantiated for the count          *)
(* word_zx cnt and the entry length 2 (S2N_SCTS_CALLEE), with the            *)
(* hypotheses and the statements of the postcondition and the frame in the   *)
(* forms of the statement of the wrapper (val (word_zx cnt) is val cnt, ...).*)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_set_cipher_as_tls_server_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SET_CIPHER_AS_TLS_SERVER_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_set_cipher_as_tls_server"];;

let S2N_SCTS_VAL_ZX = prove
 (`!cnt:int16. val (word_zx cnt:int32) = val cnt`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_16; DIMINDEX_32] THEN
  MP_TAC(ISPEC `cnt:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  DISCH_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `2 EXP 16` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_SCTS_ZX_EQ0 = prove
 (`!cnt:int16. (word_zx cnt:int32 = word 0) <=> (cnt = word 0)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; S2N_SCTS_VAL_ZX]);;

(* The predicates on the state of the specification depend on the memory    *)
(* only: they hold in a state with the same memory (the simulation keeps    *)
(* the predicates as they are, and a ghost for the memory gives the states   *)
(* to which they apply).                                                     *)

let S2N_SCTS_WIRE_SAME = prove
 (`!wire count len e (s:armstate) (s':armstate).
     read memory s' = read memory s
     ==> (s2n_sca_wire_gcc13_O2 wire count len e s' <=>
          s2n_sca_wire_gcc13_O2 wire count len e s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_sca_wire_gcc13_O2; READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[]);;

let S2N_SCTS_DATA_SAME = prove
 (`!pc n suites av cs csv svv fs fc ciph rafn cifn (s:armstate) (s':armstate).
     read memory s' = read memory s
     ==> (s2n_sca_data_gcc13_O2 pc n suites av cs csv svv fs fc ciph rafn
            cifn s' <=>
          s2n_sca_data_gcc13_O2 pc n suites av cs csv svv fs fc ciph rafn
            cifn s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_sca_data_gcc13_O2; READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[]);;

let S2N_SCTS_VAL2 = WORD_REDUCE_CONV `val (word 2:int32)`;;

(* ------------------------------------------------------------------------- *)
(* The theorem of s2n_set_cipher_as_server for the count word_zx cnt and the *)
(* entry length 2, generalized over the variables of the statement of the    *)
(* wrapper (the same, with cnt for count and len).                           *)
(* ------------------------------------------------------------------------- *)

let S2N_SCTS_CALLEE =
  let th = S2N_SET_CIPHER_AS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vars = fst(strip_forall(concl th)) in
  let wvars = fst(strip_forall
   S2N_SET_CIPHER_AS_TLS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT) in
  let cnt = find (fun v -> fst(dest_var v) = "cnt") wvars in
  let inst = map (fun v ->
    match fst(dest_var v) with
      "count" -> mk_comb(`word_zx:int16->int32`,cnt)
    | "len" -> `word 2:int32`
    | _ -> v) vars in
  let th1 = SPECL inst th in
  let th2 = REWRITE_RULE[S2N_SCTS_VAL_ZX; S2N_SCTS_ZX_EQ0; S2N_SCTS_VAL2;
              ARITH_RULE `2 - 2 = 0`; ARITH_RULE `2 <= 2`; WORD_ADD_0] th1 in
  GENL wvars th2;;

(* The arguments of the callee theorem: the variables of the statement, with *)
(* the security policy pol replaced by its value (which STRIP_TAC            *)
(* substitutes for it).                                                      *)

let S2N_SCTS_ARGS =
  map (fun v ->
    match fst(dest_var v) with
      "returnaddress" -> `read X30 s`
    | "stackpointer" -> `read SP s`
    | "pol" -> `if override:int64 = word 0 then cpolicy else override`
    | _ -> v)
   (fst(strip_forall
     S2N_SET_CIPHER_AS_TLS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT));;

let S2N_SET_CIPHER_AS_TLS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SET_CIPHER_AS_TLS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SET_CIPHER_AS_TLS_SERVER_GCC13_O2_EXEC in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  (* The conditions of the frame *)
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `sec:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `pol:int64 = (if override:int64 = word 0
                                then cpolicy else override)`
    then SUBST_ALL_TAC th else NO_TAC) THEN
  GHOST_INTRO_TAC `x2:int64` `read X2` THEN
  GHOST_INTRO_TAC `m0:int64->byte` `read memory` THEN
  ENSURES_INIT_TAC "s0" THEN
  (* The predicates of the precondition, for the states with the memory m0 *)
  TRY(SUBGOAL_THEN
   `!s':armstate. read memory s' = m0
     ==> s2n_sca_wire_gcc13_O2 wire (word_zx (cnt:int16)) (word 2) e s' /\
         s2n_sca_data_gcc13_O2 pc (val (ncs:int16)) suites av cs csv svv fs
           fc ciph rafn cifn s'` ASSUME_TAC THENL
    [X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
     MP_TAC(SPECL [`wire:int64`; `word_zx (cnt:int16):int32`; `word 2:int32`;
                   `e:num->int16`; `s0:armstate`; `s':armstate`]
            S2N_SCTS_WIRE_SAME) THEN
     MP_TAC(SPECL [`pc:num`; `val (ncs:int16)`; `suites:int64`; `av:byte`;
                   `cs:num->int64`; `csv:num->num`; `svv:num->num`;
                   `fs:num->int64`; `fc:num->int64`; `ciph:num->int64`;
                   `rafn:num->int64`; `cifn:num->int64`; `s0:armstate`;
                   `s':armstate`] S2N_SCTS_DATA_SAME) THEN
     ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
     ALL_TAC]) THEN
  (* The 16-bit count is the low half of X2 (in the form that the steps do
     not use to rewrite the goal) *)
  (SUBGOAL_THEN `word_zx(x2:int64):int16 = cnt` ASSUME_TAC THENL
    [FIRST_X_ASSUM(MP_TAC o check (fun th ->
       is_eq(concl th) && lhand(concl th) = `read (W2 :> bottom_16) s0`)) THEN
     ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                     READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                     DIMINDEX_16] THEN
     DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST;
     ALL_TAC]) THEN
  ARM_STEPS_TAC ex (1--3) THEN
  TRY(FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term ((=) `s2n_sca_data_gcc13_O2`)) (concl th)
    then MP_TAC(SPEC `s3:armstate` th) THEN ANTS_TAC THENL
          [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]
    else NO_TAC)) THEN
  (* The arguments of the call, then the equation is no longer needed *)
  (SUBGOAL_THEN `read W2 s3 = word_zx (cnt:int16):int32 /\
                 read W3 s3 = word 2:int32` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                     READ_ZEROTOP_32] THEN
     FIRST_X_ASSUM(MP_TAC o check (fun th ->
       concl th = `word_zx(x2:int64):int16 = cnt`)) THEN
     DISCH_THEN(SUBST1_TAC o SYM) THEN
     CONJ_TAC THENL [CONV_TAC WORD_BLAST; CONV_TAC WORD_REDUCE_CONV];
     ALL_TAC]) THEN
  UNDISCH_THEN `word_zx(x2:int64):int16 = cnt` (K ALL_TAC) THEN
  (* The conditions of the regions of the hypotheses, in the forms that the
     preconditions of the callee need *)
  (ASM_CASES_TAC `wire:int64 = word 0` THENL
    [FIRST_X_ASSUM(fun th ->
       if concl th = `wire:int64 = word 0` then ASSUME_TAC(EQT_INTRO th)
       else NO_TAC);
     REPEAT(FIRST_X_ASSUM(fun th ->
       if is_imp(concl th) && lhand(concl th) = `~(wire:int64 = word 0)`
       then MAP_EVERY ASSUME_TAC
              (CONJUNCTS(MP th (ASSUME `~(wire:int64 = word 0)`)))
       else NO_TAC))]) THEN
  (ASM_CASES_TAC `psk:int64 = word 0` THENL
    [FIRST_X_ASSUM(fun th ->
       if concl th = `psk:int64 = word 0` then ASSUME_TAC(EQT_INTRO th)
       else NO_TAC);
     REPEAT(FIRST_X_ASSUM(fun th ->
       if is_imp(concl th) && lhand(concl th) = `~(psk:int64 = word 0)`
       then MAP_EVERY ASSUME_TAC
              (CONJUNCTS(MP th (ASSUME `~(psk:int64 = word 0)`)))
       else NO_TAC))]) THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_SCTS_CALLEE)
   S2N_SCTS_ARGS 4 THEN
  S2N_FINAL_TAC);;
