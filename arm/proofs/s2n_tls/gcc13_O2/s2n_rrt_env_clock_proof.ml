(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the contract of the default  *)
(* clock for the clock callback of the configuration.                        *)
(*                                                                           *)
(* The environment of the driver has the contract of clock_gettime at the    *)
(* address that the loader put in its slot of the GOT (imp "clock_gettime"); *)
(* the default clock of the image meets the contract of a monotonic clock    *)
(* callback (s2n_timer_clock_contract_gcc13_O2) with that address as the     *)
(* contents cgf of the slot (S2N_CD1_TIMER_CLOCK_DEFAULT of s2n_contracts_   *)
(* discharged_1.ml, whose proof is repeated here: that file needs the specs  *)
(* of the extension callbacks, which take minutes to load).                  *)
(*                                                                           *)
(* The file also has the two facts of the environment that the precondition  *)
(* of the callee has since the clock contract has its slot: the slot of      *)
(* clock_gettime in the GOT holds the address of the function, and the       *)
(* library is initialised (the byte data_initialized is 1).                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_abs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_timer_start_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_default_monotonic_clock_spec.ml";;

let S2N_RRT_TIMER_CLOCK_DEFAULT = prove
 (`!pc cgf eloc ea el ev ctx.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     s2n_default_monotonic_clock_clock_gettime_contract cgf eloc ea el ev
     ==> s2n_timer_clock_contract_gcc13_O2
          (word(pc + s2n_default_monotonic_clock)) 256 pc ea el ev eloc 4
          ctx cgf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_timer_clock_contract_gcc13_O2; ALL] THEN
  MAP_EVERY X_GEN_TAC
   [`out:int64`; `returnaddress:int64`; `stackpointer:int64`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL
   [`out:int64`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `cgf:int64`; `eloc:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_DEFAULT_MONOTONIC_CLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC ENSURES_SUBLEMMA_THM THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `word_sub stackpointer (word 48):int64 =
      word_add (word_sub stackpointer (word 256)) (word 208)`
    SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    SUBSUMED_MAYCHANGE_TAC;
    REPEAT GEN_TAC THEN BETA_TAC THEN SIMP_TAC[]]);;

let S2N_RRT_ENV_CLOCK_STMT =
  let env_hyp = hd (conjuncts s2n_rio_hyps) in
  let body = mk_imp(env_hyp,
    `!ctx:int64. s2n_timer_clock_contract_gcc13_O2
      (word(pc + s2n_default_monotonic_clock)) 256 pc ea el ev eloc 4 ctx
      (imp "clock_gettime")`) in
  list_mk_forall(frees body,body);;

let () =
  if frees S2N_RRT_ENV_CLOCK_STMT <> [] then
    failwith "s2n_rrt_env_clock_proof: frees";;

let S2N_RRT_ENV_CLOCK = prove(S2N_RRT_ENV_CLOCK_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_env_hyp; s2n_srv_env_lib; s2n_lib_prims;
              s2n_lib_libc] THEN
  STRIP_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC S2N_RRT_TIMER_CLOCK_DEFAULT THEN ASM_REWRITE_TAC[]);;

(* the slot of clock_gettime in the GOT, from the relocations of the loader *)

let S2N_RRT_ENV_GOT_CLOCK = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + 1046224))) s =
         imp "clock_gettime"`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [0xff6d0]) th))
    else NO_TAC) THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[]);;

(* the flag of the library, set by s2n_init *)

let S2N_RRT_ENV_INIT = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes8(word(pc + 1221906))) s = word 1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_env; s2n_lib_static; s2n_lib_init] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  ASM_REWRITE_TAC[]);;
