(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_pkey_evp_size_spec.ml: the cases of the NULL  *)
(* tests (split before the simulation, since the frame depends on them), the *)
(* call of EVP_PKEY_size through the PLT with its contract, and the sign of  *)
(* its result, with S2N_RUN_TAC for the paths and their error reports. The   *)
(* stack region has the symbolic size sk + 32, handled as in                 *)
(* s2n_evp_hash_new_proof.ml (the frame tactics are copies of those there).  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_evp_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_PKEY_EVP_SIZE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_pkey_evp_size"; "plt_tls_get_addr"; "plt_EVP_PKEY_size"];;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path (as in s2n_evp_hash_new_proof.ml).         *)
(* ------------------------------------------------------------------------- *)

let S2N_PKEY_EVP_SIZE_SUBSUMED_TAC =
  W(fun (asl,w) ->
    let d = rand w in
    let cth = ALLOC_FRAME_CANON_CONV d in
    let d' = rhs(concl cth) in
    let idem = prove(mk_eq(mk_binop seq_armstate d' d',d'),
                     MAYCHANGE_IDEMPOT_TAC) in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem; CONJ_TAC THEN tac]) g
      | _ -> ALLOC_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_PKEY_EVP_SIZE_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_PKEY_EVP_SIZE_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* The condition LE after CMP of a 32-bit value with 0, as the simulation    *)
(* gives it, and the implications of the hypotheses whose antecedent is an   *)
(* assumption.                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_PKEY_EVP_SIZE_LE = prove
 (`!x:int32. ~(~(x = word 0) /\ (ival x < &0 <=> ~(ival x - &0 = ival x))) <=>
             ival x <= &0`,
  GEN_TAC THEN REWRITE_TAC[INT_SUB_RZERO; GSYM IVAL_EQ_0] THEN
  INT_ARITH_TAC);;

let S2N_PKEY_EVP_SIZE_RESOLVE_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && not(is_forall(concl th)) then
      FIRST_ASSUM(fun ath ->
        if concl ath = lhand(concl th) then STRIP_ASSUME_TAC(MP th ath)
        else NO_TAC)
    else NO_TAC));;

let S2N_PKEY_EVP_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_PKEY_EVP_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_PKEY_EVP_SIZE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let size_call k =
    ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
    S2N_CALL_TAC "size" ex
     [`epk:int64`; `k:num`; `m:num`; `read SP s`; `read X30 s`] (k + 4) THEN
    ABBREV_TAC(mk_eq(`r:int64`,
      mk_comb(`read X0:armstate->int64`,
              mk_var("s"^string_of_int(k + 4),`:armstate`)))) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "plt_EVP_PKEY_size", size_call]) in
  let pc_tac =
    S2N_PC_TAC[VAL_EQ_0; WORD_SUB_0; S2N_PKEY_EVP_SIZE_LE] in
  let resolve_tac = S2N_PKEY_EVP_SIZE_RESOLVE_TAC in
  let start_tac =
    ASM_REWRITE_TAC[] THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  let final_tac =
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
    REPEAT CONJ_TAC THEN
    FIRST [S2N_PKEY_EVP_SIZE_FRAME_TAC;
           ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN NO_TAC] in
  MAP_EVERY X_GEN_TAC
   [`pkey:int64`; `out:int64`; `epk:int64`; `k:num`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 32 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `szf:int64`; `sk:num`; `ka:int64`;
    `kl:num`; `pkv:num->int64->num option`; `ksz:num->int32`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let szc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "size" (REWRITE_RULE[evp_pkey_size_contract] szc) THEN
    STRIP_ASSUME_TAC rest) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 32):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  (* The NULL tests, on which the frame depends, and their error reports *)
  ASM_CASES_TAC `pkey:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN start_tac THEN run THEN final_tac;
    ALL_TAC] THEN
  resolve_tac THEN ASM_CASES_TAC `epk:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN start_tac THEN run THEN
    pc_tac THEN run THEN final_tac;
    ALL_TAC] THEN
  resolve_tac THEN ASM_CASES_TAC `out:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN start_tac THEN run THEN
    pc_tac THEN run THEN pc_tac THEN run THEN final_tac;
    ALL_TAC] THEN
  (* The call of EVP_PKEY_size and the sign of its result *)
  resolve_tac THEN start_tac THEN run THEN pc_tac THEN run THEN
  pc_tac THEN run THEN pc_tac THEN run THEN
  ASM_CASES_TAC `ival(ksz(k:num):int32) <= &0` THEN
  pc_tac THEN run THEN final_tac);;
