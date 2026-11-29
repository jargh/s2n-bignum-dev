(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_evp_hash_new_spec.ml: the call of             *)
(* EVP_MD_CTX_new through the PLT, with its contract, the store of the       *)
(* result in the state, and the two cases of the result, the NULL one with   *)
(* the error report. The stack region has the symbolic size sk + 32, handled *)
(* as in s2n_evp_hash_reset_proof.ml (the frame tactics are copies of those  *)
(* there).                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_EVP_HASH_NEW_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_evp_hash_new"; "plt_tls_get_addr"; "plt_EVP_MD_CTX_new"];;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path: R s0 s with R the frame of the steps (an  *)
(* assumption) and R subsumed by the frame of the statement, whose stack     *)
(* region (word_sub stackpointer (word sk),sk + k) contains the frame of the *)
(* function and the stack of the callee (ALLOC_CONTAINED_TAC).               *)
(* ------------------------------------------------------------------------- *)

let S2N_EVP_HASH_NEW_SUBSUMED_TAC =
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

let S2N_EVP_HASH_NEW_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_EVP_HASH_NEW_SUBSUMED_TAC;;

let S2N_EVP_HASH_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EVP_HASH_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_EVP_HASH_NEW_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 32 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `nwf:int64`; `sk:num`; `ka:int64`;
    `kl:num`; `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let nwc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "new" (REWRITE_RULE[evp_md_ctx_new_contract] nwc) THEN
    STRIP_ASSUME_TAC rest) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 32):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  (* The call of EVP_MD_CTX_new and the store of its result *)
  ARM_STEPS_TAC ex (1--5) THEN S2N_PLT_TAC ex 5 THEN
  S2N_CALL_TAC "new" ex [`m:num`; `read SP s`; `read X30 s`] 10 THEN
  ARM_STEPS_TAC ex (11--12) THEN
  ASM_CASES_TAC `r:int64 = word 0` THENL
   [(* NULL: the error report *)
    S2N_PC_TAC[VAL_EQ_0] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `r:int64 = word 0`)) THEN
    S2N_ERROR_REPORT_TAC (ex,S2N_CALCULATE_STACKTRACE_TAC ex) 13 THEN
    ARM_STEPS_TAC ex (41--45) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                  UNWIND_THM2] THEN ASM_REWRITE_TAC[];
      S2N_EVP_HASH_NEW_FRAME_TAC];
    (* A new context *)
    FIRST_X_ASSUM(fun th ->
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MP th) THEN ASSUME_TAC th) THEN
    S2N_PC_TAC[VAL_EQ_0] THEN
    ARM_STEPS_TAC ex (13--16) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                  UNWIND_THM2] THEN ASM_REWRITE_TAC[];
      S2N_EVP_HASH_NEW_FRAME_TAC]]);;
