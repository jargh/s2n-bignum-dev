(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_evp_hash_copy_spec.ml: the paths for no       *)
(* algorithm and for a NULL context (with its error report), the call of     *)
(* EVP_MD_CTX_copy_ex through the PLT, with its contract, and the two cases  *)
(* of its result. The stack region has the symbolic size sk + 16, handled as *)
(* in s2n_evp_hash_reset_proof.ml (the frame tactics are copies of those     *)
(* there).                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_copy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_EVP_HASH_COPY_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_evp_hash_copy"; "plt_tls_get_addr"; "plt_EVP_MD_CTX_copy_ex"];;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path: R s0 s with R the frame of the steps (an  *)
(* assumption) and R subsumed by the frame of the statement, whose stack     *)
(* region (word_sub stackpointer (word sk),sk + k) contains the frame of the *)
(* function and the stacks of the callees (ALLOC_CONTAINED_TAC).             *)
(* ------------------------------------------------------------------------- *)

let S2N_EVP_HASH_COPY_SUBSUMED_TAC =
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

let S2N_EVP_HASH_COPY_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_EVP_HASH_COPY_SUBSUMED_TAC;;

(* The end of a path: the postcondition, with its existentials, and the      *)
(* frame.                                                                    *)

let S2N_EVP_HASH_COPY_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_EVP_HASH_COPY_FRAME_TAC;
         REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                     UNWIND_THM2] THEN
         ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; COND_ID] THEN NO_TAC;
         CONV_TAC WORD_RULE];;

let S2N_EVP_HASH_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EVP_HASH_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_EVP_HASH_COPY_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  MAP_EVERY X_GEN_TAC
   [`to:int64`; `from:int64`; `alg:num`; `tctx:int64`; `fctx:int64`;
    `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 16 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `cpf:int64`; `sk:num`; `ka:int64`;
    `kl:num`; `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let cpc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "copy" (REWRITE_RULE[evp_md_ctx_copy_ex_contract] cpc) THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 16):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `word alg:int32 = word 0 <=> alg = 0` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_32] THEN
    MATCH_MP_TAC(MESON[] `x = y ==> (x = 0 <=> y = 0)`) THEN
    MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `alg <= 8` THEN ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  (* No algorithm: nothing to copy *)
  ARM_STEPS_TAC ex (1--2) THEN
  ASM_CASES_TAC `alg = 0` THEN S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0] THENL
   [ARM_STEPS_TAC ex (3--4) THEN S2N_EVP_HASH_COPY_END_TAC; ALL_TAC] THEN
  (* A NULL context in to *)
  ARM_STEPS_TAC ex (3--6) THEN
  ASM_CASES_TAC `tctx:int64 = word 0` THEN S2N_PC_TAC[VAL_EQ_0] THENL
   [S2N_ERROR_REPORT_TAC (ex,cs) 7 THEN
    ARM_STEPS_TAC ex (35--38) THEN S2N_EVP_HASH_COPY_END_TAC;
    ALL_TAC] THEN
  (* The call of EVP_MD_CTX_copy_ex *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    can (find_term ((=) `tctx:int64`)) (lhand(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ARM_STEPS_TAC ex (7--8) THEN S2N_PLT_TAC ex 8 THEN
  S2N_CALL_TAC "copy" ex
   [`tctx:int64`; `fctx:int64`; `m:num`; `read SP s`; `read X30 s`] 13 THEN
  ASM_CASES_TAC `word_zx(r:int64):int32 = word 1` THENL
   [FIRST_X_ASSUM(fun th ->
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MP th) THEN ASSUME_TAC th);
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (14--15) THEN S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THENL
   [ARM_STEPS_TAC ex (16--18) THEN S2N_EVP_HASH_COPY_END_TAC;
    S2N_ERROR_REPORT_TAC (ex,cs) 16 THEN
    ARM_STEPS_TAC ex (44--47) THEN S2N_EVP_HASH_COPY_END_TAC]);;
