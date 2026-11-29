(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_evp_hash_update_spec.ml: the path for no      *)
(* algorithm, the calls of EVP_MD_CTX_md and EVP_DigestUpdate through the    *)
(* PLT, with their contracts, and the cases of their results, with the error *)
(* reports. The cases of the algorithm are split before the simulation, so   *)
(* that the facts about the data (which the stores in the frame must not     *)
(* change) are there from the start. The stack region has the symbolic size  *)
(* sk + 48, handled as in s2n_evp_hash_reset_proof.ml (the frame tactics are *)
(* copies of those there).                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_update_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_EVP_HASH_UPDATE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_evp_hash_update"; "plt_tls_get_addr"; "plt_EVP_MD_CTX_md";
    "plt_EVP_DigestUpdate"];;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path: R s0 s with R the frame of the steps (an  *)
(* assumption) and R subsumed by the frame of the statement, whose stack     *)
(* region (word_sub stackpointer (word sk),sk + k) contains the frame of the *)
(* function and the stacks of the callees (ALLOC_CONTAINED_TAC).             *)
(* ------------------------------------------------------------------------- *)

let S2N_EVP_HASH_UPDATE_SUBSUMED_TAC =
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

let S2N_EVP_HASH_UPDATE_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_EVP_HASH_UPDATE_SUBSUMED_TAC;;

(* The end of a path: the postcondition, with its existentials, and the      *)
(* frame.                                                                    *)

let S2N_EVP_HASH_UPDATE_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_EVP_HASH_UPDATE_FRAME_TAC;
         REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                     UNWIND_THM2] THEN
         ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL; COND_ID] THEN NO_TAC;
         CONV_TAC WORD_RULE];;

(* The zero extensions of the size on its way to X2                          *)

let S2N_EVP_HASH_UPDATE_ZX = prove
 (`!y:int32. val(word_zx(word_zx(word_zx y:int64):int32):int64) = val y`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `y:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(y:int32) MOD 2 EXP 64 = val y` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `val(y:int32) < 2 EXP 32` THEN
    ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `val(y:int32) < 2 EXP 32` THEN ARITH_TAC);;

let S2N_EVP_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EVP_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_EVP_HASH_UPDATE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let prep =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 48):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    GHOST_INTRO_TAC `x2:int64` `read X2` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `size:int32` `x2:int64` THEN
    ARM_STEPS_TAC ex (1--6) THEN S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0] in
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `data:int64`; `size:int32`; `d:byte list`; `alg:num`;
    `ctx:int64`; `bs:byte list`; `mds:num->int64`; `m:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `mdf:int64`; `duf:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mdc,rest = CONJ_PAIR rest in
    let duc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "md" (REWRITE_RULE[evp_md_ctx_md_contract] mdc) THEN
    LABEL_TAC "update" (REWRITE_RULE[evp_digestupdate_contract] duc) THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  SUBGOAL_THEN `word alg:int32 = word 0 <=> alg = 0` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_32] THEN
    MATCH_MP_TAC(MESON[] `x = y ==> (x = 0 <=> y = 0)`) THEN
    MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `alg <= 8` THEN ARITH_TAC;
    ALL_TAC] THEN
  (* No algorithm: nothing to do *)
  ASM_CASES_TAC `alg = 0` THENL
   [prep THEN ARM_STEPS_TAC ex (7--10) THEN S2N_EVP_HASH_UPDATE_END_TAC;
    ALL_TAC] THEN
  (* The data are apart from the stack: split before the simulation *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(alg = 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= alg` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  prep THEN
  (* The call of EVP_MD_CTX_md, and its result NULL or not *)
  ARM_STEPS_TAC ex (7--11) THEN S2N_PLT_TAC ex 11 THEN
  S2N_CALL_TAC "md" ex
   [`ctx:int64`; `alg:num`; `bs:byte list`; `m:num`; `read SP s`;
    `read X30 s`] 16 THEN
  ARM_STEPS_TAC ex [17] THEN
  ASM_CASES_TAC `mds(alg:num):int64 = word 0` THEN S2N_PC_TAC[VAL_EQ_0] THENL
   [S2N_ERROR_REPORT_TAC (ex,cs) 18 THEN
    ARM_STEPS_TAC ex (46--52) THEN S2N_EVP_HASH_UPDATE_END_TAC;
    ALL_TAC] THEN
  (* The call of EVP_DigestUpdate, with the size zero-extended *)
  ARM_STEPS_TAC ex (18--21) THEN S2N_PLT_TAC ex 21 THEN
  ASSUME_TAC(ISPEC `word_zx(x2:int64):int32` S2N_EVP_HASH_UPDATE_ZX) THEN
  S2N_CALL_TAC "update" ex
   [`ctx:int64`; `data:int64`;
    `word_zx(word_zx(word_zx(word_zx(x2:int64):int32):int64):int32):int64`;
    `alg:num`; `bs:byte list`; `d:byte list`; `m:num`; `read SP s`;
    `read X30 s`] 26 THEN
  ASM_CASES_TAC `word_zx(r:int64):int32 = word 1` THENL
   [FIRST_X_ASSUM(fun th ->
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MP th) THEN ASSUME_TAC th);
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (27--28) THEN S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THENL
   [ARM_STEPS_TAC ex (29--34) THEN S2N_EVP_HASH_UPDATE_END_TAC;
    S2N_ERROR_REPORT_TAC (ex,cs) 29 THEN
    ARM_STEPS_TAC ex (57--62) THEN S2N_EVP_HASH_UPDATE_END_TAC]);;
