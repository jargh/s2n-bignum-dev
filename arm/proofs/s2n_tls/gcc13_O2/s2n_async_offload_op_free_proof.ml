(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_async_offload_op_free_spec.ml: splits on op   *)
(* and on the callback being NULL (the error report, and the return of 0),  *)
(* and on the callback's result r; the call through the function pointer    *)
(* (blr) with the callback's contract, and the stores of zeros (seven        *)
(* 16-byte stores of a zero vector register and an 8-byte one), joined into  *)
(* the 120 bytes of the struct by S2N_AOF_ZERO120. The stack region has the  *)
(* symbolic size n + 32, handled as in s2n_evp_hash_new_proof.ml (the frame  *)
(* tactics are copies of those there).                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_async_offload_op_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_ASYNC_OFFLOAD_OP_FREE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_async_offload_op_free"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The frame at the end of a path: R s0 s with R the frame of the steps (an  *)
(* assumption) and R subsumed by the frame of the statement, whose stack     *)
(* region (word_sub stackpointer (word n),n + k) contains the frame of the   *)
(* function and the stack of the callee (ALLOC_CONTAINED_TAC).               *)
(* ------------------------------------------------------------------------- *)

let S2N_AOF_SUBSUMED_TAC =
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

let S2N_AOF_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_AOF_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Zero words as zero bytes, and the 120 zero bytes of the struct.           *)
(* ------------------------------------------------------------------------- *)

let S2N_AOF_WORD_ZERO = prove
 (`(!(a:int64) s. read (memory :> bytes128 a) s = word 0 <=>
                  read (memory :> bytes(a,16)) s = 0) /\
   (!(a:int64) s. read (memory :> bytes64 a) s = word 0 <=>
                  read (memory :> bytes(a,8)) s = 0)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes128; bytes64; READ_COMPONENT_COMPOSE; asword; through;
              read] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_0; DIMINDEX_128;
              DIMINDEX_64] THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `2 EXP 128 = 2 EXP (8 * 16)`;
           ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`; READ_BYTES_BOUND]);;

let S2N_AOF_ZERO120 = prove
 (`!(a:int64) s.
     read (memory :> bytes128 a) s = word 0 /\
     read (memory :> bytes128(word_add a (word 16))) s = word 0 /\
     read (memory :> bytes128(word_add a (word 32))) s = word 0 /\
     read (memory :> bytes128(word_add a (word 48))) s = word 0 /\
     read (memory :> bytes128(word_add a (word 64))) s = word 0 /\
     read (memory :> bytes128(word_add a (word 80))) s = word 0 /\
     read (memory :> bytes128(word_add a (word 96))) s = word 0 /\
     read (memory :> bytes64(word_add a (word 112))) s = word 0
     ==> read (memory :> bytes(a,120)) s = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_AOF_WORD_ZERO] THEN STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE
   `120 = 16 + 16 + 16 + 16 + 16 + 16 + 16 + 8`] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; GSYM WORD_ADD_ASSOC;
              GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_ASYNC_OFFLOAD_OP_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ASYNC_OFFLOAD_OP_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_ASYNC_OFFLOAD_OP_FREE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let finish =
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    FIRST [S2N_AOF_FRAME_TAC; CONV_TAC WORD_RULE] in
  let pre =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  MAP_EVERY X_GEN_TAC
   [`op:int64`; `fp:int64`; `r:int32`; `n:num`; `cr:int64`; `cl:num`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 32 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALL; WORD_ADD_0;
              WORD_RULE `word_sub (word_add (x:int64) y) y = x`;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `op:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL op: the error report *)
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN ALLOC_STACK_TAC THEN
    SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 32):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    pre THEN run THEN finish;
    ALL_TAC] THEN
  ASM_CASES_TAC `fp:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN ALLOC_STACK_TAC THEN
  (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
    [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 32):int64)` THEN
     CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
     ALL_TAC]) THEN
  (SUBGOAL_THEN `~(val(op:int64) = 0)` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC]) THENL
   [(* No callback *)
    pre THEN ARM_STEPS_TAC ex (1--11) THEN finish;
    ALL_TAC] THEN
  (* The callback, then its result *)
  SUBGOAL_THEN `~(val(fp:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "cb" o
    REWRITE_RULE[s2n_async_offload_free_contract_gcc13_O2] o check (fun th ->
      match strip_comb(concl th) with
        (Const("s2n_async_offload_free_contract_gcc13_O2",_),_) -> true
      | _ -> false)) THEN
  ASM_CASES_TAC `r:int32 = word 0` THEN ASM_REWRITE_TAC[] THEN
  pre THEN ARM_STEPS_TAC ex (1--8) THEN
  S2N_CALL_TAC "cb" ex [`read X30 s`; `read SP s`] 9 THEN
  ARM_STEPS_TAC ex [10] THEN S2N_PC_TAC[VAL_EQ_0] THENL
   [(* 0: the struct zeroed *)
    ARM_STEPS_TAC ex (11--20) THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) = `read (memory :> bytes128 op) s20`
      then MP_TAC(SPECL [`op:int64`; `s20:armstate`] S2N_AOF_ZERO120)
      else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN finish;
    (* Otherwise -1 *)
    ARM_STEPS_TAC ex (11--14) THEN finish]);;
