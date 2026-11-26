(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_read_uint16_spec.ml: the error report *)
(* for a NULL u, and otherwise the call of s2n_stuffer_read_bytes followed   *)
(* by the return of -1 or the load of the two bytes from the buffer, the     *)
(* REV16 and the store at u.                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_READ_UINT16_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_read_uint16"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* As in s2n_stuffer_read_bytes_proof.ml (to move to common.ml): the end of  *)
(* a path when callees wrote the stack below the frame of the function.      *)
(* ------------------------------------------------------------------------- *)

let S2N_STACK_ADDR_CONV =
  let pth = WORD_RULE `word_sub (x:int64) y = word_add x (word_neg y)` in
  GEN_REWRITE_CONV TOP_DEPTH_CONV [pth] THENC
  GEN_REWRITE_CONV TOP_DEPTH_CONV [GSYM WORD_ADD_ASSOC] THENC
  DEPTH_CONV WORD_NUM_RED_CONV;;

let S2N_MONOTONE_MAYCHANGE_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN CONV_TAC S2N_STACK_ADDR_CONV THEN
  SUBSUMED_MAYCHANGE_TAC;;

let S2N_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN
  W(fun (asl,w) ->
    let mcjs,ocjs = partition maychange_term (conjuncts w) in
    if mcjs = [] then ALL_TAC
    else if ocjs = [] then S2N_MONOTONE_MAYCHANGE_TAC
    else
      let w' = mk_conj(list_mk_conj ocjs,list_mk_conj mcjs) in
      GEN_REWRITE_TAC I [CONJ_ACI_RULE(mk_eq(w,w'))] THEN
      CONJ_TAC THENL [ALL_TAC; S2N_MONOTONE_MAYCHANGE_TAC]) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: two bytes read as a 16-bit word, and the buffer in the frame, at  *)
(* stackpointer - 8, is not NULL.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_READ_MEMORY_BYTES_BYTES16 = prove
 (`!(m:(S,int64->byte)component) (a:int64) (s:S).
        read (m :> bytes(a,2)) s = val(read (m :> bytes16 a) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES16_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_STUFFER_READ_UINT16_BUF_NONZERO = prove
 (`!sp:int64. aligned 16 sp
              ==> ~(word_add (word_sub sp (word 48)) (word 40) = word 0)`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_RULE `word_add (word_sub (sp:int64) (word 48)) (word 40) =
                         word_sub sp (word 8)`; WORD_SUB_EQ_0] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The proof. As in s2n_stuffer_read_uint8_proof.ml, the callee's statement  *)
(* is used with the contents in the state of the call as its ghost values,   *)
(* and the case of a NULL data pointer of the blob is split after the call.  *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_READ_UINT16_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and rb = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_STUFFER_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let preserve =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19`
  and call =
    ENSURES_INIT_TAC "s0" THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rhs(concl th) = `w:int16`
      then ASSUME_TAC(REWRITE_RULE[GSYM S2N_READ_MEMORY_BYTES_BYTES16]
                        (AP_TERM `val:int16->num` th))
      else NO_TAC) THEN
    ARM_STEPS_TAC ex (1--9) THEN
    SUBGOAL_THEN `read W2 s9 = word 2` ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    rb [`stuffer:int64`;
        `word_add (word_sub stackpointer (word 48)) (word 40):int64`;
        `word 2:int32`;
        `read (memory :> bytes64 (stuffer:int64)) s`;
        `read (memory :> bytes32(word_add (stuffer:int64) (word 8))) s`;
        `read (memory :> bytes32(word_add (stuffer:int64) (word 24))) s`;
        `read (memory :> bytes32(word_add (stuffer:int64) (word 28))) s`;
        `read (memory :>
               bytes(word_add (read (memory :> bytes64 (stuffer:int64)) s)
                      (word(val(read (memory :>
                         bytes32(word_add stuffer (word 24))) s))),
                     val(word 2:int32))) s`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 10
  and finish = S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  (* The return of -1 after a failed s2n_stuffer_read_bytes *)
  let failure = ARM_STEPS_TAC ex (11--16) THEN finish
  (* The load of the two bytes, the REV16 and the store at u *)
  and success =
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_READ_MEMORY_BYTES_BYTES16; VAL_EQ]) THEN
    ARM_STEPS_TAC ex (11--18) THEN S2N_FINAL_TAC THEN
    CONJ_TAC THENL [CONV_TAC WORD_BLAST; CONV_TAC WORD_RULE] in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `u:int64`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `w:int16`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `val(word 2:int32) = 2` ASSUME_TAC THENL
   [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  MP_TAC(SPEC `stackpointer:int64` S2N_STUFFER_READ_UINT16_BUF_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* A NULL u: the error report *)
  ASM_CASES_TAC `u:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_ERROR_REPORT_TAC (ex,cs) 4 THEN
    ARM_STEPS_TAC ex (32--35) THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(u:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  (* A NULL stuffer *)
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN call THEN failure; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  preserve THEN
  (* Fewer than 2 bytes left; otherwise a NULL data pointer or the value *)
  ASM_CASES_TAC `val(wc:int32) < val(rc:int32) + 2` THEN
  ASM_REWRITE_TAC[] THENL
   [call THEN failure;
    call THEN ASM_CASES_TAC `bdata:int64 = word 0` THEN
    FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL [failure; success]]);;
