(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_read_uint24_spec.ml: the error report *)
(* for a NULL u, and otherwise the call of s2n_stuffer_read_bytes followed   *)
(* by the return of -1 or the loads of the three bytes from the buffer, the  *)
(* shifts and ORs and the store at u.                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint24_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_READ_UINT24_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_read_uint24"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: a list of three bytes, the three bytes of a 3-byte number in      *)
(* memory, the buffer in the frame, at stackpointer - 8, is not NULL, and    *)
(* the value that the code computes from the bytes.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_READ_UINT24_LENGTH3 = prove
 (`!l:byte list. LENGTH l = 3 ==> ?b0 b1 b2. l = [b0;b1;b2]`,
  REWRITE_TAC[ARITH_RULE `3 = SUC(SUC(SUC 0))`; LENGTH_EQ_CONS;
              LENGTH_EQ_NIL] THEN
  MESON_TAC[]);;

let S2N_STUFFER_READ_UINT24_BYTES3 = prove
 (`!(a:int64) b0 b1 b2 s.
     read (memory :> bytes(a,3)) s = num_of_bytelist [b0;b1;b2]
     ==> read (memory :> bytes8 a) s = b0 /\
         read (memory :> bytes8 (word_add a (word 1))) s = b1 /\
         read (memory :> bytes8 (word_add a (word 2))) s = b2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_BYTES_EQ_BYTELIST] THEN
  SUBGOAL_THEN `LENGTH [b0:byte;b1;b2] = 3` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[BYTELIST_OF_NUM_OF_BYTELIST; NUM_OF_BYTELIST_BOUND] THEN
  REWRITE_TAC[LENGTH; READ_COMPONENT_COMPOSE; bytelist_clauses; CONS_11] THEN
  REWRITE_TAC[BYTES8_ELEMENT; READ_ELEMENT] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;

let S2N_STUFFER_READ_UINT24_BUF_NONZERO = prove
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
(* The proof. As in s2n_stuffer_read_uint16_proof.ml, the callee's statement *)
(* is used with the contents in the state of the call as its ghost values,   *)
(* and the case of a NULL data pointer of the blob is split after the call.  *)
(* The list l of the three bytes is split into its elements first.           *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_READ_UINT24_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_READ_UINT24_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_READ_UINT24_GCC13_O2_EXEC in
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
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `l:byte list`)) THEN
    REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT2 th) THEN
      X_CHOOSE_THEN `b0:byte` (X_CHOOSE_THEN `b1:byte`
       (X_CHOOSE_THEN `b2:byte` SUBST_ALL_TAC))
      (MATCH_MP S2N_STUFFER_READ_UINT24_LENGTH3 (CONJUNCT1 th))) THEN
    ARM_STEPS_TAC ex (1--10) THEN
    SUBGOAL_THEN `read W2 s10 = word 3` ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    rb [`stuffer:int64`;
        `word_add (word_sub stackpointer (word 48)) (word 40):int64`;
        `word 3:int32`;
        `read (memory :> bytes64 (stuffer:int64)) s`;
        `read (memory :> bytes32(word_add (stuffer:int64) (word 8))) s`;
        `read (memory :> bytes32(word_add (stuffer:int64) (word 24))) s`;
        `read (memory :> bytes32(word_add (stuffer:int64) (word 28))) s`;
        `read (memory :>
               bytes(word_add (read (memory :> bytes64 (stuffer:int64)) s)
                      (word(val(read (memory :>
                         bytes32(word_add stuffer (word 24))) s))),
                     val(word 3:int32))) s`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 11
  and finish = S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  (* The return of -1 after a failed s2n_stuffer_read_bytes *)
  let failure = ARM_STEPS_TAC ex (12--17) THEN finish in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `u:int64`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `l:byte list`;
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
  SUBGOAL_THEN `val(word 3:int32) = 3` ASSUME_TAC THENL
   [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  MP_TAC(SPEC `stackpointer:int64` S2N_STUFFER_READ_UINT24_BUF_NONZERO) THEN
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
  (* Fewer than 3 bytes left; otherwise a NULL data pointer or the value *)
  ASM_CASES_TAC `val(wc:int32) < val(rc:int32) + 3` THEN
  ASM_REWRITE_TAC[] THENL
   [call THEN failure;
    call THEN ASM_CASES_TAC `bdata:int64 = word 0` THEN
    FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL [failure; ALL_TAC]] THEN
  (* The loads of the three bytes, the shifts and ORs, and the store at u *)
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_STUFFER_READ_UINT24_BYTES3 o check
   (fun th -> is_eq(concl th) &&
              rhs(concl th) = `num_of_bytelist [b0:byte;b1;b2]` &&
              free_in `s11:armstate` (concl th))) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN STRIP_TAC THEN
  ARM_STEPS_TAC ex (12--23) THEN S2N_FINAL_TAC THEN
  REWRITE_TAC[tls_num; REVERSE; APPEND; num_of_bytelist] THEN
  CONJ_TAC THENL [CONV_TAC WORD_BLAST; CONV_TAC WORD_RULE]);;
