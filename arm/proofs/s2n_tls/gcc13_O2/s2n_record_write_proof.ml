(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_record_write_spec.ml: the iovec in the frame, *)
(* the call of s2n_record_writev through its contract, and on its success    *)
(* the comparison of the number of bytes written with the size of the blob   *)
(* (split on whether the data fit in one record), with the error report of   *)
(* S2N_ERR_FRAGMENT_LENGTH_TOO_LARGE when they do not.                       *)
(*                                                                           *)
(* The contract s2n_alerts_write_record_write_contract_gcc13_O2 of           *)
(* s2n_alerts_write_error_or_close_notify_spec.ml does not follow from this  *)
(* theorem: it quantifies over the connection without tying it to its        *)
(* regions (rr,rrl) and (rw,rwl) or to the stack (so the connection may be   *)
(* NULL, or overlap the stack), and its result is a function ok of the       *)
(* contents of (rw,rwl), whereas s2n_record_writev may fail in any state     *)
(* (its contract here leaves its errors unspecified) and its record depends  *)
(* on the record view of the connection, the region (sa,sl) and the largest  *)
(* payload mx.                                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_RECORD_WRITE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_record_write"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: zero extensions of small numbers, the sign bit of the result of   *)
(* s2n_record_writev, and the comparison of the size with that result.       *)
(* ------------------------------------------------------------------------- *)

let S2N_RW_ZX_WORD = prove
 (`!n. n < 2 EXP 32 ==> word_zx(word n:int32):int64 = word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_RW_BIT31 = prove
 (`!n. n < 2 EXP 16 ==> ~bit 31 (word_zx (word n:int64):int32)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_64; BIT_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `n MOD 2 EXP 64 = n /\ n DIV 2 EXP 31 = 0`
   STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC MOD_LT; MATCH_MP_TAC DIV_LT] THEN
    UNDISCH_TAC `n < 2 EXP 16` THEN ARITH_TAC;
    ASM_REWRITE_TAC[ODD]]);;

let S2N_RW_CMP = prove
 (`!a b. a < 2 EXP 32 /\ b < 2 EXP 32
         ==> (val(word_sub (word_zx(word_zx(word a:int32):int64):int32)
                  (word_zx(word_zx(word_zx(word b:int64):int32):int64):int32))
              = 0 <=> a = b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[WORD_ZX_WORD; DIMINDEX_32; DIMINDEX_64; VAL_EQ_0;
              WORD_SUB_EQ_0] THEN
  SUBGOAL_THEN `a < 2 EXP 64 /\ b < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [UNDISCH_TAC `a < 2 EXP 32`; UNDISCH_TAC `b < 2 EXP 32`]
    THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RECORD_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_RECORD_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_RECORD_WRITE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let final =
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `ct:byte`; `b:int64`; `bd:int64`;
    `data:byte list`; `odata:int64`; `osize:int32`; `orc:int32`;
    `owc:int32`; `sv:num`; `cv1:num`; `cv2:num`; `cv3:num`; `mx:num`;
    `rcd:num->byte->byte list->byte list`;
    `nxt:num->byte->byte list->num`; `sa:int64`; `sl:num`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let wvc,rest = CONJ_PAIR rest in
    let mxpos,wvc' = CONJ_PAIR
      (REWRITE_RULE[s2n_record_write_writev_contract_gcc13_O2] wvc) in
    let mxbnd,wvc'' = CONJ_PAIR wvc' in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC mmc THEN ASSUME_TAC msc THEN
    ASSUME_TAC mxpos THEN ASSUME_TAC mxbnd THEN
    LABEL_TAC "wv" wvc'' THEN
    STRIP_ASSUME_TAC rest) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  (* The iovec and the arguments of s2n_record_writev *)
  ARM_STEPS_TAC ex (1--11) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_RW_ZX_WORD
    (ASSUME `LENGTH(data:byte list) < 2 EXP 32`)]) THEN
  SUBGOAL_THEN `read W3 s11 = word 1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  (* The call, by the contract *)
  REMOVE_THEN "wv" (fun th ->
    MP_TAC(SPECL [`ct:byte`;
      `word_add (word_sub stackpointer (word 48)) (word 32):int64`;
      `bd:int64`; `data:byte list`; `0`; `LENGTH(data:byte list)`;
      `odata:int64`; `osize:int32`; `orc:int32`; `owc:int32`; `sv:num`;
      `read X30 s11`; `read SP s11`] th) THEN
    ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE; NONOVERLAPPING_CLAUSES;
                ADD_CLAUSES; LE_REFL] THEN
    ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      NONOVERLAPPING_TAC;
      ALL_TAC] THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ARM_BIGSTEP_TAC ex "s12") THENL
   [(* s2n_record_writev failed *)
    run THEN final;
    ALL_TAC] THEN
  (* It wrote MIN (LENGTH data) mx bytes: compare with the size *)
  SUBGOAL_THEN `MIN (LENGTH(data:byte list)) mx < 2 EXP 16` ASSUME_TAC THENL
   [UNDISCH_TAC `mx < 2 EXP 16` THEN ARITH_TAC; ALL_TAC] THEN
  run THEN
  S2N_PC_TAC[MATCH_MP S2N_RW_BIT31
    (ASSUME `MIN (LENGTH(data:byte list)) mx < 2 EXP 16`)] THEN
  run THEN
  SUBGOAL_THEN
   `(val(word_sub
          (word_zx(word_zx(word(LENGTH(data:byte list)):int32):int64):int32)
          (word_zx(word_zx(word_zx(word(MIN (LENGTH data) mx):int64):int32)
                    :int64):int32)) = 0 <=>
     LENGTH data <= mx)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`LENGTH(data:byte list)`;
                  `MIN (LENGTH(data:byte list)) mx`] S2N_RW_CMP) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `LENGTH(data:byte list) < 2 EXP 32` THEN
      UNDISCH_TAC `MIN (LENGTH(data:byte list)) mx < 2 EXP 16` THEN
      ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(data:byte list) <= mx` THEN S2N_PC_TAC[] THEN
  run THEN final);;
