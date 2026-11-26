(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_blob_zero_spec.ml: the error report for a     *)
(* NULL b, the larger of the two sizes (CMP and CSEL), the return when it is *)
(* zero, the error report for a NULL data pointer (which joins the code of   *)
(* the other one after its own debug strings), or the call of memset through *)
(* the PLT.                                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_zero_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_BLOB_ZERO_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_blob_zero"; "plt_tls_get_addr"; "plt_memset"];;

(* The value selected by the CSEL after the comparison of the two sizes      *)

let S2N_BLOB_ZERO_MAX = prove
 (`!size allocated:int32.
     val(if val allocated <= val size then size else allocated) =
     MAX (val size) (val allocated)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAX] THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* The result of memset as the value of the bytes                            *)

let S2N_BLOB_ZERO_BYTES = prove
 (`!(a:int64) n s.
      (!i. i < n ==> read (memory :> bytes8 (word_add a (word i))) s = word 0)
      ==> read (memory :> bytes(a,n)) s = 0`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES; BYTES8_ELEMENT;
              READ_ELEMENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_ELIM_THM; VAL_WORD_0; MULT_CLAUSES]);;

(* The conditional branch at the state sn, whose condition is about a        *)
(* 32-bit value zero-extended to 64 bits and truncated again                 *)

let S2N_BLOB_ZERO_BRANCH_TAC sn =
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    lhand(concl th) = mk_comb(`read PC`,mk_var(sn,`:armstate`)))) THEN
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

(* An error report that, after the ADRPs and ADDs of its debug strings,      *)
(* branches into the code of another one: the 29 steps from the ADRP at      *)
(* step k to the return of s2n_calculate_stacktrace, as S2N_ERROR_REPORT_TAC *)
(* with one more step for the branch.                                        *)

let S2N_BLOB_ZERO_JOINED_ERROR_TAC (ex,cstac) k =
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 2)) THEN S2N_PLT_TAC ex (k + 2) THEN
  S2N_CALL_TAC "tls_dbg" ex [`read X30 s`] (k + 7) THEN
  ARM_STEPS_TAC ex ((k + 8)--(k + 10)) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 11)--(k + 15)) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 16)--(k + 17)) THEN S2N_PLT_TAC ex (k + 17) THEN
  S2N_CALL_TAC "tls_errno" ex [`read X30 s`] (k + 22) THEN
  ARM_STEPS_TAC ex ((k + 23)--(k + 27)) THEN
  cstac [`pc:num`; `read X30 s`] (k + 28);;

let S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_BLOB_ZERO_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  MAP_EVERY X_GEN_TAC [`b:int64`; `data:int64`; `size:int32`;
    `allocated:int32`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `msf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "memset" (REWRITE_RULE[memset_contract] msc) THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `b:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THENL
   [(* A NULL b *)
    ARM_STEPS_TAC ex (1--3) THEN S2N_ERROR_REPORT_TAC (ex,cs) 4 THEN
    ARM_STEPS_TAC ex (32--34) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  (* The larger m of the size and the allocated size *)
  SUBGOAL_THEN `~(val(b:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ARM_STEPS_TAC ex (1--6) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `read X2 s6`)) THEN
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH; NOCARRY_WORD_SUB] THEN
  ABBREV_TAC `m = if val (allocated:int32) <= val (size:int32)
                  then size else allocated` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(m:int32) = MAX (val(size:int32)) (val(allocated:int32))`
   ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[S2N_BLOB_ZERO_MAX]; ALL_TAC] THEN
  ASM_CASES_TAC `MAX (val(size:int32)) (val(allocated:int32)) = 0` THEN
  ASM_REWRITE_TAC[] THEN ARM_STEPS_TAC ex [7] THEN
  S2N_BLOB_ZERO_BRANCH_TAC "s7" THENL
   [(* Nothing to zero *)
    ARM_STEPS_TAC ex (8--10) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  ARM_STEPS_TAC ex [8] THEN
  ASM_CASES_TAC `data:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL data pointer with a nonzero size *)
    ARM_STEPS_TAC ex [9] THEN S2N_BLOB_ZERO_JOINED_ERROR_TAC (ex,cs) 10 THEN
    ARM_STEPS_TAC ex (39--41) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  (* The call of memset with the length m zero-extended *)
  SUBGOAL_THEN `~(val(data:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ARM_STEPS_TAC ex (9--10) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `read X2 s10`)) THEN
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `val(word_zx (m:int32):int64) =
    MAX (val(size:int32)) (val(allocated:int32))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[VAL_WORD_ZX; DIMINDEX_32; DIMINDEX_64; ARITH];
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (11--12) THEN S2N_PLT_TAC ex 12 THEN
  S2N_CALL_TAC "memset" ex
   [`data:int64`; `word 0:int64`; `word_zx (m:int32):int64`;
    `read X30 s`] 17 THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP S2N_BLOB_ZERO_BYTES o
                REWRITE_RULE[WORD_ZX_0]) THEN
  ARM_STEPS_TAC ex (18--20) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;
