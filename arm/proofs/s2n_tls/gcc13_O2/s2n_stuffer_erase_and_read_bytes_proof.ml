(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_erase_and_read_bytes_spec.ml. Of the  *)
(* five error reports in the code, all can happen: for a NULL stuffer, too   *)
(* few bytes, a NULL data pointer of the blob (after the store of the read   *)
(* cursor) and, after s2n_ensure_memmove_trace has failed, a NULL data; the  *)
(* last two share code with each other and with the second. The returns     *)
(* after a failed s2n_blob_validate cannot happen. For a size of zero the    *)
(* function returns 0 without calling s2n_ensure_memmove_trace or memset.    *)
(* The stack pointer is rebased so that the frames of the function and of    *)
(* its callees are at offsets from one variable.                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_erase_and_read_bytes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_ERASE_AND_READ_BYTES_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_stuffer_erase_and_read_bytes"; "plt_tls_get_addr"; "plt_memset"];;

(* A 32-bit value zero-extended to 64 bits and truncated again               *)

let S2N_STUFFER_ERASE_AND_READ_BYTES_ZX_ZX = prove
 (`!x:int32. word_zx(word_zx x:int64):int32 = x`,
  GEN_TAC THEN MATCH_MP_TAC WORD_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

(* The condition of the "b.hi" after a 32-bit CMP a, b                       *)

let S2N_STUFFER_ERASE_AND_READ_BYTES_HI = prove
 (`!a b:int32.
     (&(val a) - &(val b):int = &(val(word_sub a b)) /\
      ~(val(word_sub a b) = 0)) <=> val b < val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD; LT_IMP_LE] THEN
  ASM_ARITH_TAC);;

(* The old read cursor, as the code computes it from the new one             *)

let S2N_STUFFER_ERASE_AND_READ_BYTES_CURSOR = prove
 (`!rc n:int32.
     val rc + val n < 2 EXP 32
     ==> word_sub (word_zx (word_add n rc):int64) (word_zx n) =
         word(val rc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD_ADD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `a + b < n ==> b + a < n`] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

(* The address of the bytes read is not NULL                                 *)

let S2N_STUFFER_ERASE_AND_READ_BYTES_NONNULL = prove
 (`!(bdata:int64) (bsize:int32) (rc:int32).
     ~(bdata = word 0) /\ val bdata + val bsize <= 2 EXP 64 /\
     val rc < val bsize
     ==> ~(word_add bdata (word(val rc)) = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `rc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(rc:int32) MOD 2 EXP 64 = val rc /\
                (val(bdata:int64) + val rc) MOD 2 EXP 64 = val bdata + val rc`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* The result of memset as the value of the bytes                            *)

let S2N_STUFFER_ERASE_AND_READ_BYTES_ZERO = prove
 (`!(a:int64) k n s.
      (!i. i < n
           ==> read (memory :> bytes8 (word_add a (word(k + i)))) s =
               word_zx(word 0:int64))
      ==> read (memory :> bytes(word_add a (word k),n)) s = 0`,
  REWRITE_TAC[WORD_ZX_0; READ_COMPONENT_COMPOSE; READ_BYTES; BYTES8_ELEMENT;
              READ_ELEMENT; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_ELIM_THM; VAL_WORD_0; MULT_CLAUSES]);;

(* The conditional branch at the current state, resolved by rewriting its   *)
(* condition with ths and the assumptions                                    *)

let S2N_STUFFER_ERASE_AND_READ_BYTES_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC ths THEN DISCH_TAC);;

(* An error report as S2N_ERROR_REPORT_TAC (ex,cstac) k simulates it, with   *)
(* b more instructions between the two calls of __tls_get_addr and d more    *)
(* before the call of s2n_calculate_stacktrace (here moves of -1 into w21    *)
(* and branches into the code of another report): the 28 + b + d steps from  *)
(* the ADRP at step k up to the return of s2n_calculate_stacktrace.          *)

let S2N_STUFFER_ERASE_AND_READ_BYTES_ERROR_TAC (ex,cstac) b d k =
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 2)) THEN S2N_PLT_TAC ex (k + 2) THEN
  S2N_CALL_TAC "tls_dbg" ex [`read X30 s`] (k + 7) THEN
  ARM_STEPS_TAC ex ((k + 8)--(k + 13 + b)) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex [k + 14 + b] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 15 + b)--(k + 16 + b)) THEN
  S2N_PLT_TAC ex (k + 16 + b) THEN
  S2N_CALL_TAC "tls_errno" ex [`read X30 s`] (k + 21 + b) THEN
  ARM_STEPS_TAC ex ((k + 22 + b)--(k + 26 + b + d)) THEN
  cstac [`pc:num`; `read X30 s`] (k + 27 + b + d);;

let S2N_STUFFER_ERASE_AND_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_ERASE_AND_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_ERASE_AND_READ_BYTES_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and bv = sim S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and mt = sim S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let report = S2N_STUFFER_ERASE_AND_READ_BYTES_ERROR_TAC (ex,cs)
  and branch = S2N_STUFFER_ERASE_AND_READ_BYTES_PC_TAC
  and zxzx = S2N_STUFFER_ERASE_AND_READ_BYTES_ZX_ZX in
  (* For a stuffer that is not NULL, the path up to the comparison of the  *)
  (* size with the bytes left (resolved by the assumptions), with the size *)
  (* the low half of X2                                                    *)
  let prefix =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
    GHOST_INTRO_TAC `x2:int64` `read X2` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    SUBGOAL_THEN `size:int32 = word_zx(x2:int64)` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `read W2 s0`)) THEN
      ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--10) THEN
    bv [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 11 THEN
    ARM_STEPS_TAC ex (12--17) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[zxzx]) THEN
    branch[S2N_STUFFER_ERASE_AND_READ_BYTES_HI]
  and finish =
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN
    REWRITE_TAC[GSYM VAL_EQ_0; zxzx] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `data:int64`; `size:int32`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `x:num`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 80 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `mmf:int64`;
    `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN ASSUME_TAC mmc THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "memset" (REWRITE_RULE[memset_contract] msc) THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL stuffer *)
    STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--4) THEN report 1 0 5 THEN
    ARM_STEPS_TAC ex (34--38) THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `val(wc:int32) < val(rc:int32) + val(size:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [(* Fewer than size bytes left *)
    SUBGOAL_THEN `val(word_sub wc rc:int32) < val(size:int32)` ASSUME_TAC
    THENL [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_ARITH_TAC;
           ALL_TAC] THEN
    prefix THEN report 0 1 18 THEN ARM_STEPS_TAC ex (47--53) THEN finish;
    ALL_TAC] THEN
  (* The store of the read cursor *)
  SUBGOAL_THEN
   `~(val(word_sub wc rc:int32) < val(size:int32)) /\
    val rc + val size < 2 EXP 32 /\ val rc + val size <= val(bsize:int32) /\
    (~(bdata:int64 = word 0) /\ ~(val size = 0)
     ==> ~(word_add bdata (word(val(rc:int32))) = word 0))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC; ASM_ARITH_TAC; ASM_ARITH_TAC;
      STRIP_TAC THEN
      MATCH_MP_TAC S2N_STUFFER_ERASE_AND_READ_BYTES_NONNULL THEN
      EXISTS_TAC `bsize:int32` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  prefix THEN ARM_STEPS_TAC ex (18--21) THEN
  ASM_CASES_TAC `bdata:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  branch[VAL_EQ_0] THENL
   [(* A NULL data pointer of the blob *)
    report 1 2 22 THEN ARM_STEPS_TAC ex (53--59) THEN finish;
    ALL_TAC] THEN
  (* The address of the bytes read, and the test of the size *)
  ARM_STEPS_TAC ex (22--25) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[zxzx]) THEN
  SUBGOAL_THEN
   `word_sub (word_zx (word_add (word_zx x2) rc):int64)
             (word_zx (word_zx (x2:int64):int32)) =
    word(val(rc:int32))`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [MATCH_MP_TAC S2N_STUFFER_ERASE_AND_READ_BYTES_CURSOR THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `val(word_zx (x2:int64):int32) = 0` THEN
  ASM_REWRITE_TAC[] THEN branch[] THENL
   [(* Nothing to copy *)
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `x:num`)) THEN
    ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    ARM_STEPS_TAC ex (26--32) THEN finish;
    ALL_TAC] THEN
  (* The call of s2n_ensure_memmove_trace *)
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && is_neg(rand(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `val(word_zx(word_zx (x2:int64):int32):int64) = val(word_zx x2:int32)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_ZX THEN REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (26--29) THEN
  ASM_CASES_TAC `data:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL data with a nonzero size: the error of the callee and the   *)
    (* report of the function                                            *)
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `data:int64 = word 0`)) THEN
    mt [`word 0:int64`; `word_add bdata (word(val(rc:int32))):int64`;
        `word_zx(word_zx (x2:int64):int32):int64`; `x:num`; `pc:num`;
        `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] 30 THEN
    ARM_STEPS_TAC ex [31] THEN report 0 2 32 THEN
    ARM_STEPS_TAC ex (62--68) THEN finish;
    (* The copy and the call of memset through the PLT *)
    mt [`data:int64`; `word_add bdata (word(val(rc:int32))):int64`;
        `word_zx(word_zx (x2:int64):int32):int64`; `x:num`; `pc:num`;
        `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] 30 THEN
    ARM_STEPS_TAC ex [31] THEN branch[VAL_EQ_0] THEN
    ARM_STEPS_TAC ex (32--35) THEN S2N_PLT_TAC ex 35 THEN
    S2N_CALL_TAC "memset" ex
     [`word_add bdata (word(val(rc:int32))):int64`; `word 0:int64`;
      `word_zx(word_zx (x2:int64):int32):int64`; `read X30 s`] 40 THEN
    FIRST_X_ASSUM(ASSUME_TAC o
      MATCH_MP S2N_STUFFER_ERASE_AND_READ_BYTES_ZERO o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `word_zx(word 0:int64):byte`)) (concl th))) THEN
    ARM_STEPS_TAC ex (41--46) THEN finish]);;
