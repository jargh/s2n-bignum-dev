(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_erase_and_read_spec.ml. All four      *)
(* error reports in the code can happen: for a NULL stuffer, too few bytes,  *)
(* a NULL data pointer of the stuffer with a nonzero size (after the store   *)
(* of the read cursor) and, after s2n_ensure_memmove_trace has failed, a     *)
(* NULL data pointer of the blob; the last two branch into the code of the   *)
(* first. The return after a failed s2n_blob_validate cannot happen, nor     *)
(* the return for a size of zero after the copy (the size is read again      *)
(* from the blob, which the copy does not change). For a size of zero the    *)
(* function returns 0 without calling s2n_ensure_memmove_trace or memset.    *)
(* The stack pointer is rebased so that the frames of the function and of    *)
(* its callees are at offsets from one variable.                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_erase_and_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_ERASE_AND_READ_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_stuffer_erase_and_read"; "plt_tls_get_addr"; "plt_memset"];;

(* The old read cursor, as the code computes it from the new one             *)

let S2N_STUFFER_ERASE_AND_READ_CURSOR = prove
 (`!rc n:int32.
     val rc + val n < 2 EXP 32
     ==> word_sub (word_zx (word_add n rc):int64) (word_zx n) =
         word(val rc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD_ADD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `a + b < n ==> b + a < n`] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

(* The address of the bytes read is not NULL                                 *)

let S2N_STUFFER_ERASE_AND_READ_NONNULL = prove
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

let S2N_STUFFER_ERASE_AND_READ_ZERO = prove
 (`!(a:int64) k n s.
      (!i. i < n
           ==> read (memory :> bytes8 (word_add a (word(k + i)))) s =
               word_zx(word 0:int64))
      ==> read (memory :> bytes(word_add a (word k),n)) s = 0`,
  REWRITE_TAC[WORD_ZX_0; READ_COMPONENT_COMPOSE; READ_BYTES; BYTES8_ELEMENT;
              READ_ELEMENT; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_ELIM_THM; VAL_WORD_0; MULT_CLAUSES]);;

(* An error report as S2N_ERROR_REPORT_TAC (ex,cstac) k simulates it, with   *)
(* b more instructions between the two calls of __tls_get_addr and d more    *)
(* before the call of s2n_calculate_stacktrace (here a move of -1 into w22   *)
(* or a branch into the code of another report): the 28 + b + d steps from   *)
(* the ADRP at step k up to the return of s2n_calculate_stacktrace.          *)

let S2N_STUFFER_ERASE_AND_READ_ERROR_TAC (ex,cstac) b d k =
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

let S2N_STUFFER_ERASE_AND_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_ERASE_AND_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_ERASE_AND_READ_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and bv = sim S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and mt = sim S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let report = S2N_STUFFER_ERASE_AND_READ_ERROR_TAC (ex,cs)
  and branch = S2N_PC_TAC
  and zxzx = WORD_ZX_ZX_32_64 in
  (* The arguments of s2n_ensure_memmove_trace, for the destination dst *)
  let mtargs dst =
    [dst; `word_add bdata (word(val(rc:int32))):int64`;
     `word_zx(n:int32):int64`; `x:num`; `pc:num`;
     `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
     `ea:int64`; `el:num`; `ev:num`] in
  (* For a stuffer that is not NULL, the path up to the comparison of the  *)
  (* size with the bytes left (resolved by the assumptions)                *)
  let prefix =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--9) THEN
    bv [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 10 THEN
    ARM_STEPS_TAC ex (11--16) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[zxzx]) THEN
    branch[S2N_WORD_HI_LEMMA]
  (* For a size of zero, the ghost x of the bytes read is 0 *)
  and zero_x =
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `x:num`)) THEN
    ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM)
  and finish =
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN
    REWRITE_TAC[GSYM VAL_EQ_0; zxzx] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `blob:int64`; `data:int64`;
    `n:int32`; `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`;
    `x:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 64 THEN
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
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--6) THEN report 0 0 7 THEN
    ARM_STEPS_TAC ex (35--41) THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `val(wc:int32) < val(rc:int32) + val(n:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [(* Fewer than n bytes left *)
    SUBGOAL_THEN `val(word_sub wc rc:int32) < val(n:int32)` ASSUME_TAC
    THENL [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_ARITH_TAC;
           ALL_TAC] THEN
    prefix THEN report 1 0 17 THEN ARM_STEPS_TAC ex (46--51) THEN finish;
    ALL_TAC] THEN
  (* The store of the read cursor *)
  SUBGOAL_THEN
   `~(val(word_sub wc rc:int32) < val(n:int32)) /\
    val rc + val n < 2 EXP 32 /\ val rc + val n <= val(bsize:int32) /\
    (~(bdata:int64 = word 0) /\ ~(val n = 0)
     ==> ~(word_add bdata (word(val(rc:int32))) = word 0))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC; ASM_ARITH_TAC; ASM_ARITH_TAC;
      STRIP_TAC THEN
      MATCH_MP_TAC S2N_STUFFER_ERASE_AND_READ_NONNULL THEN
      EXISTS_TAC `bsize:int32` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  prefix THEN ARM_STEPS_TAC ex (17--21) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[zxzx]) THEN
  ASM_CASES_TAC `bdata:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  branch[VAL_EQ_0] THENL
   [(* A NULL data pointer of the stuffer: nothing to do for a size of 0, *)
    (* an error report otherwise                                         *)
    ARM_STEPS_TAC ex [22] THEN RULE_ASSUM_TAC(REWRITE_RULE[zxzx]) THEN
    ASM_CASES_TAC `val(n:int32) = 0` THEN ASM_REWRITE_TAC[] THEN
    branch[] THENL
     [zero_x THEN ARM_STEPS_TAC ex (23--27) THEN finish;
      report 1 0 23 THEN ARM_STEPS_TAC ex (52--58) THEN finish];
    ALL_TAC] THEN
  (* The address of the bytes read, and the test of the size *)
  ARM_STEPS_TAC ex (22--25) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[zxzx]) THEN
  SUBGOAL_THEN
   `word_sub (word_zx (word_add n rc):int64) (word_zx (n:int32)) =
    word(val(rc:int32))`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [MATCH_MP_TAC S2N_STUFFER_ERASE_AND_READ_CURSOR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `val(n:int32) = 0` THEN ASM_REWRITE_TAC[] THEN
  branch[] THENL
   [(* Nothing to copy *)
    zero_x THEN ARM_STEPS_TAC ex (26--30) THEN finish;
    ALL_TAC] THEN
  (* The call of s2n_ensure_memmove_trace *)
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && is_neg(rand(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(word_zx(n:int32):int64) = val n` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_ZX THEN REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (26--28) THEN
  ASM_CASES_TAC `data:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL data pointer of the blob with a nonzero size: the error of *)
    (* the callee and the report of the function                         *)
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `data:int64 = word 0`)) THEN
    mt (mtargs `word 0:int64`) 29 THEN
    ARM_STEPS_TAC ex [30] THEN report 1 0 31 THEN
    ARM_STEPS_TAC ex (60--66) THEN finish;
    (* The copy, the size read again, and the call of memset *)
    mt (mtargs `data:int64`) 29 THEN
    ARM_STEPS_TAC ex [30] THEN branch[VAL_EQ_0] THEN
    ARM_STEPS_TAC ex (31--32) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[zxzx]) THEN branch[VAL_EQ_0] THEN
    ARM_STEPS_TAC ex (33--36) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[zxzx]) THEN
    S2N_PLT_TAC ex 36 THEN
    S2N_CALL_TAC "memset" ex
     [`word_add bdata (word(val(rc:int32))):int64`; `word 0:int64`;
      `word_zx(n:int32):int64`; `read X30 s`] 41 THEN
    FIRST_X_ASSUM(ASSUME_TAC o
      MATCH_MP S2N_STUFFER_ERASE_AND_READ_ZERO o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `word_zx(word 0:int64):byte`)) (concl th))) THEN
    ARM_STEPS_TAC ex (42--46) THEN finish]);;
