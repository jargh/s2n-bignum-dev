(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_wipe_n_spec.ml: the error report for  *)
(* a NULL stuffer, the call of s2n_blob_validate (whose error cannot         *)
(* happen), the new cursors (two CMP and CSEL, normalised to MIN after each  *)
(* step), the return for nothing to wipe, the error report for a NULL        *)
(* address (ADDS and B.EQ), or the call of memset through the PLT. As for    *)
(* s2n_stuffer_skip_write, the stack pointer is rebased so that the frames   *)
(* of the function and of its callee are at offsets from one variable.       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_wipe_n_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_WIPE_N_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_wipe_n"; "plt_tls_get_addr";
                         "plt_memset"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: chains of zero extensions, the value of a CSEL ... LS as a MIN,   *)
(* a small value zero-extended, the address of the bytes wiped, and the      *)
(* bytes that memset writes as a list.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_WIPE_N_ZX_WORD = prove
 (`!k. word_zx(word k:int64):int32 = word k`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD;
    DIMINDEX_32; DIMINDEX_64; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_STUFFER_WIPE_N_ZX_CONV =
  REWRITE_CONV[WORD_ZX_ZX_32_64; WORD_ZX_TRIVIAL; S2N_STUFFER_WIPE_N_ZX_WORD];;

(* The same on the facts with zero extensions only (the conversion would    *)
(* also evaluate 2 EXP 64 in the other facts)                              *)

let S2N_STUFFER_WIPE_N_ZX_TAC =
  RULE_ASSUM_TAC(fun th ->
    if can (find_term (fun t -> is_const t && fst(dest_const t) = "word_zx"))
           (concl th)
    then CONV_RULE S2N_STUFFER_WIPE_N_ZX_CONV th else th);;

let S2N_STUFFER_WIPE_N_MIN = prove
 (`!a b:int32.
     (if ~(val b < val a) then a else b) = word(MIN (val b) (val a))`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MP_TAC(ISPEC `a:int32` VAL_BOUND) THEN MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `MIN (val(b:int32)) (val(a:int32)) MOD 2 EXP 32 = MIN (val b) (val a)`
  SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_STUFFER_WIPE_N_ZX32 = prove
 (`!k. k < 2 EXP 32 ==> word_zx(word k:int32):int64 = word k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32;
              DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 32 = k /\ k MOD 2 EXP 64 = k`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_STUFFER_WIPE_N_FACTS = prove
 (`!(n:int32) (wc:int32).
     MIN (val n) (val wc) <= val wc /\ MIN (val n) (val wc) <= val n /\
     val(word(MIN (val n) (val wc)):int32) = MIN (val n) (val wc) /\
     word_sub wc (word(MIN (val n) (val wc))) =
     word(val wc - MIN (val n) (val wc)):int32 /\
     val(word(val wc - MIN (val n) (val wc)):int32) =
     val wc - MIN (val n) (val wc) /\
     word_zx(word(val wc - MIN (val n) (val wc)):int32):int64 =
     word(val wc - MIN (val n) (val wc))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN
  MP_TAC(ISPEC `n:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `m = MIN (val(n:int32)) (val(wc:int32))` THEN
  SUBGOAL_THEN `m <= val(wc:int32) /\ m <= val(n:int32)` STRIP_ASSUME_TAC
  THENL [EXPAND_TAC "m" THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word m:int32) = m /\
                val(word(val(wc:int32) - m):int32) = val wc - m`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONJ_TAC THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUB_CASES];
    MATCH_MP_TAC S2N_STUFFER_WIPE_N_ZX32 THEN ASM_ARITH_TAC]);;

let S2N_STUFFER_WIPE_N_ADDR = prove
 (`!(bdata:int64) w m s.
     val bdata + s <= 2 EXP 64 /\ w <= s /\ m <= w /\ ~(m = 0)
     ==> (val(word_add bdata (word(w - m))) = 0 <=>
          val bdata = 0 /\ w = m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(w - m) MOD 2 EXP 64 = w - m /\
                (val(bdata:int64) + w - m) MOD 2 EXP 64 = val bdata + w - m`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(bdata:int64) + (w - m) = val bdata + w - m`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_STUFFER_WIPE_N_REPLICATE = prove
 (`!n (a:int64) k b s.
     (!i. i < n
          ==> read (memory :> bytes8(word_add a (word(k + i)))) s = b)
     ==> read (memory :> bytelist(word_add a (word k),n)) s = REPLICATE n b`,
  INDUCT_TAC THEN
  REWRITE_TAC[REPLICATE; READ_COMPONENT_COMPOSE; bytelist_clauses] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONS_11] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[LT_0; ADD_CLAUSES; READ_COMPONENT_COMPOSE; BYTES8_ELEMENT;
                READ_ELEMENT];
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i + 1`) THEN
    ASM_REWRITE_TAC[ARITH_RULE `i + 1 < SUC n <=> i < n`] THEN
    REWRITE_TAC[ARITH_RULE `k + i + 1 = (k + 1) + i`]]);;

(* An error report as S2N_ERROR_REPORT_TAC (ex,cstac) k simulates it, with   *)
(* b more instructions between the two calls of __tls_get_addr and d more    *)
(* before the call of s2n_calculate_stacktrace (here the move of -1 into     *)
(* w21 after the first call): the 28 + b + d steps from the ADRP at step k   *)
(* up to the return of s2n_calculate_stacktrace.                             *)

let S2N_STUFFER_WIPE_N_ERROR_TAC (ex,cstac) b d k =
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

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_WIPE_N_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_WIPE_N_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_WIPE_N_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and bv = sim S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and zxconv = S2N_STUFFER_WIPE_N_ZX_CONV in
  let n = `word_zx(x1:int64):int32` in
  let expand_m =
    FIRST_ASSUM(fun th ->
      let c = concl th in
      if is_eq c && rhs c = `m:num` && is_comb(lhs c) &&
         fst(strip_comb(lhs c)) = `MIN`
      then SUBST1_TAC(SYM th) else NO_TAC) in
  let finish =
    ENSURES_FINAL_STATE_TAC THEN CONV_TAC zxconv THEN
    ASM_REWRITE_TAC[SUB_0; WORD_VAL] THEN REPEAT CONJ_TAC THEN
    TRY(AP_TERM_TAC THEN ARITH_TAC) in
  let use_fact t =
    FIRST_X_ASSUM(fun th ->
      if concl th = t then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
      else NO_TAC) in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `n:int32`; `bdata:int64`;
    `size:int32`; `rc:int32`; `wc:int32`; `pc:num`; `returnaddress:int64`]
  THEN WORD_FORALL_OFFSET_TAC 64 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `msf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "memset" (REWRITE_RULE[memset_contract] msc) THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL stuffer *)
    STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--4) THEN
    S2N_STUFFER_WIPE_N_ERROR_TAC (ex,cs) 1 0 5 THEN
    ARM_STEPS_TAC ex (34--38) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `n:int32` `x1:int64` THEN
  (* The call of s2n_blob_validate and the new cursors *)
  ARM_STEPS_TAC ex (1--8) THEN
  bv [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 9 THEN
  ARM_STEPS_TAC ex (10--14) THEN
  S2N_STUFFER_WIPE_N_ZX_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_WORD_HI_LEMMA]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_STUFFER_WIPE_N_MIN]) THEN
  MP_TAC(SPECL [n; `wc:int32`] S2N_STUFFER_WIPE_N_FACTS) THEN
  ABBREV_TAC (mk_eq(`m:num`,
    list_mk_comb(`MIN`,[mk_comb(`val:int32->num`,n); `val(wc:int32)`]))) THEN
  STRIP_TAC THEN
  use_fact `word_sub (wc:int32) (word m) = word(val wc - m)` THEN
  ARM_STEPS_TAC ex [15] THEN S2N_STUFFER_WIPE_N_ZX_TAC THEN
  use_fact `word_sub (wc:int32) (word m) = word(val wc - m)` THEN
  ARM_STEPS_TAC ex (16--17) THEN S2N_STUFFER_WIPE_N_ZX_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_WORD_HI_LEMMA]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_STUFFER_WIPE_N_MIN]) THEN
  use_fact `val(word(val(wc:int32) - m):int32) = val wc - m` THEN
  ARM_STEPS_TAC ex [18] THEN S2N_STUFFER_WIPE_N_ZX_TAC THEN
  ASM_CASES_TAC `m = 0` THENL
   [(* Nothing to wipe *)
    ARM_STEPS_TAC ex (19--25) THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(word_zx(word_zx(word m:int32):int64):int32) = 0)`
  ASSUME_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV zxconv) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ARM_STEPS_TAC ex (19--21) THEN S2N_STUFFER_WIPE_N_ZX_TAC THEN
  use_fact
   `word_zx(word(val(wc:int32) - m):int32):int64 = word(val wc - m)` THEN
  MP_TAC(SPECL [`bdata:int64`; `val(wc:int32)`; `m:num`; `val(size:int32)`]
    S2N_STUFFER_WIPE_N_ADDR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "addr")] THEN
  ASM_CASES_TAC (subst [n,`n:int32`]
    `bdata:int64 = word 0 /\ val(wc:int32) <= val(n:int32)`) THENL
   [(* The error report for a NULL address *)
    SUBGOAL_THEN `val(word_add (bdata:int64) (word(val(wc:int32) - m))) = 0`
    ASSUME_TAC THENL
     [USE_THEN "addr" (fun th -> REWRITE_TAC[th]) THEN
      FIRST_X_ASSUM(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
      expand_m THEN REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "addr" (K ALL_TAC) THEN
    ARM_STEPS_TAC ex [22] THEN S2N_STUFFER_WIPE_N_ERROR_TAC (ex,cs) 1 0 23 THEN
    ARM_STEPS_TAC ex (52--57) THEN finish;
    ALL_TAC] THEN
  (* The call of memset *)
  SUBGOAL_THEN `~(val(word_add (bdata:int64) (word(val(wc:int32) - m))) = 0)`
  ASSUME_TAC THENL
   [USE_THEN "addr" (fun th -> REWRITE_TAC[th]) THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[VAL_EQ_0; DE_MORGAN_THM] THEN
    expand_m THEN
    MATCH_MP_TAC(TAUT `(~b ==> ~c) ==> (~a \/ ~b ==> ~a \/ ~c)`) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "addr" (K ALL_TAC) THEN
  ARM_STEPS_TAC ex (22--25) THEN S2N_STUFFER_WIPE_N_ZX_TAC THEN
  S2N_PLT_TAC ex 25 THEN
  (* The region that memset writes, with its length in the form of X2      *)
  SUBGOAL_THEN `val(word_zx(word m:int32):int64) = m` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_64] THEN
    MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `m <= val(wc:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add (bdata:int64) (word(val(wc:int32) - m)),
                    val(word_zx(word m:int32):int64)) (ea:int64,el:num) /\
    nonoverlapping (word_add (bdata:int64) (word(val(wc:int32) - m)),
                    val(word_zx(word m:int32):int64))
                   (word pc:int64,libs2n_size)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  S2N_CALL_TAC "memset" ex
   [`word_add (bdata:int64) (word(val(wc:int32) - m))`; `word 119:int64`;
    `word_zx(word m:int32):int64`; `read X30 s`] 30 THEN
  (* The bytes written, from the quantified postcondition of memset (which *)
  (* the next step would drop), and the frame with the length m            *)
  FIRST_X_ASSUM(fun th ->
    if concl th = `val(word_zx(word m:int32):int64) = m`
    then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP S2N_STUFFER_WIPE_N_REPLICATE o
    CONV_RULE(ONCE_DEPTH_CONV WORD_REDUCE_CONV) o
    check (is_forall o concl)) THEN
  ARM_STEPS_TAC ex (31--35) THEN finish);;
