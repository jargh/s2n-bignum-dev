(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_constant_time_equals_spec.ml. For len 0 the   *)
(* code returns 1 at once. Otherwise, for each of the four cases of NULL and *)
(* non-NULL a and b (a NULL pointer substituted by word 0), the loop over    *)
(* the len pairs of bytes is proved with ENSURES_WHILE_UP_TAC and an         *)
(* invariant that gives the accumulator exactly, as                          *)
(* s2n_constant_time_equals_acc below of the bytes read so far: those of la  *)
(* and lb, or the byte sb at data_standin for a NULL pointer.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_constant_time_equals_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONSTANT_TIME_EQUALS_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_constant_time_equals"];;

(* ------------------------------------------------------------------------- *)
(* The accumulator after i pairs of bytes x j and y j, from z, and when it   *)
(* is 0.                                                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_constant_time_equals_acc = new_recursive_definition num_RECURSION
 `(s2n_constant_time_equals_acc (x:num->byte) (y:num->byte) (z:byte) 0 =
   z) /\
  (s2n_constant_time_equals_acc x y z (SUC i) =
   word_or (s2n_constant_time_equals_acc x y z i) (word_xor (x i) (y i)))`;;

let S2N_CONSTANT_TIME_EQUALS_ACC_EQ_0 = prove
 (`!x y z n. s2n_constant_time_equals_acc x y z n = word 0 <=>
             z = word 0 /\ !j. j < n ==> x j = y j`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[s2n_constant_time_equals_acc; CONJUNCT1 LT;
                  WORD_OR_EQ_0; WORD_XOR_EQ_0; LT; GSYM CONJ_ASSOC] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lists of bytes in memory, and the zero extensions and comparisons of the  *)
(* code for the count i and the length len = word_zx x2.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CONSTANT_TIME_EQUALS_BYTELIST_EL = prove
 (`!i (a:int64) n l s.
     read (memory :> bytelist(a,n)) s = l /\ i < n
     ==> read (memory :> bytes8(word_add a (word i))) s = EL i l`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
  REWRITE_TAC[LT_SUC; LT_0; LT] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses; BYTES8_ELEMENT;
              READ_ELEMENT] THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[EL; HD; WORD_ADD_0];
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
    REWRITE_TAC[EL; TL] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`word_add a (word 1):int64`; `n':num`;
      `read (bytelist (word_add a (word 1),n')) (read memory s)`;
      `s:armstate`]) THEN
    ASM_REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_ELEMENT; READ_ELEMENT] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ADD1] THEN
    REWRITE_TAC[ADD_SYM]]);;

let S2N_CONSTANT_TIME_EQUALS_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_CONSTANT_TIME_EQUALS_LIST_EQ = prove
 (`!(l1:byte list) l2 n.
     LENGTH l1 = n /\ LENGTH l2 = n
     ==> (l1 = l2 <=> !j. j < n ==> EL j l1 = EL j l2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIST_EQ] THEN ASM_MESON_TAC[]);;

let S2N_CONSTANT_TIME_EQUALS_COUNT = prove
 (`!(x2:int64) i.
     i < val(word_zx x2:int32)
     ==> ~(val(word_sub (word i) (word_zx(word_zx x2:int32):int64)) = 0)`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`word_zx(x2:int64):int32`,`w:int32`) THEN GEN_TAC THEN
  MP_TAC(ISPEC `w:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `i < 2 EXP 64 /\ val(w:int32) < 2 EXP 64` STRIP_ASSUME_TAC
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT] THEN ASM_ARITH_TAC);;

let S2N_CONSTANT_TIME_EQUALS_LAST = prove
 (`!(x2:int64).
     val(word_sub (word(val(word_zx x2:int32)))
                  (word_zx(word_zx x2:int32):int64)) = 0`,
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; word_zx]);;

let S2N_CONSTANT_TIME_EQUALS_ZX_ZX_EQ_0 = prove
 (`!c:byte. word_zx(word_zx c:int64):int32 = word 0 <=> c = word 0`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ZX_GEN; DIMINDEX_8;
                           DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `c:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(c:byte) MOD 2 EXP 64 = val c /\
                val(c:byte) MOD 2 EXP 32 = val c`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tactics: a fact phi of the precondition as an assumption (as in           *)
(* s2n_recv_supported_sig_scheme_list_proof.ml), and rewriting of the        *)
(* assumptions about states only (so that case facts such as ~(a = word 0)  *)
(* stay).                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CONSTANT_TIME_EQUALS_PURE_TAC phi tac =
  ASM_CASES_TAC phi THENL
   [ALL_TAC;
    REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = mk_neg phi)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN tac];;

let S2N_CONSTANT_TIME_EQUALS_STATE_RULE_TAC ths =
  RULE_ASSUM_TAC(fun th ->
    if can (find_term (fun t -> is_var t && type_of t = `:armstate`))
           (concl th)
    then REWRITE_RULE ths th else th);;

(* ------------------------------------------------------------------------- *)
(* The invariant of the loop at its head (loop1) and at its test             *)
(* (loop1_test), after i pairs of bytes.                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_constant_time_equals_inv = `\i s.
    read X0 s = (if a = word 0 then word_add (word pc) (word data_standin)
                 else word_add a (word i)) /\
    read X1 s = (if b = word 0 then word_add (word pc) (word data_standin)
                 else word_add b (word i)) /\
    read X30 s = returnaddress /\
    read X4 s = word i /\ read X6 s = word_zx(word_zx(x2:int64):int32) /\
    read X7 s = (if b = word 0 then word 0 else word 1) /\
    read X8 s = (if a = word 0 then word 0 else word 1) /\
    read X2 s =
    word_zx(s2n_constant_time_equals_acc
             (\j. if a = word 0 then sb else EL j la)
             (\j. if b = word 0 then sb else EL j lb)
             (if a = word 0 \/ b = word 0 then word 1 else word 0) i) /\
    read (memory :> bytelist(a,val(word_zx x2:int32))) s = la /\
    read (memory :> bytelist(b,val(word_zx x2:int32))) s = lb /\
    read (memory :> bytes8 (word_add (word pc) (word data_standin))) s = sb`;;

(* ------------------------------------------------------------------------- *)
(* The proof. When a and b are both NULL, la and lb are the same bytes, and  *)
(* the goals la = lb that the invariant then leaves are closed by TRANS.     *)
(* ------------------------------------------------------------------------- *)

let S2N_CONSTANT_TIME_EQUALS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CONSTANT_TIME_EQUALS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONSTANT_TIME_EQUALS_GCC13_O2_EXEC in
  let same_tac =
    TRY(FIRST_ASSUM(fun th1 -> FIRST_ASSUM(fun th2 ->
      ACCEPT_TAC(TRANS (SYM th1) th2)))) in
  let casefacts (asl,w) =
    mapfilter (fun (_,th) -> let c = concl th in
      if c = `~(a:int64 = word 0)` || c = `~(b:int64 = word 0)` then th
      else failwith "") asl in
  let simp_tac = W(fun gl ->
    S2N_CONSTANT_TIME_EQUALS_STATE_RULE_TAC
     (casefacts gl @ [WORD_SUB_0; VAL_EQ_0]) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV))) in
  let loop_tac = W(fun (asl,w) ->
    let a0 = if vfree_in `a:int64` w then `a:int64` else `word 0:int64`
    and b0 = if vfree_in `b:int64` w then `b:int64` else `word 0:int64` in
    let inv = subst [a0,`a:int64`; b0,`b:int64`]
                s2n_constant_time_equals_inv in
    ENSURES_WHILE_UP_TAC `val(word_zx(x2:int64):int32)`
      `pc + s2n_constant_time_equals_loop1`
      `pc + s2n_constant_time_equals_loop1_test` inv) in
  let byte_tac p l = W(fun (asl,w) ->
    if vfree_in p w then
      SUBGOAL_THEN (subst [p,`p:int64`; l,`l:byte list`]
        `read (memory :> bytes8 (word_add p (word i))) s0 = EL i l`)
      ASSUME_TAC THENL
       [MATCH_MP_TAC S2N_CONSTANT_TIME_EQUALS_BYTELIST_EL THEN
        EXISTS_TAC `val(word_zx(x2:int64):int32)` THEN ASM_REWRITE_TAC[];
        ALL_TAC]
    else ALL_TAC) in
  let length_tac l =
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_CONSTANT_TIME_EQUALS_LENGTH o
                check (fun th -> rand(concl th) = l)) in
  (* The accumulator after one more pair, the previous one as a byte c   *)
  let acc_tac =
    W(fun (asl,w) ->
      let t = find_term (fun t -> match t with
        Comb(Comb(Comb(Comb(Const("s2n_constant_time_equals_acc",_),_),_),
                  _),i) -> i = `i:num`
      | _ -> false) w in
      SPEC_TAC(t,`c:byte`)) THEN
    GEN_TAC THEN CONV_TAC WORD_BLAST in
  let entry_tac =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    SUBGOAL_THEN `~(val(word_zx(x2:int64):int32) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (4--16) THEN simp_tac THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    REWRITE_TAC[s2n_constant_time_equals_acc; WORD_ADD_0] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN same_tac
  and body_tac =
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
    byte_tac `a:int64` `la:byte list` THEN
    byte_tac `b:int64` `lb:byte list` THEN
    ARM_STEPS_TAC ex (1--8) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; WORD_ADD_0] THEN
    REWRITE_TAC[GSYM ADD1; s2n_constant_time_equals_acc] THEN
    REPEAT CONJ_TAC THEN
    (FIRST_ASSUM(fun th1 -> FIRST_ASSUM(fun th2 ->
       ACCEPT_TAC(TRANS (SYM th1) th2))) ORELSE acc_tac)
  and back_tac =
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`x2:int64`; `i:num`] S2N_CONSTANT_TIME_EQUALS_COUNT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN same_tac
  and exit_tac =
    REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN
    MP_TAC(SPEC `x2:int64` S2N_CONSTANT_TIME_EQUALS_LAST) THEN
    DISCH_TAC THEN
    length_tac `la:byte list` THEN length_tac `lb:byte list` THEN
    ARM_STEPS_TAC ex (1--5) THEN S2N_FINAL_TAC THEN
    REWRITE_TAC[WORD_SUB_0; VAL_EQ_0; S2N_CONSTANT_TIME_EQUALS_ZX_ZX_EQ_0;
                S2N_CONSTANT_TIME_EQUALS_ACC_EQ_0] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`la:byte list`; `lb:byte list`;
                  `val(word_zx(x2:int64):int32)`]
      S2N_CONSTANT_TIME_EQUALS_LIST_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) in
  MAP_EVERY X_GEN_TAC [`a:int64`; `b:int64`; `len:int32`; `la:byte list`;
    `lb:byte list`; `pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `x2:int64` `read X2` THEN
  GHOST_INTRO_TAC `sb:byte`
   `read (memory :> bytes8 (word(pc + data_standin)))` THEN
  S2N_CONSTANT_TIME_EQUALS_PURE_TAC `len:int32 = word_zx(x2:int64)`
   (FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `read W2 s`)) THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
    MESON_TAC[]) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASM_CASES_TAC `word_zx(x2:int64):int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* len = 0 *)
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `val(word_zx(x2:int64):int32) = 0` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_WORD_0]; ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  (ASM_CASES_TAC `a:int64 = word 0` THENL
    [FIRST_X_ASSUM SUBST_ALL_TAC; ALL_TAC]) THEN
  (ASM_CASES_TAC `b:int64 = word 0` THENL
    [FIRST_X_ASSUM SUBST_ALL_TAC; ALL_TAC]) THEN
  (loop_tac THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; entry_tac; body_tac; back_tac; exit_tac]));;
