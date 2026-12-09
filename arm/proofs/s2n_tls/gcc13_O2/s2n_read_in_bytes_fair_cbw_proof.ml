(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_read_in_bytes_fair_cbw_spec.ml: the proof of  *)
(* s2n_read_in_bytes_fair_proof.ml (the loop is proved by induction on the   *)
(* number of bytes still needed, S2N_RIC_LOOP, from its header, for the      *)
(* bytes received since the start: a round computes the length L asked for,  *)
(* calls s2n_connection_recv_stuffer and checks its result with              *)
(* s2n_io_check_read_result, after s2n_atomic_flag_set for the end of the    *)
(* stream) with the callback contract s2n_recv_contract_of1 fair at the      *)
(* window cbw, and s2n_connection_recv_stuffer at the window cbw as callee   *)
(* (s2n_connection_recv_stuffer_fair_cbw_spec.ml). The loop carries outp of  *)
(* the region of the callback as it was, and in the failing outcomes that,   *)
(* if fair holds and the code is IO_BLOCKED, the input is empty: the code is *)
(* IO_BLOCKED only after a failure of the callback with errno 11 (the callee *)
(* states that the input is empty then, as every call asks for a positive    *)
(* number of bytes); after an end of the stream the code is CLOSED, and      *)
(* after the failures that do not call the callback errno is 0 (the function *)
(* clears it before each call), so the code is IO.                           *)
(*                                                                           *)
(* The window of the callee, W = (word_sub (word_sub stackpointer (word 80)) *)
(* (word(64 + cbw)),64 + cbw), is the bottom part of the stack region of the *)
(* statement, and the proof keeps it as a separate region: the numeric       *)
(* window of the committed proof (the top 400 bytes of the region) gets its  *)
(* facts from those of the region by the lemmas of s2n_skmono_proof.ml, the  *)
(* facts about W come from those of the region by the lemmas of              *)
(* s2n_cbw_lemmas.ml, and the frame of the committed proof with W as one     *)
(* more component is subsumed by the frame of the statement.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_in_bytes_fair_cbw_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cbw_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_READ_IN_BYTES_FAIR_CBW_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_read_in_bytes"; "plt_tls_get_addr";
                         "plt_errno_location"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: lists, the length asked for, results and the high water mark.     *)
(* ------------------------------------------------------------------------- *)

let S2N_RIC_SUB_LIST_SUB_LIST = prove
 (`!(l:A list) j n m p.
     m + p <= n ==> SUB_LIST(m,p) (SUB_LIST(j,n) l) = SUB_LIST(j + m,p) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES] THEN
  INDUCT_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES]] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[LE; ADD_EQ_0] THEN SIMP_TAC[SUB_LIST_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES] THEN
  INDUCT_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; LE_SUC] THEN
    DISCH_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `n:num`; `0`; `p:num`]) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];
    REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES] THEN GEN_TAC THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `n:num`; `m:num`; `p:num`]) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_RIC_BYTELIST_STEP = prove
 (`!(a:int64) (l:byte list) j k s.
     j + k <= LENGTH l /\
     read (memory :> bytelist(a,j)) s = SUB_LIST(0,j) l /\
     read (memory :> bytelist(word_add a (word j),k)) s = SUB_LIST(j,k) l
     ==> read (memory :> bytelist(a,j + k)) s = SUB_LIST(0,j + k) l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`a:int64`,`pc:int64`;
               `SUB_LIST(0,j) (l:byte list)`,`l1:byte list`;
               `SUB_LIST(j,k) (l:byte list)`,`l2:byte list`;
               `read memory s`,`s:int64->byte`]
          (INST_TYPE [`:64`,`:A`] read_bytelist_append)) THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST; SUB_0] THEN
  SUBGOAL_THEN `MIN j (LENGTH(l:byte list)) = j /\ MIN k (LENGTH l - j) = k`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[MIN] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM(REWRITE_RULE[ADD_CLAUSES]
    (ISPECL [`l:byte list`; `j:num`; `k:num`; `0`] SUB_LIST_SPLIT))] THEN
  ASM_REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE]);;

let S2N_RIC_BYTELIST_0 = prove
 (`!(a:int64) s. read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses]);;

(* The bytes still needed, as the code computes them *)

let S2N_RIC_NEED = prove
 (`!len wc rc:int32.
     val rc <= val wc /\ val wc < val rc + val len
     ==> word_add (word_sub len wc) rc = word((val rc + val len) - val wc)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(wc:int32) <= val(rc:int32) + val(len:int32)` ASSUME_TAC
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[WORD_SUB; WORD_ADD; WORD_VAL] THEN
  CONV_TAC WORD_RULE);;

let S2N_RIC_VAL_WORD32 = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int32) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* The carry flag of a 32-bit CMP a, b *)

let S2N_RIC_CS = prove
 (`!a b:int32.
     &(val a) - &(val b):int = &(val(word_sub a b)) <=> val b <= val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD; LT_IMP_LE] THEN
  ASM_ARITH_TAC);;

(* The sign extension of a callee's nonnegative 32-bit result (sxtw) *)

let S2N_RIC_SXFROM = prove
 (`!k. k < 2 EXP 31
       ==> word_sxfrom 31 (word_subword (word k:int64) (0,32):int64):int64 =
           word k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SXFROM; BIT_WORD_SUBWORD; BIT_WORD;
              DIMINDEX_64] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MIN_CONV) THEN
  ASM_CASES_TAC `i < 31` THENL
   [ASM_SIMP_TAC[ARITH_RULE `i < 31 ==> MIN 31 i = i`] THEN
    ASM_SIMP_TAC[ARITH_RULE `i < 31 ==> i < 32 /\ i < 64`];
    SUBGOAL_THEN `MIN 31 i = 31` SUBST1_TAC THENL
     [UNDISCH_TAC `~(i < 31)` THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `k DIV 2 EXP 31 = 0 /\ k DIV 2 EXP i = 0`
     (fun th -> REWRITE_TAC[th; ARITH]) THEN
    CONJ_TAC THEN MATCH_MP_TAC DIV_LT THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP 31` THEN
    ASM_REWRITE_TAC[LE_EXP] THEN UNDISCH_TAC `~(i < 31)` THEN ARITH_TAC]);;

let S2N_RIC_SXFROM_0 = prove
 (`word_sxfrom 31 (word 0:int64):int64 = word 0`,
  REWRITE_TAC[word_sxfrom; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_SHL_0; WORD_ISHR_0] THEN CONV_TAC WORD_REDUCE_CONV);;

let S2N_RIC_IVAL = prove
 (`!k. 0 < k /\ k < 2 EXP 31
       ==> &0 < ival(word k:int64) /\ ~(ival(word k:int64) < &0) /\
           ~(word k:int64 = word 0)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word k:int64) = k` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ival(word k:int64) = &k` ASSUME_TAC THENL
   [REWRITE_TAC[ival; DIMINDEX_64] THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT; INT_LT_REFL] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0] THEN ASM_ARITH_TAC);;

(* The high water mark after more bytes *)

let S2N_RIC_MAXN = prove
 (`!h w k. h < 2 EXP 32 /\ w + k < 2 EXP 32
           ==> word(MAX (val(word(MAX h w):int32)) (w + k)):int32 =
               word(MAX h (w + k))`,
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `val(word(MAX h w):int32) = MAX h w` SUBST1_TAC THENL
   [MATCH_MP_TAC S2N_RIC_VAL_WORD32 THEN REWRITE_TAC[MAX] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MAX] THEN ARITH_TAC]);;

let S2N_RIC_VAL_MAX = prove
 (`!h w. h < 2 EXP 32 /\ w < 2 EXP 32
         ==> val(word(MAX h w):int32) = MAX h w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_RIC_VAL_WORD32 THEN
  REWRITE_TAC[MAX] THEN ASM_ARITH_TAC);;

(* The codes of the errors differ (the code of a failure is IO_BLOCKED only *)
(* if errno is 11)                                                           *)

let S2N_RIC_NUM_FACTS = prove
 (`~(word 0:int32 = word 11) /\
   ~(word S2N_ERR_IO:int32 = word S2N_ERR_IO_BLOCKED) /\
   ~(word S2N_ERR_CLOSED:int32 = word S2N_ERR_IO_BLOCKED)`,
  CONV_TAC(DEPTH_CONV WORD_RED_CONV));;

(* ------------------------------------------------------------------------- *)
(* Simulation helpers.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_RIC_STATE_NUM w =
  match rand w with
    Var(sn,_) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1))
  | _ -> failwith "S2N_RIC_STATE_NUM";;

let S2N_RIC_AT tm k =
  vsubst [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`] tm;;

let S2N_RIC_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_READ_IN_BYTES_FAIR_CBW_GCC13_O2_EXEC, th);;

(* The 32-bit length L in w2 at the call of s2n_connection_recv_stuffer      *)
(* (after the csel for recv_buffering, resolved by the facts about L)        *)

let S2N_RIC_W2_TAC k =
  SUBGOAL_THEN (S2N_RIC_AT `read W2 s = (L:int32)` k) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
    REWRITE_TAC[S2N_RIC_CS] THEN ASM_REWRITE_TAC[] THEN
    TRY(COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
        TRY(MATCH_MP_TAC(TAUT `F ==> p`) THEN S2N_VAL_ARITH_TAC));
    ALL_TAC];;

let S2N_RIC_CRS_TAC k =
  S2N_RIC_W2_TAC (k - 1) THEN
  S2N_RIC_SIM
   S2N_CONNECTION_RECV_STUFFER_FAIR_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`stuffer:int64`; `conn:int64`; `L:int32`; `recvf:int64`; `ctx:int64`;
    `bdata:int64`; `size:int32`; `wc:int32`;
    `word(MAX (val(hwm0:int32)) (val(wc:int32))):int32`; `fl:byte`;
    `st:num`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `errf:int64`; `eloc:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`; `io:int64`; `iol:num`; `inp:num->byte list`;
    `intr:num->num`; `outp:num->byte list`; `fair:bool`; `cbw:num`] k;;

(* s2n_io_check_read_result for the value v of X0 at the call: its theorem  *)
(* specialized to v, with its conditions reduced for a numeral v (for a     *)
(* symbolic v the assumptions decide them); errno is abbreviated if its     *)
(* value is not known                                                       *)

let S2N_RIC_IOCRR_TAC k =
  W(fun (asl,w) ->
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    let x0 = mk_comb(`read X0:armstate->int64`,s) in
    let v = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
               lhand(concl th) = x0) asl))) in
    let etm = mk_comb(`read (memory :> bytes32 eloc)`,s) in
    let have_e = exists (fun (_,th) -> is_eq(concl th) &&
                                      lhand(concl th) = etm) asl in
    let th0 =
      SPEC v S2N_IO_CHECK_READ_RESULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
    let th1 = if can (find_term is_var) v then th0 else
      CONV_RULE(ONCE_DEPTH_CONV(fun t ->
        if is_comb t && rator t = `ival:int64->int` then WORD_REDUCE_CONV t
        else failwith "") THENC DEPTH_CONV INT_RED_CONV THENC
        REWRITE_CONV[WORD_EQ_0; VAL_WORD_0] THENC
        DEPTH_CONV WORD_RED_CONV) th0 in
    (if have_e then ALL_TAC
     else ABBREV_TAC(mk_eq(mk_var("e"^string_of_int k,`:int32`),etm))) THEN
    S2N_RIC_SIM th1 [`read (memory :> bytes32 eloc) s`;
                     `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                     `errf:int64`; `eloc:int64`; `tlsb:int64`; `ea:int64`;
                     `el:num`; `ev:num`] k);;

let S2N_RIC_RUN_TAC =
  let cs =
    S2N_CALCULATE_STACKTRACE_TAC S2N_READ_IN_BYTES_FAIR_CBW_GCC13_O2_EXEC
  and afs =
    S2N_RIC_SIM S2N_ATOMIC_FLAG_SET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  S2N_RUN_TAC (S2N_READ_IN_BYTES_FAIR_CBW_GCC13_O2_EXEC,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_recv_stuffer", S2N_RIC_CRS_TAC;
    layout "s2n_io_check_read_result", S2N_RIC_IOCRR_TAC;
    layout "s2n_atomic_flag_set",
    (fun k -> afs [`read X0 s`; `pc:num`; `read X30 s`] k)]);;

(* Run, resolving the test of recv_buffering if the run stops there *)

let S2N_RIC_GO_TAC =
  S2N_RIC_RUN_TAC THEN TRY(S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN S2N_RIC_RUN_TAC);;

(* Abbreviations of the values whose val facts CONTAINED_TAC needs           *)

let S2N_RIC_ABBREV_TAC =
  SUBGOAL_THEN `word(val(wc:int32)):int32 = wc` ASSUME_TAC THENL
   [REWRITE_TAC[WORD_VAL]; ALL_TAC] THEN
  ABBREV_TAC `wcn = val(wc:int32)` THEN ABBREV_TAC `w0n = val(wc0:int32)` THEN
  ABBREV_TAC `ln = val(L:int32)` THEN ABBREV_TAC `szn = val(size:int32)`;;

(* The end of a path that fails after the bytes received before (m = j)     *)

(* The code is IO_BLOCKED only if errno is 11, which the callee has from a   *)
(* failure of the callback, and then the fair callback had no input          *)

let S2N_RIC_EXTRA_TAC =
  REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[S2N_RIC_NUM_FACTS] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    can (find_term ((=) `word 11:int32`)) (concl th) &&
    can (find_term ((=) `fair:bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[];;

let S2N_RIC_FAIL_FINAL_TAC =
  S2N_RIC_ABBREV_TAC THEN S2N_FINAL_TAC THEN EXISTS_TAC `j:num` THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; SUB_0; SUB_LIST_LENGTH; S2N_RIC_NUM_FACTS] THEN
  ASM_SIMP_TAC[S2N_RIC_VAL_MAX; ARITH_RULE `MAX (MAX a b) b = MAX a b`] THEN
  REPEAT CONJ_TAC THEN
  TRY(COND_CASES_TAC THEN
      FIRST [MATCH_MP_TAC(TAUT `F ==> p`) THEN S2N_VAL_ARITH_TAC;
             S2N_RIC_EXTRA_TAC]);;

(* A round in which s2n_connection_recv_stuffer fails at once              *)

let S2N_RIC_BAD_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_RIC_GO_TAC THEN
  S2N_RIC_FAIL_FINAL_TAC;;

(* After the call: the state of the callback, abbreviated                   *)

let S2N_RIC_ABBREV_IO_TAC =
  W(fun (asl,w) ->
    ABBREV_TAC(mk_eq(`st1:num`,
      mk_comb(`read (memory :> bytes(io,iol))`, rand w))));;

(* k = 0: the end of the stream                                              *)

let S2N_RIC_K0_TAC =
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUBWORD_0; S2N_RIC_SXFROM_0]) THEN
  S2N_PC_TAC[S2N_RIC_SXFROM_0; WORD_ZX_0; VAL_WORD_0] THEN
  S2N_RIC_RUN_TAC THEN S2N_RIC_FAIL_FINAL_TAC;;

(* k > 0: the check of the result and the counter, up to the test of the    *)
(* bytes left                                                                *)

let S2N_RIC_KPOS_TAC =
  SUBGOAL_THEN `0 < k` ASSUME_TAC THENL
   [UNDISCH_TAC `~(k = 0)` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `k:num` S2N_RIC_IVAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP S2N_RIC_SXFROM
                               (ASSUME `k < 2 EXP 31`)]) THEN
  SUBGOAL_THEN `word_zx(word k:int64):int32 = word k /\ val(word k:int32) = k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_64] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `k < 2 EXP 31` THEN ARITH_TAC;
      MATCH_MP_TAC S2N_RIC_VAL_WORD32 THEN UNDISCH_TAC `k < 2 EXP 31` THEN
      ARITH_TAC];
    ALL_TAC] THEN
  S2N_PC_TAC[] THEN S2N_RIC_RUN_TAC THEN
  SUBGOAL_THEN `val(wc:int32) + k <= val(size:int32)` ASSUME_TAC THENL
   [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word(val(wc:int32) + k):int32) = val wc + k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RIC_VAL_WORD32 THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_sub (word(val(wc:int32) + k)) rc:int32) =
    (val wc + k) - val(rc:int32)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
    SUBGOAL_THEN `val(rc:int32) <= val(wc:int32) + k`
     (fun th -> REWRITE_TAC[th]) THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC];;

(* After k bytes: the facts in the forms of the induction hypothesis and of *)
(* the postcondition (the input left, all the bytes since the start, the    *)
(* high water mark)                                                          *)

let S2N_RIC_POST_CALL_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN `k <= LENGTH(inp0:byte list) - j` ASSUME_TAC THENL
     [UNDISCH_TAC
       `k <= LENGTH(SUB_LIST(j,LENGTH inp0 - j) (inp0:byte list))` THEN
      REWRITE_TAC[LENGTH_SUB_LIST] THEN ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = `(inp:num->byte list) st1`)) THEN
    MP_TAC(ISPECL [`inp0:byte list`; `j:num`; `LENGTH(inp0:byte list) - j`;
                   `k:num`; `(LENGTH(inp0:byte list) - j) - k`]
                  S2N_RIC_SUB_LIST_SUB_LIST) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `k <= LENGTH(inp0:byte list) - j` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[LENGTH_SUB_LIST; MIN; LE_REFL] THEN
    REWRITE_TAC[ARITH_RULE `(l - j) - k = l - (j + k)`] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     (vsubst [s,`s:armstate`]
       `read (memory :> bytelist(word_add bdata (word(val(wc0:int32))),
                                 j + k)) s =
        SUB_LIST(0,j + k) (inp0:byte list)`)
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_RIC_BYTELIST_STEP THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `k <= LENGTH(inp0:byte list) - j` THEN
        UNDISCH_TAC `j <= LENGTH(inp0:byte list)` THEN ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`inp0:byte list`; `j:num`; `LENGTH(inp0:byte list) - j`;
                     `0`; `k:num`] S2N_RIC_SUB_LIST_SUB_LIST) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `k <= LENGTH(inp0:byte list) - j` THEN ARITH_TAC;
        REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM)] THEN
      REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) =
      vsubst [s,`s:armstate`]
       `read (memory :> bytes32(word_add stuffer (word 32))) s`)) THEN
    MP_TAC(SPECL [`val(hwm0:int32)`; `val(wc:int32)`; `k:num`]
                 S2N_RIC_MAXN) THEN
    ANTS_TAC THENL [CONJ_TAC THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC);;

(* The test of the bytes left: done (enough bytes) or another round          *)

let S2N_RIC_TEST_TAC done_case =
  (if done_case then
     SUBGOAL_THEN `val(len:int32) <= (val(wc:int32) + k) - val(rc:int32)`
     ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC]
   else
     SUBGOAL_THEN `~(val(len:int32) <= (val(wc:int32) + k) - val(rc:int32))`
     ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC]) THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_RIC_CS];;

(* The end of a path with enough bytes (m = j + k)                           *)

let S2N_RIC_DONE_FINAL_TAC =
  S2N_RIC_ABBREV_TAC THEN S2N_FINAL_TAC THEN EXISTS_TAC `j + k` THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ADD_ASSOC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  TRY(S2N_VAL_ARITH_TAC THEN NO_TAC) THEN
  TRY(DISCH_TAC THEN S2N_VAL_ARITH_TAC THEN NO_TAC) THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY(MATCH_MP_TAC(TAUT `F ==> p`) THEN S2N_VAL_ARITH_TAC THEN NO_TAC) THEN
      TRY(DISCH_TAC THEN S2N_VAL_ARITH_TAC));;

(* Another round: the induction hypothesis as a big step                     *)

let S2N_RIC_LOOP_TAC =
  W(fun (asl,w) ->
    let n = S2N_RIC_STATE_NUM w in
    let s = rand w in
    S2N_RIC_TEST_TAC false THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) =
      vsubst [s,`s:armstate`]
       `read (memory :> bytes64(word_add conn (word 2096))) s`)) THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`word(val(wc:int32) + k):int32`;
                                  `st1:num`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "ensures"))
            (concl th))) THEN
    SUBGOAL_THEN `(val(wc:int32) + k) - val(wc0:int32) = j + k`
    ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    ARM_BIGSTEP_TAC S2N_READ_IN_BYTES_FAIR_CBW_GCC13_O2_EXEC
     ("s"^string_of_int(n + 1)) THEN
    S2N_RIC_ABBREV_TAC THEN S2N_FINAL_TAC THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
    TRY(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
        ASM_REWRITE_TAC[]));;

(* A round whose call may receive bytes                                      *)

let S2N_RIC_GOOD_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN S2N_RIC_GO_TAC THENL
   [S2N_RIC_ABBREV_IO_TAC THEN ASM_CASES_TAC `k = 0` THENL
     [S2N_RIC_K0_TAC;
      S2N_RIC_KPOS_TAC THEN S2N_RIC_POST_CALL_TAC THEN
      ASM_CASES_TAC `val(rc:int32) + val(len:int32) <= val(wc:int32) + k`
      THENL
       [S2N_RIC_TEST_TAC true THEN S2N_RIC_RUN_TAC THEN
        S2N_RIC_DONE_FINAL_TAC;
        S2N_RIC_LOOP_TAC]];
    S2N_RIC_FAIL_FINAL_TAC];;

(* The cases of the callback, when the bytes fit and when they do not        *)

let S2N_RIC_CASES_FIT_TAC =
  ASM_CASES_TAC `recvf:int64 = word 0` THENL
   [S2N_RIC_BAD_TAC;
    SUBGOAL_THEN `~(val(recvf:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    S2N_RIC_GOOD_TAC];;

let S2N_RIC_CASES_NOFIT_TAC =
  ASM_CASES_TAC `bit 21 (cfl:int32)` THEN
  (ASM_CASES_TAC `recvf:int64 = word 0` THENL
   [S2N_RIC_BAD_TAC;
    SUBGOAL_THEN `~(val(recvf:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    S2N_RIC_BAD_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The loop, from its header (s2n_read_in_bytes_loop1, with conn in x20, the *)
(* stuffer in x21, len in w22, the address of errno in x23, that of          *)
(* read_closed in x24, the cursors in w25 and w26 and the saved registers in *)
(* the frame at sp), for a write cursor wc after j = wc - wc0 bytes of the   *)
(* input inp0 received since the start (wc0, hwm0 and wb0 at the start), to  *)
(* the return, by induction on the bound n of the bytes still needed.       *)
(* ------------------------------------------------------------------------- *)

let S2N_RIC_LOOP_STMT =
 `!conn stuffer len bdata size rc wc0 hwm0 fl cfl recvf ctx wb0 rcl inp0 outp0
   pc sp tga errf eloc tlsb ea el ev io iol inp outp intr fair cbw wa wn
   x29v x30v x19v x20v x21v x22v x23v x24v x25v x26v.
     256 <= cbw /\
     64 + cbw = wn /\ word_sub sp (word wn) = wa /\
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 sp /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     (~(recvf = word 0)
      ==> s2n_recv_contract_of1 fair recvf cbw pc
           tga tlsb ea el ev eloc ctx io iol inp outp intr) /\
     ~(conn = word 0) /\ ~(stuffer = word 0) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val rc <= val(wc0:int32) /\ val wc0 <= val(hwm0:int32) /\
     val hwm0 <= val size /\
     (val size < val rc + val len ==> ~bit 1 fl) /\
     val bdata + val size <= 2 EXP 64 /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (word_sub sp (word 320),400))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; eloc,4; io,iol;
          conn,4; word_add conn (word s2n_connection__recv),24;
          word_add conn (word s2n_connection__wire_bytes_in),8;
          word_add conn (word s2n_connection__read_closed),4;
          stuffer,40] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; eloc,4;
          io,iol; conn,4; word_add conn (word s2n_connection__recv),24;
          word_add conn (word s2n_connection__wire_bytes_in),8;
          word_add conn (word s2n_connection__read_closed),4;
          stuffer,40] /\
     ALL (nonoverlapping (eloc,4))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; io,iol;
          conn,4; word_add conn (word s2n_connection__recv),24;
          word_add conn (word s2n_connection__wire_bytes_in),8;
          word_add conn (word s2n_connection__read_closed),4;
          stuffer,40] /\
     ALL (nonoverlapping (io,iol))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          conn,4; word_add conn (word s2n_connection__recv),24;
          word_add conn (word s2n_connection__wire_bytes_in),8;
          word_add conn (word s2n_connection__read_closed),4;
          stuffer,40] /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          conn,4; word_add conn (word s2n_connection__recv),24;
          word_add conn (word s2n_connection__wire_bytes_in),8;
          word_add conn (word s2n_connection__read_closed),4] /\
     ALL (nonoverlapping (bdata,val size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub sp (word 320),400; tlsb,libs2n_tls_size;
          ea,el; eloc,4; io,iol;
          conn,4; word_add conn (word s2n_connection__recv),24;
          word_add conn (word s2n_connection__wire_bytes_in),8;
          word_add conn (word s2n_connection__read_closed),4;
          stuffer,40] /\
     ALL (nonoverlapping (wa,wn))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_errno_location),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; eloc,4; io,iol;
          conn,4; word_add conn (word s2n_connection__recv),24;
          word_add conn (word s2n_connection__wire_bytes_in),8;
          word_add conn (word s2n_connection__read_closed),4;
          stuffer,40; bdata,val size; sp,80]
     ==> !n wc st.
           val rc + val len < val wc + n /\
           val wc0 <= val wc /\ val wc < val rc + val len /\
           val wc <= val size /\
           val wc - val wc0 <= LENGTH inp0 /\
           inp st =
           SUB_LIST(val wc - val wc0,LENGTH inp0 - (val wc - val wc0)) inp0 /\
           outp st = outp0
           ==> ensures arm
                (\s. aligned_bytes_loaded s (word pc)
                       s2n_tls_libs2n_gcc13_O2_mc /\
                     read PC s = word(pc + s2n_read_in_bytes_loop1) /\
                     read SP s = sp /\
                     read X20 s = conn /\ read X21 s = stuffer /\
                     read X22 s = word_zx(len:int32) /\ read X23 s = eloc /\
                     read X24 s =
                     word_add conn (word s2n_connection__read_closed) /\
                     read X25 s = word_zx(wc:int32) /\
                     read X26 s = word_zx(rc:int32) /\
                     read (memory :> bytes32 conn) s = cfl /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__recv))) s = recvf /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__recv_io_context))) s =
                     ctx /\
                     read (memory :> bytes64(word_add conn
                            (word s2n_connection__wire_bytes_in))) s =
                     word_add wb0 (word(val wc - val wc0)) /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__read_closed))) s = rcl /\
                     read (memory :> bytes64 stuffer) s = bdata /\
                     read (memory :> bytes32(word_add stuffer (word 8))) s =
                     size /\
                     read (memory :> bytes32(word_add stuffer (word 24))) s =
                     rc /\
                     read (memory :> bytes32(word_add stuffer (word 28))) s =
                     wc /\
                     read (memory :> bytes32(word_add stuffer (word 32))) s =
                     word(MAX (val hwm0) (val wc)) /\
                     read (memory :> bytes8(word_add stuffer (word 36))) s =
                     fl /\
                     read (memory :> bytes(io,iol)) s = st /\
                     read (memory :> bytelist
                            (word_add bdata (word(val wc0)),
                             val wc - val wc0)) s =
                     SUB_LIST(0,val wc - val wc0) inp0 /\
                     read (memory :> bytes64 sp) s = x29v /\
                     read (memory :> bytes64(word_add sp (word 8))) s =
                     x30v /\
                     read (memory :> bytes64(word_add sp (word 16))) s =
                     x19v /\
                     read (memory :> bytes64(word_add sp (word 24))) s =
                     x20v /\
                     read (memory :> bytes64(word_add sp (word 32))) s =
                     x21v /\
                     read (memory :> bytes64(word_add sp (word 40))) s =
                     x22v /\
                     read (memory :> bytes64(word_add sp (word 48))) s =
                     x23v /\
                     read (memory :> bytes64(word_add sp (word 56))) s =
                     x24v /\
                     read (memory :> bytes64(word_add sp (word 64))) s =
                     x25v /\
                     read (memory :> bytes64(word_add sp (word 72))) s =
                     x26v /\
                     read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                     tga /\
                     read (memory :> bytes64(word(pc + got_errno_location)))
                          s = errf /\
                     read (memory :> bytes8
                            (word(pc + data_s_s2n_stack_traces_enabled))) s =
                     word 0 /\
                     read (memory :> bytes(ea,el)) s = ev)
                (\s. read PC s = x30v /\
                     read SP s = word_add sp (word 80) /\
                     read X29 s = x29v /\ read X30 s = x30v /\
                     read X19 s = x19v /\ read X20 s = x20v /\
                     read X21 s = x21v /\ read X22 s = x22v /\
                     read X23 s = x23v /\ read X24 s = x24v /\
                     read X25 s = x25v /\ read X26 s = x26v /\
                     outp(read (memory :> bytes(io,iol)) s) = outp0 /\
                     ?m. m <= LENGTH inp0 /\ val wc0 + m <= val size /\
                         read (memory :> bytelist
                                (word_add bdata (word(val wc0)),m)) s =
                         SUB_LIST(0,m) inp0 /\
                         inp(read (memory :> bytes(io,iol)) s) =
                         SUB_LIST(m,LENGTH inp0 - m) inp0 /\
                         read (memory :> bytes32(word_add stuffer (word 28)))
                              s = word(val wc0 + m) /\
                         read (memory :> bytes32(word_add stuffer (word 32)))
                              s = word(MAX (val hwm0) (val wc0 + m)) /\
                         read (memory :> bytes64(word_add conn
                                (word s2n_connection__wire_bytes_in))) s =
                         word_add wb0 (word m) /\
                         (if val rc + val len <= val wc0 + m then
                            read X0 s = word 0 /\
                            read (memory :> bytes32(word_add conn
                                   (word s2n_connection__read_closed))) s =
                            rcl /\
                            (~bit 21 cfl ==> val wc0 + m = val rc + val len)
                          else
                            read X0 s = word 0xffffffff /\
                            (read (memory :> bytes32(word_add conn
                                    (word s2n_connection__read_closed))) s =
                             word 1 /\
                             read (memory :> bytes32
                                    (word_add tlsb (word tls_s2n_errno))) s =
                             word S2N_ERR_CLOSED \/
                             read (memory :> bytes32(word_add conn
                                    (word s2n_connection__read_closed))) s =
                             rcl /\
                             read (memory :> bytes32
                                    (word_add tlsb (word tls_s2n_errno))) s =
                             (if read (memory :> bytes32 eloc) s = word 11
                              then word S2N_ERR_IO_BLOCKED
                              else word S2N_ERR_IO)) /\
                            (fair /\
                             read (memory :> bytes32
                                    (word_add tlsb (word tls_s2n_errno))) s =
                             word S2N_ERR_IO_BLOCKED
                             ==> inp(read (memory :> bytes(io,iol)) s) =
                                 [])))
                (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                 MAYCHANGE [X18; X19; X20; X21; X22; X23; X24; X25; X26;
                            X29; X30; SP] ,,
                 MAYCHANGE [memory :> bytes(word_sub sp (word 320),400);
                            memory :> bytes(wa,wn);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_add bdata (word(val wc0)),
                                            val size - val wc0);
                            memory :> bytes(word_add stuffer (word 28),8);
                            memory :> bytes(word_add conn
                              (word s2n_connection__wire_bytes_in),8);
                            memory :> bytes(word_add conn
                              (word s2n_connection__read_closed),4);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4)])`;;

let S2N_RIC_LOOP = prove
 (S2N_RIC_LOOP_STMT,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th ->
    let c256,rest = CONJ_PAIR th in
    let wne,rest = CONJ_PAIR rest in
    let wae,rest = CONJ_PAIR rest in
    let aligned,rest = CONJ_PAIR rest in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    ASSUME_TAC c256 THEN ASSUME_TAC wne THEN ASSUME_TAC wae THEN
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN
    ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN ASSUME_TAC errc THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "errno"
     (REWRITE_RULE[s2n_connection_recv_stuffer_errno_location_contract]
       errc) THEN
    STRIP_ASSUME_TAC rest) THEN
  INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`wc:int32`; `st:num`] THEN STRIP_TAC THEN
  (* The bytes j received so far and the bytes still needed *)
  ABBREV_TAC `j = val(wc:int32) - val(wc0:int32)` THEN
  ABBREV_TAC `need = (val(rc:int32) + val(len:int32)) - val(wc:int32)` THEN
  SUBGOAL_THEN `val(wc0:int32) + j = val(wc:int32) /\
                val(wc:int32) + need <= val(rc:int32) + val(len:int32) /\
                val(rc:int32) + val(len:int32) <= val(wc:int32) + need /\
                0 < need /\ need < 2 EXP 32 /\ val wc < 2 EXP 32 /\
                val(size:int32) < 2 EXP 32`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun t -> MP_TAC(ISPEC t VAL_BOUND))
     [`len:int32`; `wc:int32`; `size:int32`] THEN
    REWRITE_TAC[DIMINDEX_32] THEN
    MAP_EVERY EXPAND_TAC ["j"; "need"] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `word_add (word_sub len wc) rc:int32 = word need`
  ASSUME_TAC THENL
   [EXPAND_TAC "need" THEN MATCH_MP_TAC S2N_RIC_NEED THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(hwm0:int32) < 2 EXP 32` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM DIMINDEX_32; VAL_BOUND]; ALL_TAC] THEN
  (* The length L asked for, by the cases of the room and recv_buffering *)
  ASM_CASES_TAC `val(rc:int32) + val(len:int32) <= val(size:int32)` THENL
  [ASM_CASES_TAC `bit 21 (cfl:int32)` THENL
   [(* The bytes fit, with recv_buffering: L = size - wc *)
    SUBGOAL_THEN
     `word_sub size wc:int32 = word(val size - val wc) /\
      val(word(val(size:int32) - val(wc:int32)):int32) = val size - val wc`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[WORD_SUB] THEN ASM_REWRITE_TAC[WORD_VAL];
        ASM_SIMP_TAC[S2N_RIC_VAL_WORD32; ARITH_RULE `x < n ==> x - y < n`]];
      ALL_TAC] THEN
    ABBREV_TAC `L:int32 = word(val(size:int32) - val(wc:int32))` THEN
    SUBGOAL_THEN
     `val(word need:int32) = need /\
      need <= val(size:int32) - val(wc:int32) /\
      val wc + (val size - val wc) <= val size /\
      ~(val size < val wc + (val size - val wc))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[S2N_RIC_VAL_WORD32] THEN S2N_VAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `val(size:int32) - val(wc:int32) <= need ==> word need = (L:int32)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN EXPAND_TAC "L" THEN AP_TERM_TAC THEN S2N_VAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(val(L:int32) = 0)` ASSUME_TAC THENL
     [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    S2N_RIC_CASES_FIT_TAC;
    (* The bytes fit, without recv_buffering: L = need *)
    ABBREV_TAC `L:int32 = word need` THEN
    SUBGOAL_THEN `val(L:int32) = need` ASSUME_TAC THENL
     [EXPAND_TAC "L" THEN ASM_SIMP_TAC[S2N_RIC_VAL_WORD32]; ALL_TAC] THEN
    SUBGOAL_THEN
     `val(wc:int32) + need <= val(size:int32) /\
      ~(val size < val wc + need)`
    STRIP_ASSUME_TAC THENL [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(val(L:int32) = 0)` ASSUME_TAC THENL
     [S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    S2N_RIC_CASES_FIT_TAC];
   (* The bytes do not fit: L = need *)
   ABBREV_TAC `L:int32 = word need` THEN
   SUBGOAL_THEN `val(L:int32) = need` ASSUME_TAC THENL
    [EXPAND_TAC "L" THEN ASM_SIMP_TAC[S2N_RIC_VAL_WORD32]; ALL_TAC] THEN
   SUBGOAL_THEN
    `val(size:int32) < val(wc:int32) + need /\
     ~(val wc + need <= val size) /\
     val(word_sub size wc:int32) = val size - val wc /\
     val size - val wc < need`
   STRIP_ASSUME_TAC THENL
    [REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_REWRITE_TAC[] THEN
     S2N_VAL_ARITH_TAC; ALL_TAC] THEN
   FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
     lhand(concl th) =
     `val(size:int32) < val(rc:int32) + val(len:int32)`)) THEN
   ANTS_TAC THENL [S2N_VAL_ARITH_TAC; DISCH_TAC] THEN
   S2N_RIC_CASES_NOFIT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The region of the statement (word_sub stackpointer (word(144 + cbw)),     *)
(* 144 + cbw) and its pieces: the numeric window of the committed proof (its *)
(* top 400 bytes: the frame of 80 bytes and the 320 bytes of the callees)    *)
(* and the window W of s2n_connection_recv_stuffer below the frame,          *)
(* (word_sub (word_sub stackpointer (word 80)) (word(64 + cbw)),64 + cbw).   *)
(* S2N_RIC_TOP_TAC adds, for each assumption that says that the region is    *)
(* apart from some region, that the numeric window is apart from it;         *)
(* S2N_RIC_CB_TAC the same for W, and that W is apart from the frame of 80   *)
(* bytes. S2N_RIC_START_TAC replaces the region of the frame of the goal (if *)
(* it has it) by the numeric window and W, the first being subsumed by the   *)
(* second (S2N_RIC_SUBS_TAC), and adds the facts of the numeric window.      *)
(* ------------------------------------------------------------------------- *)

let S2N_RIC_BIG =
  `word_sub (stackpointer:int64) (word(144 + cbw)),144 + cbw`;;

let S2N_RIC_LE =
  MP (ARITH_RULE `256 <= cbw ==> 400 <= 144 + cbw`) (ASSUME `256 <= cbw`);;

(* the lemmas of s2n_cbw_lemmas.ml for the frame of 80 bytes and the window  *)
(* of 64 + cbw bytes of the callee                                           *)

let S2N_RIC_INST th =
  REWRITE_RULE[ARITH_RULE `80 + (64 + n) = 144 + n`]
    (SPECL [`stackpointer:int64`; `80`; `64 + cbw`] th);;

let S2N_RIC_NONOV_CALLEE = S2N_RIC_INST S2N_CBW_NONOV_CALLEE;;
let S2N_RIC_NONOV_CALLEE_RIGHT = S2N_RIC_INST S2N_CBW_NONOV_CALLEE_RIGHT;;
let S2N_RIC_NONOV_FRAME = S2N_RIC_INST S2N_CBW_NONOV_FRAME;;
let S2N_RIC_CONTAINED_CALLEE = S2N_RIC_INST S2N_CBW_CONTAINED_CALLEE;;

let S2N_RIC_ADD_FACT th (asl,w as gl) =
  if exists (fun (_,a) -> aconv (concl a) (concl th)) asl then ALL_TAC gl
  else ASSUME_TAC th gl;;

let s2n_ric_nonov th =
  match concl th with
    Comb(Comb(Const("nonoverlapping",_),a),b) -> Some(a,b)
  | _ -> None;;

let s2n_ric_top th =
  match s2n_ric_nonov th with
    Some(a,b) ->
      if a = S2N_RIC_BIG then
        [MATCH_MP S2N_SKM_NONOV (CONJ S2N_RIC_LE th)]
      else if b = S2N_RIC_BIG then
        [MATCH_MP S2N_SKM_NONOV_RIGHT (CONJ S2N_RIC_LE th)]
      else []
  | None -> [];;

let s2n_ric_cb th =
  match s2n_ric_nonov th with
    Some(a,b) ->
      if a = S2N_RIC_BIG then [MATCH_MP S2N_RIC_NONOV_CALLEE th]
      else if b = S2N_RIC_BIG then
        [ONCE_REWRITE_RULE[NONOVERLAPPING_SYM]
          (MATCH_MP S2N_RIC_NONOV_CALLEE_RIGHT th)]
      else []
  | None -> [];;

let s2n_ric_frame th =
  match s2n_ric_nonov th with
    Some(a,Comb(Comb(Const(",",_),_),l))
      when a = S2N_RIC_BIG && is_numeral l && dest_numeral l <>/ num 0 ->
        [MATCH_MP S2N_RIC_NONOV_FRAME
                  (CONJ th (EQF_ELIM(NUM_EQ_CONV(mk_eq(l,`0`)))))]
  | _ -> [];;

let S2N_RIC_TOP_TAC =
  W(fun (asl,w) ->
    MAP_EVERY S2N_RIC_ADD_FACT (flat(map (s2n_ric_top o snd) asl)));;

let S2N_RIC_CB_TAC =
  W(fun (asl,w) ->
    MAP_EVERY S2N_RIC_ADD_FACT
      (flat(map (fun (_,th) -> s2n_ric_cb th @ s2n_ric_frame th) asl)));;

(* replace the element e of the list literals of a term by the list es *)

let rec s2n_ric_rep_elem (e:term) (es:term list) (t:term) : term =
  match t with
    Comb(l,r) ->
      if is_list t then
        let xs = dest_list t in
        if mem e xs then
          mk_list(flat(map (fun x -> if x = e then es else [x]) xs),
                  type_of(hd xs))
        else mk_comb(s2n_ric_rep_elem e es l,s2n_ric_rep_elem e es r)
      else mk_comb(s2n_ric_rep_elem e es l,s2n_ric_rep_elem e es r)
  | Abs(v,b) -> mk_abs(v,s2n_ric_rep_elem e es b)
  | _ -> t;;

let S2N_RIC_SUBS_TAC =
  SUBGOAL_THEN
   `contained (word_sub (stackpointer:int64) (word 400),400)
              (word_sub stackpointer (word(144 + cbw)),144 + cbw)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC S2N_SKM_CONTAINED THEN UNDISCH_TAC `256 <= cbw` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `contained (word_sub (word_sub (stackpointer:int64) (word 80))
                        (word(64 + cbw)),64 + cbw)
              (word_sub stackpointer (word(144 + cbw)),144 + cbw)`
   ASSUME_TAC THENL
   [MATCH_ACCEPT_TAC S2N_RIC_CONTAINED_CALLEE;
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
          [FIRST [MATCH_ACCEPT_TAC SUBSUMED_REFL;
                  S2N_SKM_SUBSUMED_MAYCHANGE_TAC];
           ALL_TAC]) THEN
  (MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE S2N_SKM_SUBSUMED_MAYCHANGE_TAC);;

let S2N_RIC_START_TAC =
  let e_big = `memory :> bytes(word_sub (stackpointer:int64)
                                        (word(144 + cbw)),144 + cbw)`
  and e_top = `memory :> bytes(word_sub (stackpointer:int64) (word 400),400)`
  and e_cb = `memory :> bytes(word_sub (word_sub (stackpointer:int64)
                                                 (word 80)) (word(64 + cbw)),
                              64 + cbw)` in
  W(fun (asl,w) ->
    let c,args = strip_comb w in
    let f = el 3 args in
    let f' = s2n_ric_rep_elem e_big [e_top; e_cb] f in
    if f' = f then ALL_TAC else
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC f' THEN
    CONJ_TAC THENL [S2N_RIC_SUBS_TAC; ALL_TAC]) THEN
  S2N_RIC_TOP_TAC;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_READ_IN_BYTES_FAIR_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_READ_IN_BYTES_FAIR_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_READ_IN_BYTES_FAIR_CBW_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `stuffer:int64`; `len:int32`;
    `bdata:int64`; `size:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `cfl:int32`; `recvf:int64`; `ctx:int64`; `wb:int64`;
    `rcl:int32`; `st:num`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `errf:int64`; `eloc:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `io:int64`; `iol:num`;
    `inp:num->byte list`; `intr:num->num`; `outp:num->byte list`;
    `fair:bool`; `cbw:num`] THEN
  REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th ->
    let c256,rest = CONJ_PAIR th in
    let aligned,rest = CONJ_PAIR rest in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    ASSUME_TAC c256 THEN ASSUME_TAC aligned THEN ASSUME_TAC size THEN
    ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN ASSUME_TAC errc THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "errno"
     (REWRITE_RULE[s2n_connection_recv_stuffer_errno_location_contract]
       errc) THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `val(word_sub wc rc:int32) = val wc - val rc`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]; ALL_TAC] THEN
  ASM_CASES_TAC `val(len:int32) <= val(wc:int32) - val(rc:int32)` THEN
  ASM_REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  S2N_RIC_START_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_PRESERVED_TAC "x23_init" `X23` THEN
  ENSURES_PRESERVED_TAC "x24_init" `X24` THEN
  ENSURES_PRESERVED_TAC "x25_init" `X25` THEN
  ENSURES_PRESERVED_TAC "x26_init" `X26` THEN
  GHOST_INTRO_TAC `x2:int64` `read X2` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `len:int32` `x2:int64` THEN
  ARM_STEPS_TAC ex (1--9) THENL
   [(* Enough bytes already: the result 0 at once *)
    SUBGOAL_THEN
     `~(val(wc:int32) - val(rc:int32) < val(word_zx(x2:int64):int32))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[NOT_LT]; ALL_TAC] THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_WORD_HI_LEMMA] THEN
    ARM_STEPS_TAC ex (10--14) THEN
    S2N_FINAL_TAC THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  (* Otherwise __errno_location and the loop *)
  SUBGOAL_THEN
   `val(wc:int32) - val(rc:int32) < val(word_zx(x2:int64):int32)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM NOT_LE]; ALL_TAC] THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_WORD_HI_LEMMA] THEN
  ARM_STEPS_TAC ex (10--14) THEN S2N_PLT_TAC ex 14 THEN
  S2N_CALL_TAC "errno" ex [`read X30 s`] 19 THEN
  ARM_STEPS_TAC ex (20--22) THEN
  MP_TAC(SPECL [`conn:int64`; `stuffer:int64`; `word_zx(x2:int64):int32`;
    `bdata:int64`; `size:int32`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `cfl:int32`; `recvf:int64`; `ctx:int64`; `wb:int64`;
    `rcl:int32`; `(inp:num->byte list) st`; `(outp:num->byte list) st`;
    `pc:num`; `word_sub stackpointer (word 80):int64`; `tga:int64`;
    `errf:int64`; `eloc:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`; `io:int64`; `iol:num`; `inp:num->byte list`;
    `outp:num->byte list`; `intr:num->num`; `fair:bool`; `cbw:num`;
    `word_sub (word_sub stackpointer (word 80)) (word(64 + cbw)):int64`;
    `64 + cbw`; `x29_init:int64`; `returnaddress:int64`; `x19_init:int64`;
    `x20_init:int64`; `x21_init:int64`; `x22_init:int64`; `x23_init:int64`;
    `x24_init:int64`; `x25_init:int64`; `x26_init:int64`] S2N_RIC_LOOP) THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_sub x (word 80)) (word 320):int64 =
                         word_sub x (word 400)`] THEN
  S2N_RIC_CB_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL] THEN ALIGNED_WORD_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
    [`val(rc:int32) + val(word_zx(x2:int64):int32) + 1`; `wc:int32`;
     `st:num`]) THEN
  REWRITE_TAC[SUB_REFL; LE_REFL; LE_0; SUB_0; SUB_LIST_LENGTH] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY ARITH_TAC THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `MAX (val(hwm:int32)) (val(wc:int32)) = val hwm` SUBST1_TAC
  THENL [REWRITE_TAC[MAX] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_VAL; WORD_ADD_0; SUB_LIST_CLAUSES; S2N_RIC_BYTELIST_0] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ARM_BIGSTEP_TAC ex "s23" THEN
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
  TRY(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
      ASM_REWRITE_TAC[]));;
