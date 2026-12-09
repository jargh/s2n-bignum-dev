(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_apply_error_blinding_ek_spec.ml:   *)
(* the proof of the committed theorem (s2n_connection_apply_error_blinding_  *)
(* proof.ml), with the error code carried as a fact of the precondition and  *)
(* the callees replaced by their EK variants (s2n_stuffer_wipe_ek,           *)
(* s2n_connection_calculate_blinding_ek, s2n_timer_start_ek, and the EK      *)
(* contract of s2n_public_random). The paths, each simulated by              *)
(* s2n_bek_run_tac (a copy of S2N_RUN_TAC of common.ml that can stop at an   *)
(* address, and that calls the callees by their theorems, keyed by their     *)
(* entry addresses, with the contract of s2n_public_random at its entry      *)
(* address and the contract of nanosleep at its PLT stub) alternated with    *)
(* S2N_PC_TAC for the branches on the data, are those of the committed       *)
(* proof:                                                                    *)
(*                                                                           *)
(*  - the NULL guard (an error report), the guard that holds NULL, the       *)
(*    errors that are ignored (the type of the error code is OK or BLOCKED)  *)
(*    and the failure of s2n_stuffer_wipe;                                   *)
(*  - the error code by its range, as the code compares it (signed           *)
(*    comparisons with 0x14000044 and 0x1400000d, resolved by lemmas proved  *)
(*    by bit-blasting, and in between a bit test of a constant shifted by    *)
(*    the code), into the six errors after which the connection is closed    *)
(*    and the others;                                                        *)
(*  - for a blinded error: a NULL configuration, the maximum delay 0, the    *)
(*    outcomes of s2n_public_random (called through its contract, an         *)
(*    antecedent of the statement) and of s2n_timer_start, the blinding      *)
(*    mode of the connection, and the sleep by nanosleep, whose contract     *)
(*    needs a valid time: the seconds and the nanoseconds that the code      *)
(*    computes with a multiplication by a magic constant are the quotient    *)
(*    and the remainder of the delay by 10^9 (S2N_BEK_SEC and               *)
(*    S2N_BEK_NSEC).                                                         *)
(*                                                                           *)
(* The clause of the statement (the code afterwards is e, or it is not       *)
(* ignored by the blinding) holds on each path for one of two reasons. When  *)
(* the path returns after calls that succeeded or after none, the code is   *)
(* the one at the call: each callee that succeeds keeps it (the clause of    *)
(* its EK variant is turned into a fact right after the call, by             *)
(* s2n_bek_resolve_tac), and the others have no thread-local block in their  *)
(* frames. When the path returns after a failure, the code is that of the    *)
(* failure, which is not ignored: S2N_ERR_NULL (the error report of the      *)
(* function itself, s2n_stuffer_wipe and s2n_connection_calculate_blinding   *)
(* when they fail, whatever the path: the code of their failure is the       *)
(* constant of their postconditions), S2N_ERR_CANCELLED (s2n_timer_start),   *)
(* and for s2n_public_random the code that its EK contract says is not       *)
(* ignored (named by a ghost right after the call, so that the next steps    *)
(* carry it).                                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_apply_error_blinding_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_wipe_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_calculate_blinding_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_timer_start_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_APPLY_ERROR_BLINDING_EK_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_connection_apply_error_blinding"; "plt_tls_get_addr";
    "plt_nanosleep"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: addresses in the connection and in the frame are not NULL.        *)
(* ------------------------------------------------------------------------- *)

let S2N_BEK_ADD_NONZERO = prove
 (`!(x:int64) k. 0 < k /\ val x + k < 2 EXP 64
                 ==> ~(word_add x (word k) = word 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(x:int64) + k) MOD 2 EXP 64 = val x + k`
   SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let s2n_bek_nz k =
  let kt = mk_small_numeral k in
  let th = SPECL [`conn:int64`; kt] S2N_BEK_ADD_NONZERO in
  SUBGOAL_THEN (lhand(concl th)) (fun a -> ASSUME_TAC(MP th a)) THENL
   [CONJ_TAC THENL
     [ARITH_TAC;
      UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC];
    ALL_TAC];;

let S2N_BEK_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* The address word_add (word_sub stackpointer (word 80)) (word i) of the
   frame is not NULL *)

let s2n_bek_nz_sp i =
  let goal = parse_term (Printf.sprintf
    "~(word_add (word_sub stackpointer (word 80)) (word %d):int64 = word 0)"
    i) in
  let rule = WORD_RULE (parse_term (Printf.sprintf
    "word_add (word_sub (x:int64) (word 4096)) (word %d) =
     word_add (word_sub x (word 80)) (word %d)" (4096 - 80 + i) i)) in
  SUBGOAL_THEN goal ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_sub stackpointer (word 4096):int64`; `4096`;
                  mk_small_numeral (4096 - 80 + i)] S2N_BEK_NONZERO) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    REWRITE_TAC[rule];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the branches on the error code. The signed comparisons of the     *)
(* code with its two constants, and the closing errors by the range of the   *)
(* error code in which the code finds it (the bit test between the           *)
(* constants is below).                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_BEK_GT_44 = BITBLAST_RULE
 `(~(e:int32 = word 335544388) /\
   (ival (word_sub e (word 335544388)) < &0 <=>
    ~(ival e - &335544388 = ival (word_sub e (word 335544388)))))
  <=> &335544388 < ival e`;;

let S2N_BEK_GT_0D = BITBLAST_RULE
 `(~(e:int32 = word 335544333) /\
   (ival (word_sub e (word 335544333)) < &0 <=>
    ~(ival e - &335544333 = ival (word_sub e (word 335544333)))))
  <=> &335544333 < ival e`;;

let S2N_BEK_CLOSES_HI = prove
 (`&335544388 < ival (e:int32)
   ==> (s2n_blinding_closes_gcc13_O2 e <=> e = word 402653270)`,
  REWRITE_TAC[s2n_blinding_closes_gcc13_O2] THEN BITBLAST_TAC);;

let S2N_BEK_CLOSES_MID = prove
 (`~(&335544388 < ival (e:int32)) /\ &335544333 < ival e
   ==> (s2n_blinding_closes_gcc13_O2 e <=>
        e = word 335544334 \/ e = word 335544386 \/ e = word 335544388)`,
  REWRITE_TAC[s2n_blinding_closes_gcc13_O2] THEN BITBLAST_TAC);;

let S2N_BEK_CLOSES_LO = prove
 (`~(&335544333 < ival (e:int32))
   ==> (s2n_blinding_closes_gcc13_O2 e <=>
        e = word 134217728 \/ e = word 335544325)`,
  REWRITE_TAC[s2n_blinding_closes_gcc13_O2] THEN BITBLAST_TAC);;

let S2N_BEK_MID_BIT_K = prove
 (`!k. k < 55
       ==> (bit 0 (word_zx (word_jushr (word 22517998136852481:int64)
                    (word_zx (word_add (word(335544334 + k):int32)
                                       (word 3959422962):int32):int64)):int32)
            <=> k = 0 \/ k = 52 \/ k = 54)`,
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(DEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV)) THEN
  REPEAT CONJ_TAC THEN CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN
  REWRITE_TAC[]);;

let S2N_BEK_MID_BIT = prove
 (`&335544333 < ival (e:int32) /\ ~(&335544388 < ival e)
   ==> (bit 0 (word_zx (word_jushr (word 22517998136852481:int64)
                (word_zx (word_add e (word 3959422962):int32):int64)):int32)
        <=>
        e = word 335544334 \/ e = word 335544386 \/ e = word 335544388)`,
  STRIP_TAC THEN
  SUBGOAL_THEN `335544334 <= val(e:int32) /\ val e <= 335544388`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(BITBLAST_RULE
     `&335544333 < ival (e:int32) /\ ~(&335544388 < ival e)
      ==> 335544334 <= val e /\ val e <= 335544388`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `val(e:int32) - 335544334` S2N_BEK_MID_BIT_K) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `335544334 + (val(e:int32) - 335544334) = val e`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_VAL] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the bounds of the delay (numbers of nanoseconds), the bound of    *)
(* the random number as a signed 64-bit word, the delay r + min, and the     *)
(* comparison of the maximum with 0.                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_BEK_MAX_BOUND = prove
 (`!cfw mbd. s2n_blinding_max_gcc13_O2 cfw mbd < 2 EXP 63`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_blinding_max_gcc13_O2] THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPEC `mbd:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ARITH_TAC;
    ARITH_TAC]);;

let S2N_BEK_MIN_LT_MAX = prove
 (`!cfw mbd. ~(s2n_blinding_max_gcc13_O2 cfw mbd = 0)
             ==> s2n_blinding_min_gcc13_O2 cfw mbd <
                 s2n_blinding_max_gcc13_O2 cfw mbd`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_blinding_max_gcc13_O2; s2n_blinding_min_gcc13_O2] THEN
  COND_CASES_TAC THEN ARITH_TAC);;

let S2N_BEK_MAX_EQ0 = prove
 (`!cfw mbd. (word(s2n_blinding_max_gcc13_O2 cfw mbd):int64 = word 0) <=>
             s2n_blinding_max_gcc13_O2 cfw mbd = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(SPECL [`cfw:int32`; `mbd:int32`] S2N_BEK_MAX_BOUND) THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `n < 2 EXP 63 ==> n < 2 EXP 64`]);;

(* The bound for the random number, max - min, as a signed 64-bit word *)

let S2N_BEK_RAND_BOUND = prove
 (`!mx mn. 0 < mx /\ mn < mx /\ mx < 2 EXP 63
           ==> val(word_sub (word mx:int64) (word mn)) = mx - mn /\
               ival(word_sub (word mx:int64) (word mn)) = &(mx - mn)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_sub (word mx:int64) (word mn)) = mx - mn`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `mx MOD 2 EXP 64 = mx /\ mn MOD 2 EXP 64 = mn`
     (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `word_sub (word mx:int64) (word mn)` IVAL_EQ_VAL) THEN
    ASM_REWRITE_TAC[DIMINDEX_64] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* The delay r + min: its value is the sum, below 2^63 *)

let S2N_BEK_DELAY = prove
 (`!r:int64 mx mn. val r < mx - mn /\ mn < mx /\ mx < 2 EXP 63
                   ==> val(word_add r (word mn)) = val r + mn /\
                       val(word_add r (word mn)) < 2 EXP 63`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add r (word mn):int64) = val r + mn`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `mn MOD 2 EXP 64 = mn` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* The 16 bytes of the timespec that the code stores are those of a valid
   request: at most 2^63 - 1 seconds and fewer than 10^9 nanoseconds *)

let S2N_BEK_TS_VALID = prove
 (`!d:int64. val d < 2 EXP 63
             ==> val(word(val d DIV 1000000000):int64) < 2 EXP 63 /\
                 val(word(val d MOD 1000000000):int64) < 1000000000`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `val(d:int64) DIV 1000000000 < 2 EXP 64 /\
                val d MOD 1000000000 < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the seconds and the nanoseconds of the delay d. The code divides  *)
(* by 10^9 by shifting d right by 9, multiplying with 19342813113834067      *)
(* (the high half) and shifting right by 11, and subtracts the product       *)
(* of the quotient with 10^9: the quotient is d DIV 10^9 for every 64-bit    *)
(* d, and the remainder is d MOD 10^9 when d < 2^63.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_BEK_DIV_NUM = prove
 (`!n. n < 2 EXP 55 ==> (n * 19342813113834067) DIV 2 EXP 75 = n DIV 1953125`,
  REPEAT STRIP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`n:num`; `1953125`] DIVISION) THEN ANTS_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `q = n DIV 1953125` THEN ABBREV_TAC `r = n MOD 1953125` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC DIV_UNIQ THEN
  EXISTS_TAC `q * 399807 + r * 19342813113834067` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC;
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_ARITH_TAC]);;

let S2N_BEK_SEC_NUM = prove
 (`!n. n < 2 EXP 55
       ==> word_ushr (word((n * 19342813113834067) DIV 2 EXP 64):int64) 11 =
           word(n DIV 1953125)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_USHR; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(n * 19342813113834067) DIV 2 EXP 64 < 2 EXP 64`
  ASSUME_TAC THENL
   [REWRITE_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPEC `n:num` S2N_BEK_DIV_NUM) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(GSYM MOD_LT) THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_ARITH_TAC);;

let S2N_BEK_SEC = prove
 (`!d:int64. word_ushr (word((val(word_ushr d 9) * 19342813113834067) DIV
                             2 EXP 64):int64) 11 =
             word(val d DIV 1000000000)`,
  GEN_TAC THEN
  MP_TAC(SPEC `val(word_ushr (d:int64) 9)` S2N_BEK_SEC_NUM) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[VAL_WORD_USHR] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(ISPEC `d:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VAL_WORD_USHR; DIV_DIV] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_BEK_NSEC = prove
 (`!d:int64. val d < 2 EXP 63
   ==> iword(ival d -
             ival(word_ushr (word((val(word_ushr d 9) * 19342813113834067)
                                  DIV 2 EXP 64):int64) 11) * &1000000000):int64
       = word(val d MOD 1000000000)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[S2N_BEK_SEC] THEN
  SUBGOAL_THEN `ival(d:int64) = &(val d)` SUBST1_TAC THENL
   [MATCH_MP_TAC IVAL_EQ_VAL THEN ASM_REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ival(word(val(d:int64) DIV 1000000000):int64) =
                &(val d DIV 1000000000)` SUBST1_TAC THENL
   [MP_TAC(ISPEC `word(val(d:int64) DIV 1000000000):int64` IVAL_EQ_VAL) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `val(d:int64) DIV 1000000000 < 2 EXP 63` ASSUME_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `val(d:int64) DIV 1000000000 MOD 2 EXP 64 =
                  val d DIV 1000000000` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`val(d:int64)`; `1000000000`] DIVISION) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `q = val(d:int64) DIV 1000000000` THEN
  ABBREV_TAC `m = val(d:int64) MOD 1000000000` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  SUBGOAL_THEN `&(val(d:int64)) - &q * &1000000000:int = &m` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[WORD_IWORD]);;

(* ------------------------------------------------------------------------- *)
(* The simulation. s2n_bek_run_tac steps one instruction at a time from    *)
(* the current state while the PC has the form word(pc + n) for a numeral    *)
(* n: S2N_ADRP_TAC after an ADRP, the PLT stub of __tls_get_addr with its    *)
(* contract (by the value of X0), and the tactic of the table subs at an     *)
(* entry address of a callee; it stops at an unresolved branch, at the       *)
(* return, or at an address of the list stops (as S2N_RFR_RUN_TAC of         *)
(* s2n_read_full_record_proof.ml).                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_bek_run_tac (execth,subs) stops =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "s2n_bek_run: no current state" in
  let pc_offset t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
           Comb(Const("word",_),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let value asl c s =
    let l = mk_comb(c,s) in
    try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                          lhand(concl th) = l) asl)))
    with Failure _ -> failwith "s2n_bek_run: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "s2n_bek_run: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  let rec run (asl,w as gl) =
    let k = state_number w + 1 in
    let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
    match (try pc_offset (value asl pcread s) with Failure _ -> None) with
      None -> ALL_TAC gl
    | Some n when mem n stops -> ALL_TAC gl
    | Some n ->
       (if can (assoc n) subs then assoc n subs k THEN run
        else if n = plt then
          let label =
            match pc_offset (value asl x0read s) with
              Some m -> (try assoc m tlsvars with Failure _ ->
                         failwith "s2n_bek_run: TLS variable")
            | None -> failwith "s2n_bek_run: TLS variable" in
          ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
          ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
          S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
        else if instruction_name execth n = "arm_ADRP" then
          ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
        else ARM_STEPS_TAC execth [k] THEN run) gl in
  run;;

(* ------------------------------------------------------------------------- *)
(* The W register facts that the callee theorems need (the code moves the    *)
(* 32-bit error code through X0: the callee reads W0 = e).                   *)
(* ------------------------------------------------------------------------- *)

let s2n_bek_wregs_tac sv =
  let regs = [`X0`,`W0`; `X1`,`W1`; `X2`,`W2`; `X3`,`W3`] in
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    try
      let l,r = dest_eq c in
      let rc,s = dest_comb l in
      if s <> sv then fail() else
      let x = rand rc in
      let w = assoc x regs in
      let t =
        match r with
          Comb(Const("word_zx",_),t) when type_of t = `:int32` -> t
        | Comb(Const("word",_),n) when is_numeral n ->
            mk_comb(`word:num->int32`,n)
        | _ -> fail() in
      let goal = mk_eq(list_mk_comb(`read:(armstate,int32)component->
                                     armstate->int32`,[w;sv]),t) in
      SUBGOAL_THEN goal ASSUME_TAC THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
        REWRITE_TAC[th; WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
        ALL_TAC]
    with Failure _ -> ALL_TAC) ths);;
let s2n_bek_w k =
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
  s2n_bek_wregs_tac (mk_var("s"^string_of_int(k-1),`:armstate`));;

(* ------------------------------------------------------------------------- *)
(* The facts about the bounds of the delay that the calls of                 *)
(* s2n_public_random need, when the maximum is not 0.                        *)
(* ------------------------------------------------------------------------- *)

let s2n_bek_facts_tac =
  let mx = `s2n_blinding_max_gcc13_O2 cfw mbd`
  and mn = `s2n_blinding_min_gcc13_O2 cfw mbd` in
  let th0 = SPECL [mx; mn] S2N_BEK_RAND_BOUND in
  FIRST_ASSUM(fun nz ->
    if concl nz = `~(s2n_blinding_max_gcc13_O2 cfw mbd = 0)` then
      let lt = MATCH_MP (SPEC_ALL S2N_BEK_MIN_LT_MAX) nz in
      let bd = SPEC_ALL S2N_BEK_MAX_BOUND in
      let pos = ARITH_RULE
       `~(x = 0) ==> 0 < x` in
      let th1 = MP th0 (CONJ (MP (INST[mx,`x:num`] pos) nz)
                             (CONJ lt bd)) in
      MP_TAC th1 THEN ASSUME_TAC lt THEN ASSUME_TAC bd THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `~(&(s2n_blinding_max_gcc13_O2 cfw mbd -
            s2n_blinding_min_gcc13_O2 cfw mbd):int <= &0)`
      ASSUME_TAC THENL
       [REWRITE_TAC[INT_OF_NUM_LE] THEN
        UNDISCH_TAC `s2n_blinding_min_gcc13_O2 cfw mbd <
                     s2n_blinding_max_gcc13_O2 cfw mbd` THEN ARITH_TAC;
        ALL_TAC]
    else failwith "s2n_bek_facts_tac");;

(* ------------------------------------------------------------------------- *)
(* The validity of the timespec that the code stores for the delay r + min   *)
(* (the facts for the contract of nanosleep), and the rewriting of the       *)
(* stored words into the quotient and the remainder.                         *)
(* ------------------------------------------------------------------------- *)

let s2n_bek_sleep_facts =
  let d = `word_add r (word(s2n_blinding_min_gcc13_O2 cfw mbd)):int64` in
  let dth = SPECL [`r:int64`; `s2n_blinding_max_gcc13_O2 cfw mbd`;
                   `s2n_blinding_min_gcc13_O2 cfw mbd`] S2N_BEK_DELAY in
  FIRST_ASSUM(fun lt ->
    if concl lt = `s2n_blinding_min_gcc13_O2 cfw mbd <
                   s2n_blinding_max_gcc13_O2 cfw mbd`
    then
      FIRST_ASSUM(fun bd ->
        if concl bd = `s2n_blinding_max_gcc13_O2 cfw mbd < 2 EXP 63`
        then
          FIRST_ASSUM(fun vr ->
            if concl vr = `val(r:int64) < s2n_blinding_max_gcc13_O2 cfw mbd -
                                           s2n_blinding_min_gcc13_O2 cfw mbd`
            then
              let th = MP dth (CONJ vr (CONJ lt bd)) in
              let hd = CONJUNCT2 th in
              let valid = MP (SPEC d S2N_BEK_TS_VALID) hd in
              let nsec = MP (SPEC d S2N_BEK_NSEC) hd in
              ASSUME_TAC hd THEN STRIP_ASSUME_TAC valid THEN
              RULE_ASSUM_TAC(REWRITE_RULE[nsec]) THEN
              RULE_ASSUM_TAC(REWRITE_RULE[S2N_BEK_SEC])
            else failwith "s2n_bek_sleep_facts")
        else failwith "s2n_bek_sleep_facts")
    else failwith "s2n_bek_sleep_facts");;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the clause of the statement: the codes that the function and   *)
(* its callees report on a failure, S2N_ERR_NULL and S2N_ERR_CANCELLED, are  *)
(* not ignored (their types are 6 and 5); the result -1 is not 0 (the        *)
(* clause of an EK variant is vacuous on a failure).                         *)
(* ------------------------------------------------------------------------- *)

let S2N_BEK_NULL_NOT_IGNORED = prove
 (`~(s2n_blinding_ignored_gcc13_O2 (word S2N_ERR_NULL))`,
  REWRITE_TAC[s2n_blinding_ignored_gcc13_O2] THEN BITBLAST_TAC);;

let S2N_BEK_CANCELLED_NOT_IGNORED = prove
 (`~(s2n_blinding_ignored_gcc13_O2 (word S2N_ERR_CANCELLED))`,
  REWRITE_TAC[s2n_blinding_ignored_gcc13_O2] THEN BITBLAST_TAC);;

let S2N_BEK_M1_NZ = prove
 (`~(word 4294967295:int64 = word 0)`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The clauses of the EK callees that succeeded or failed. The postcondition *)
(* of an EK callee says A ==> (the code is e) or A ==> (the code is not      *)
(* ignored) for a condition A on the result and the separation of the        *)
(* regions: the next step does not carry such an implication, so right after *)
(* the call (s2n_bek_resolve_tac) the antecedents that the facts of the path *)
(* decide (the result, the separations by NONOVERLAPPING_TAC) are proved and *)
(* the consequents become facts: the code at the new state is e, a memory    *)
(* fact that the steps carry. A code that is not ignored (after the failure  *)
(* of s2n_public_random) is named by a ghost c, so that the fact is about    *)
(* the carried memory fact read .. = c and not about a state                 *)
(* (s2n_bek_name_code_tac).                                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_bek_resolve_tac =
  let errno = `word_add tlsb (word 32):int64` in
  W(fun (asl,w) ->
    let imps = filter (fun (_,th) ->
      let c = concl th in
      is_imp c && can (find_term ((=) errno)) (rand c)) asl in
    MAP_EVERY (fun (_,th) ->
      let c = concl th in
      TRY(SUBGOAL_THEN (lhand c) (fun a -> ASSUME_TAC(MP th a)) THENL
           [REPEAT CONJ_TAC THEN
            (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE NONOVERLAPPING_TAC);
            ALL_TAC])) imps);;

let s2n_bek_name_code_tac =
  let ign = `s2n_blinding_ignored_gcc13_O2` in
  W(fun (asl,w) ->
    let cands = filter (fun (_,th) ->
      let c = concl th in
      is_neg c &&
      (let a = dest_neg c in
       is_comb a && rator a = ign) ) asl in
    match cands with
      [] -> ALL_TAC
    | (_,th)::_ ->
        let t = rand(dest_neg(concl th)) in
        if is_var t || is_const t || is_comb t && is_const(rator t) &&
           fst(dest_const(rator t)) = "word" then ALL_TAC else
        let ex = mk_exists(`c:int32`,
                  mk_conj(mk_eq(t,`c:int32`),
                          mk_neg(mk_comb(ign,`c:int32`)))) in
        SUBGOAL_THEN ex (X_CHOOSE_THEN `c:int32` STRIP_ASSUME_TAC) THENL
         [EXISTS_TAC t THEN ASM_REWRITE_TAC[]; ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The callees: the theorems of the functions of the image called by their   *)
(* entry addresses, the contract of s2n_public_random (label random) at its  *)
(* entry address, and the contract of nanosleep (label nanosleep) at its     *)
(* PLT stub.                                                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_bek_ex = S2N_CONNECTION_APPLY_ERROR_BLINDING_EK_GCC13_O2_EXEC;;
let s2n_bek_sim th = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_bek_ex, th);;
let s2n_bek_cs = S2N_CALCULATE_STACKTRACE_TAC s2n_bek_ex;;
let s2n_bek_egt =
  s2n_bek_sim S2N_ERROR_GET_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let s2n_bek_wipe =
  s2n_bek_sim S2N_STUFFER_WIPE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let s2n_bek_flag =
  s2n_bek_sim S2N_ATOMIC_FLAG_SET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let s2n_bek_calc =
  s2n_bek_sim
   S2N_CONNECTION_CALCULATE_BLINDING_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* The call of s2n_public_random through its contract (label random): the
   arguments of the contract are the bound, the pointer to the number, the
   contents of AWS-LC's region, the return address and the stack pointer *)

let s2n_bek_rand k =
  S2N_CALL_TAC "random" s2n_bek_ex
   [`read X0 s`; `read X1 s`; `m:num`; `read X30 s`; `read SP s`;
    `e:int32`] k THEN
  s2n_bek_resolve_tac THEN s2n_bek_name_code_tac;;

let s2n_bek_timer =
  s2n_bek_sim S2N_TIMER_START_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let s2n_bek_subs =
  [layout "s2n_calculate_stacktrace",
   (fun k -> s2n_bek_cs [`pc:num`; `read X30 s`] k);
   layout "s2n_error_get_type",
   (fun k -> s2n_bek_w k THEN
             s2n_bek_egt [`e:int32`; `pc:num`; `read X30 s`] k);
   layout "s2n_stuffer_wipe",
   (fun k -> s2n_bek_wipe [`word_add conn (word 1712):int64`; `idata:int64`;
                    `hwm:int32`; `ifl:byte`; `pc:num`; `read X30 s`;
                    `read SP s`; `tga:int64`; `msf:int64`; `tlsb:int64`;
                    `ea:int64`; `el:num`; `ev:num`; `e:int32`] k THEN
             s2n_bek_resolve_tac);
   layout "s2n_atomic_flag_set",
   (fun k -> s2n_bek_flag [`read X0 s`; `pc:num`; `read X30 s`] k);
   layout "s2n_connection_calculate_blinding",
   (fun k -> s2n_bek_calc [`read X0 s`; `read X1 s`; `read X2 s`;
                    `cfg:int64`; `cfw:int32`; `mbd:int32`; `pc:num`;
                    `read X30 s`;
                    `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
                    `el:num`; `ev:num`; `e:int32`] k THEN
             s2n_bek_resolve_tac);
   layout "s2n_public_random", s2n_bek_rand;
   layout "plt_nanosleep",
   (fun k ->
     s2n_bek_sleep_facts THEN
     ARM_STEPS_TAC s2n_bek_ex [k] THEN S2N_ADRP_TAC THEN
     ARM_STEPS_TAC s2n_bek_ex ((k + 1)--(k + 3)) THEN
     S2N_CALL_TAC "nanosleep" s2n_bek_ex
      [`read X0 s`; `read X1 s`;
       `word(val(word_add r (word(s2n_blinding_min_gcc13_O2 cfw mbd)):int64)
             DIV 1000000000):int64`;
       `word(val(word_add r (word(s2n_blinding_min_gcc13_O2 cfw mbd)):int64)
             MOD 1000000000):int64`;
       `read X30 s`; `read SP s`] (k + 4));
   layout "s2n_timer_start",
   (fun k -> s2n_bek_timer [`read X0 s`; `read X1 s`; `clk:int64`;
                     `ctx:int64`;
                     `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                     `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
                     `fr:int64`; `frl:num`; `cgf:int64`; `e:int32`] k THEN
             s2n_bek_resolve_tac)];;
let s2n_bek_run_stop stops =
  s2n_bek_run_tac (s2n_bek_ex,s2n_bek_subs) stops;;
let s2n_bek_run = s2n_bek_run_stop [];;

(* ------------------------------------------------------------------------- *)
(* The variables and hypotheses of the statement: the contracts of the       *)
(* library functions as assumptions (nanosleep's unfolded), and the rest     *)
(* (the cases on the NULL tests) put back in the goal.                       *)
(* ------------------------------------------------------------------------- *)

let s2n_bek_intro_tac =
  MAP_EVERY X_GEN_TAC
   [`guard:int64`; `conn:int64`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `msf:int64`; `nsf:int64`;
    `rpf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `e:int32`;
    `idata:int64`; `hwm:int32`; `ifl:byte`; `cfg:int64`; `cfw:int32`;
    `mbd:int32`; `clk:int64`; `ctx:int64`; `bl:int32`; `fr:int64`;
    `frl:num`; `ka:int64`; `kl:num`; `ko:num->K`;
    `m:num`; `cgf:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let clc,rest = CONJ_PAIR rest in
    let nsc,rest = CONJ_PAIR rest in
    let rdc,rest = CONJ_PAIR rest in
    let prc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC msc THEN ASSUME_TAC clc THEN
    LABEL_TAC "nanosleep" (REWRITE_RULE[nanosleep_contract] nsc) THEN
    ASSUME_TAC rdc THEN
    LABEL_TAC "random"
     (REWRITE_RULE[s2n_public_random_contract_ek_gcc13_O2] prc) THEN
    MP_TAC rest);;

(* ------------------------------------------------------------------------- *)
(* The start of a path (the registers that the function saves, the           *)
(* addresses that the callees test for NULL, the alignment of the stack      *)
(* pointer of the callees), the drive (the simulation alternated with        *)
(* the resolution of the branches by the case facts and the lemmas), and     *)
(* the end of a path.                                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_bek_prep =
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  MAP_EVERY ASSUME_TAC
   [S2N_BEK_M1_NZ; S2N_BEK_NULL_NOT_IGNORED; S2N_BEK_CANCELLED_NOT_IGNORED];;
let s2n_bek_drive_with ths =
  let rec loop k =
    if k = 0 then ALL_TAC else
    s2n_bek_run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl))) in
      if v = `returnaddress:int64` then ALL_TAC
      else S2N_PC_TAC(ths @ [WORD_ZX_ZX_32_64; VAL_EQ_0]) THEN loop (k - 1)) in
  loop 12;;
let s2n_bek_ths =
  [WORD_SUB_EQ_0; S2N_BEK_GT_44; S2N_BEK_GT_0D; S2N_BEK_MAX_EQ0];;
let s2n_bek_drive = s2n_bek_drive_with s2n_bek_ths;;
let s2n_bek_exists =
  TRY(EXISTS_TAC `m:num` THEN REWRITE_TAC[] THEN NO_TAC) THEN
  TRY(EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN NO_TAC);;
let s2n_bek_fin = S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN s2n_bek_exists;;
let s2n_bek_prep_c =
  STRIP_TAC THEN MAP_EVERY s2n_bek_nz [104; 120; 1712; 2120; 2124] THEN
  SUBGOAL_THEN `aligned 16 (word_sub stackpointer (word 80):int64)`
  ASSUME_TAC THENL [ALIGNED_WORD_TAC; ALL_TAC] THEN
  MAP_EVERY s2n_bek_nz_sp [40; 48] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  MAP_EVERY ASSUME_TAC
   [S2N_BEK_M1_NZ; S2N_BEK_NULL_NOT_IGNORED; S2N_BEK_CANCELLED_NOT_IGNORED];;
let s2n_bek_disj =
  FIRST [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
         NO_TAC;
         DISJ2_TAC THEN EXISTS_TAC `r:int64` THEN ASM_REWRITE_TAC[] THEN
         TRY(CONV_TAC WORD_REDUCE_CONV) THEN NO_TAC];;
let s2n_bek_fin_r = S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
  FIRST [s2n_bek_exists THEN NO_TAC; s2n_bek_disj;
         EXISTS_TAC `r:int64` THEN ASM_REWRITE_TAC[] THEN
         TRY(CONV_TAC WORD_REDUCE_CONV) THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The paths: a leaf is a path from the entry to the return (the case        *)
(* facts having been added), the blinded errors split by the                 *)
(* configuration, the maximum delay and the blinding mode, the errors by     *)
(* their range (the facts of the range lemmas put in the assumptions), the   *)
(* wipe of a NULL data pointer with a high water mark 0 (an empty            *)
(* region), and the whole proof.                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_bek_leaf =
  s2n_bek_prep_c THEN s2n_bek_drive THEN s2n_bek_fin_r;;

let s2n_bek_blinded =
  ASM_CASES_TAC `cfg:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [s2n_bek_leaf;
    ASM_CASES_TAC `s2n_blinding_max_gcc13_O2 cfw mbd = 0` THEN
    ASM_REWRITE_TAC[] THENL
     [s2n_bek_leaf;
      ASM_CASES_TAC `bl:int32 = word 0` THEN ASM_REWRITE_TAC[] THEN
      s2n_bek_facts_tac THEN s2n_bek_leaf]];;

let s2n_bek_ok =
  ASM_CASES_TAC `&335544388 < ival (e:int32)` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_BEK_CLOSES_HI) THEN
    ASM_CASES_TAC `e:int32 = word 402653270` THEN ASM_REWRITE_TAC[] THENL
     [s2n_bek_leaf; s2n_bek_blinded];
    ASM_CASES_TAC `&335544333 < ival (e:int32)` THEN ASM_REWRITE_TAC[] THENL
     [ASSUME_TAC(MATCH_MP S2N_BEK_CLOSES_MID
        (CONJ (ASSUME `~(&335544388 < ival (e:int32))`)
              (ASSUME `&335544333 < ival (e:int32)`))) THEN
      ASSUME_TAC(MP S2N_BEK_MID_BIT
        (CONJ (ASSUME `&335544333 < ival (e:int32)`)
              (ASSUME `~(&335544388 < ival (e:int32))`))) THEN
      ASM_CASES_TAC `(e:int32) = word 335544334 \/ e = word 335544386 \/
                     e = word 335544388` THEN ASM_REWRITE_TAC[] THENL
       [s2n_bek_leaf; s2n_bek_blinded];
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_BEK_CLOSES_LO) THEN
      ASM_CASES_TAC `e:int32 = word 134217728` THEN ASM_REWRITE_TAC[] THENL
       [s2n_bek_leaf;
        ASM_CASES_TAC `e:int32 = word 335544325` THEN ASM_REWRITE_TAC[] THENL
         [s2n_bek_leaf; s2n_bek_blinded]]]];;

(* The wiped region at the NULL data pointer for hwm = 0 is empty: it is
   disjoint from everything (the drivers for NONOVERLAPPING_TAC) *)

let s2n_bek_empty_tac =
  SUBGOAL_THEN `val(word 0:int32) = 0` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_0]; ALL_TAC] THEN
  MAP_EVERY (fun r ->
    SUBGOAL_THEN (list_mk_icomb "nonoverlapping" [`(word 0:int64,0)`; r])
     ASSUME_TAC THENL
     [MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN REWRITE_TAC[]; ALL_TAC])
   [`(word pc:int64,libs2n_size)`;
    `(word(pc + libs2n_data):int64,libs2n_data_size)`;
    `(ea:int64,el:num)`; `(tlsb:int64,libs2n_tls_size)`;
    `(word_sub stackpointer (word 4096):int64,4096)`;
    `(conn:int64,s2n_connection_size)`; `(guard:int64,8)`;
    `(ka:int64,kl:num)`; `(cfg:int64,s2n_config_size)`;
    `(fr:int64,frl:num)`];;

let s2n_bek_main =
  s2n_bek_intro_tac THEN
  ASM_CASES_TAC `guard:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [s2n_bek_prep THEN s2n_bek_run THEN s2n_bek_fin; ALL_TAC] THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [s2n_bek_prep THEN s2n_bek_drive THEN s2n_bek_fin; ALL_TAC] THEN
  ASM_CASES_TAC `s2n_blinding_ignored_gcc13_O2 (e:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[s2n_blinding_ignored_gcc13_O2]) THEN
    s2n_bek_prep THEN s2n_bek_drive THEN s2n_bek_fin;
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[s2n_blinding_ignored_gcc13_O2; DE_MORGAN_THM])] THEN
  ASM_CASES_TAC `idata:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `hwm:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
     [s2n_bek_empty_tac THEN s2n_bek_ok; s2n_bek_leaf];
    s2n_bek_ok];;

let S2N_CONNECTION_APPLY_ERROR_BLINDING_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = prove
   (S2N_CONNECTION_APPLY_ERROR_BLINDING_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
    s2n_bek_main);;
