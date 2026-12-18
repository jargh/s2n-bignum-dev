(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Tactics and lemmas shared by the two x86 P-521 double scalar              *)
(* multiplication proofs p521_jscalarmuldouble_VARIABLE_TIME{_alt,}; what    *)
(* is architecture-independent is in common/p521_scalarmuldouble.ml. It is   *)
(* the P-521 counterpart of x86/proofs/utils/p384_scalarmuldouble_common.ml, *)
(* with P521_ (or p521_) in front of the names.                              *)
(*                                                                           *)
(* The local point additions of these functions are the library code with    *)
(* every field multiplication and squaring done by a call of a local copy of *)
(* bignum_mul_p521{_alt,} or bignum_sqr_p521{_alt,} (the local doubling is   *)
(* a complete copy of p521_jdouble{_alt,}). Their proofs, on the blob of the *)
(* local routines, use                                                       *)
(*                                                                           *)
(*   P521_DMC_ACTIONS_TAC     the simulation of a list of p521_dmc_actions:  *)
(*                            plain steps, a call of the local mul or sqr,   *)
(*                            or a macro tactic for an inline operation;     *)
(*   P521_DMC_SUB_P521_TAC .. the macro tactics, the core tactics of the     *)
(*                            library point-operation proofs as functions of *)
(*                            a p521_dmc_routines record (the blob, its      *)
(*                            execution theorem and X86_MACRO_SIM_ABBREV_TAC *)
(*                            on it);                                        *)
(*   P521_DMC_MS_ROUTINE_TAC  the memory safety of a local point operation.  *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "x86/proofs/consttime.ml";;
needs "common/p521_scalarmuldouble.ml";;

let DESUM_RULE' = cache DESUM_RULE and DECARRY_RULE' = cache DECARRY_RULE;;

(* ------------------------------------------------------------------------- *)
(* Accumulating steps. In the local routines the stack pointer is            *)
(* word_add stackpointer (word k), and ACCUMULATE_ARITH_TAC would take that  *)
(* sum for the result of a step that computes nothing (it picks the first    *)
(* arithmetic register fact), so these steps exclude RSP. The GEN forms take *)
(* a tactic to apply before each accumulation, as X86_GEN_ACCSTEPS_TAC does. *)
(* ------------------------------------------------------------------------- *)

let P521_DMC_ACCSTEP_TAC th aflag s =
  X86_SINGLE_STEP_TAC th s THEN
  (if aflag then TRY(ACCUMULATEX_ARITH_TAC [`RSP`] s THEN CLARIFY_TAC)
   else ALL_TAC);;

let P521_DMC_ACCSTEPS_TAC th anums snums =
  MAP_EVERY (fun n ->
    P521_DMC_ACCSTEP_TAC th (mem n anums) ("s"^string_of_int n)) snums;;

let P521_DMC_GEN_ACCSTEP_TAC acc_preproc th aflag s =
  X86_SINGLE_STEP_TAC th s THEN
  (if aflag then
     acc_preproc THEN TRY(ACCUMULATEX_ARITH_TAC [`RSP`] s THEN CLARIFY_TAC)
   else ALL_TAC);;

let P521_DMC_GEN_ACCSTEPS_TAC acc_preproc th anums snums =
  MAP_EVERY (fun n ->
    let sn = "s"^string_of_int n in
    P521_DMC_GEN_ACCSTEP_TAC (acc_preproc sn) th (mem n anums) sn) snums;;

(* ------------------------------------------------------------------------- *)
(* The simulation of a local point operation as a list of actions: k plain   *)
(* steps, a call of the local mul or sqr whose output is named v (a stack    *)
(* temporary at offset off from the routine's stack pointer), or a macro     *)
(* tactic for an inline field operation with its arguments, output first.    *)
(* ------------------------------------------------------------------------- *)

type p521_dmc_action =
    Dmc521steps of int
  | Dmc521mul of string * int
  | Dmc521sqr of string * int
  | Dmc521macro of (int -> string list -> tactic) * string list;;

(* The number n of the current state sn, from its RIP assumption. *)

let p521_dmc_state_num (asl,w) =
  let fils = can (term_match [] `read RIP s = a`) o concl o snd in
  let rips = concl(snd(find fils asl)) in
  let sv = rand(lhand rips) in
  int_of_string(implode(tl(explode(fst(dest_var sv)))));;

(* Name the output of a call in state sn. After WORD_FORALL_OFFSET_TAC the   *)
(* routine's stack pointer is stackpointer + base, base being the stack used *)
(* by the field operations called (120 for bignum_mul_p521 and               *)
(* bignum_sqr_p521 and their _alt forms, return address included).           *)

let P521_DMC_ABBREV_OUT_TAC base v off n (asl,w) =
  let addr = subst [mk_small_numeral(base + off),`k:num`]
               `word_add stackpointer (word k):int64` in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let rd = subst [addr,`a:int64`; sv,`s:x86state`]
             `read (memory :> bytes(a,8 * 9)) s` in
  let avoids = itlist (union o thm_frees o snd) asl (frees w) in
  let abv = mk_primed_var avoids (mk_var(v,`:num`)) in
  ABBREV_TAC(mk_eq(abv,rd)) (asl,w);;

let P521_DMC_ACTIONS_TAC exec base multac sqrtac =
  let act a (asl,w) =
    let n = p521_dmc_state_num (asl,w) in
    match a with
      Dmc521steps k -> X86_STEPS_TAC exec ((n+1)--(n+k)) (asl,w)
    | Dmc521macro(tac,args) -> tac 0 args (asl,w)
    | Dmc521mul(v,off) ->
        (multac (n+1) THEN P521_DMC_ABBREV_OUT_TAC base v off (n+1)) (asl,w)
    | Dmc521sqr(v,off) ->
        (sqrtac (n+1) THEN P521_DMC_ABBREV_OUT_TAC base v off (n+1)) (asl,w) in
  MAP_EVERY act;;

(* ------------------------------------------------------------------------- *)
(* The macro tactics for the inline operations of the local point            *)
(* operations: the core tactics of the library point-operation proofs        *)
(* (x86/proofs/p521_{jadd,jmixadd}{_alt,}.ml), stated for the blob of the    *)
(* local routines, whose bytes and length are written rmc and rlen in the    *)
(* templates. A p521_dmc_routines record holds the blob, its execution       *)
(* theorem and X86_MACRO_SIM_ABBREV_TAC applied to it, which decodes the     *)
(* blob, so that this is done once per proof.                                *)
(* ------------------------------------------------------------------------- *)

type p521_dmc_routines =
  {p521_dmc_mc: thm;
   p521_dmc_exec: thm * thm option array;
   p521_dmc_macro: int -> (string * term list) list -> term -> tactic ->
              int -> string list -> tactic};;

let mk_p521_dmc_routines mc =
  {p521_dmc_mc = mc; p521_dmc_exec = X86_MK_EXEC_RULE mc;
   p521_dmc_macro = X86_MACRO_SIM_ABBREV_TAC mc};;

let p521_dmc_template r tm =
  let c,l = dest_eq(concl r.p521_dmc_mc) in
  vsubst [c,`rmc:byte list`; mk_small_numeral(length(dest_list l)),`rlen:num`]
         tm;;

(* The modular subtraction of p521_jadd{_alt,} and p521_jmixadd{_alt,}, the  *)
(* nonzero test, the multiplexing and the copy of p521_jadd{_alt,}, and the  *)
(* modular addition and the halving three-way subtraction of p521_jadd_alt.  *)
(* They are those of x86/proofs/p521_jadd.ml and                            *)
(* x86/proofs/p521_jadd_alt.ml, with the lemma P521_HALVE_LEMMA of the last. *)

let P521_DMC_SUB_P521_TAC r lvs =
  r.p521_dmc_macro 37 lvs (p521_dmc_template r
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) t = n
    ==>
    nonoverlapping (word pc,rlen) (word_add (read p3 t) (word n3),72)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) rmc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read RCX s = read RCX t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) s =
              n)
         (\s. read RIP s = pcout /\
              (m < p_521 /\ n < p_521
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                          8 * 9)) s) = (&m - &n) rem &p_521))
         (MAYCHANGE [RIP; RAX; RDX; R8; R9; R10; R11; RBX; R12; R13; R14] ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 9)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  (*** Initial subtraction x - y, comparison result ***)

  P521_DMC_ACCSTEPS_TAC r.p521_dmc_exec [2;4;6;8;10;12;14;16;18] (1--18) THEN

  SUBGOAL_THEN `carry_s18 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `576` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  (*** Further optional subtraction mod 2^521 ***)

  P521_DMC_ACCSTEPS_TAC r.p521_dmc_exec
   [19;21;23;25;27;29;31;33;35] (19--37) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN

  (*** Map things into the reals, doing case analysis over comparison ***)

  TRANS_TAC EQ_TRANS `if m < n then &m - &n + &p_521:int else &m - &n` THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[int_eq] THEN ONCE_REWRITE_TAC[COND_RAND] THEN
   REWRITE_TAC[int_of_num_th; int_sub_th; int_add_th];
   CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ THEN
   EXISTS_TAC `if m:num < n then --(&1):int else &0` THEN
   MAP_EVERY UNDISCH_TAC [`m < p_521`; `n < p_521`] THEN
   REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; p_521] THEN INT_ARITH_TAC] THEN

  (*** Hence show that we get the right result in 521 bits ***)

  CONV_TAC SYM_CONV THEN
  CONV_TAC(RAND_CONV(RAND_CONV BIGNUM_LEXPAND_CONV)) THEN
  ASM_REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`521`; `&0:real`] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`m < p_521`; `n < p_521`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_521] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SING; VAL_WORD_AND_MASK_WORD] THEN
    MATCH_MP_TAC(ARITH_RULE
     `x < 2 EXP (64 * 8) ==> x + 2 EXP 512 * n MOD 2 EXP 9 < 2 EXP 521`) THEN
    MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    REWRITE_TAC[INTEGER_CLOSED]] THEN
  ABBREV_TAC `bb <=> m:num < n` THEN MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_AND_MASK_WORD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_MOD; p_521] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P521_DMC_NONZERO9_TAC r lvs =
  r.p521_dmc_macro 13 lvs (p521_dmc_template r
  `!(t:x86state) pcin pcout p3 n3 p1 n1.
    !n. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) t = n
    ==>
    nonoverlapping (word pc,rlen) (word_add (read p3 t) (word n3),8)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) rmc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read RCX s = read RCX t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) s =
              n)
         (\s. read RIP s = pcout /\
              read(memory :> bytes(word_add (read p3 t) (word n3),8 * 1)) s =
              (if n = 0 then 0 else 2 EXP 64 - 1))
         (MAYCHANGE [RIP; RAX; RDX] ,,
          MAYCHANGE [memory :> bytes(word_add (read p3 t) (word n3),8 * 1)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "n_" o lhand o concl) THEN
  X86_STEPS_TAC r.p521_dmc_exec (1--13) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "n" THEN
  REWRITE_TAC[BIGNUM_OF_WORDLIST_SING; BIGNUM_OF_WORDLIST_EQ_0; ALL;
              WORD_OR_EQ_0] THEN
  REWRITE_TAC[CONJ_ACI] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

let P521_DMC_MUX2_9_TAC r lvs =
  r.p521_dmc_macro 39 lvs (p521_dmc_template r
  `!(t:x86state) pcin pcout p3 n3 p0 n0 p1 n1 p2 n2 pm1 nm1 pm2 nm2.
    !r. read(memory :> bytes(word_add (read p0 t) (word n0),8 * 9)) t = r
    ==>
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) t = a
    ==>
    !b. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) t = b
    ==>
    !m1. read(memory :> bytes(word_add (read pm1 t) (word nm1),8 * 1)) t = m1
    ==>
    !m2. read(memory :> bytes(word_add (read pm2 t) (word nm2),8 * 1)) t = m2
    ==>
    nonoverlapping (word pc,rlen) (word_add (read p3 t) (word n3),72)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) rmc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read RCX s = read RCX t /\
              read(memory :> bytes(word_add (read p0 t) (word n0),8 * 9)) s =
              r /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) s =
              a /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) s =
              b /\
              read(memory :> bytes(word_add (read pm1 t) (word nm1),8 * 1)) s =
              m1 /\
              read(memory :> bytes(word_add (read pm2 t) (word nm2),8 * 1)) s =
              m2)
         (\s. read RIP s = pcout /\
              read(memory :> bytes(word_add (read p3 t) (word n3),8 * 9)) s =
              (if m2 < m1 then a else if m1 < m2 then b else r))
         (MAYCHANGE [RIP; RAX; RBP; R8; R9; R10; R11; R12; R13; R14; R15] ,,
          MAYCHANGE [memory :> bytes(word_add (read p3 t) (word n3),8 * 9)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "m2_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "m1_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "b_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "a_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "r_" o lhand o concl) THEN
  X86_STEPS_TAC r.p521_dmc_exec (1--39) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXPAND_TAC ["m1"; "m2"; "a"; "b"; "r"] THEN
  REWRITE_TAC[BIGNUM_OF_WORDLIST_SING] THEN
  ASM_CASES_TAC `val(m2_0:int64) < val(m1_0:int64)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `val(m1_0:int64) < val(m2_0:int64)` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let P521_DMC_COPY9_TAC r lvs =
  r.p521_dmc_macro 18 lvs (p521_dmc_template r
  `!(t:x86state) pcin pcout p3 n3 p1 n1.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) t = a
    ==>
    nonoverlapping (word pc,rlen) (word_add (read p3 t) (word n3),72) /\
    nonoverlapping (word_add (read p1 t) (word n1),72)
                   (word_add (read p3 t) (word n3),72)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) rmc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read RCX s = read RCX t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) s =
              a)
         (\s. read RIP s = pcout /\
              read(memory :> bytes(word_add (read p3 t) (word n3),8 * 9)) s =
              a)
         (MAYCHANGE [RIP; RAX] ,,
          MAYCHANGE [memory :> bytes(word_add (read p3 t) (word n3),8 * 9)] ,,
          MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "a_" o lhand o concl) THEN
  X86_STEPS_TAC r.p521_dmc_exec (1--18) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[]);;

let P521_DMC_ADD_P521_TAC r lvs =
  r.p521_dmc_macro 40 lvs (p521_dmc_template r
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) t = n
    ==>
    nonoverlapping (word pc,rlen) (word_add (read p3 t) (word n3),72)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) rmc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read RCX s = read RCX t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) s =
              n)
         (\s. read RIP s = pcout /\
              (m < p_521 /\ n < p_521
               ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                          8 * 9)) s = (m + n) MOD p_521))
         (MAYCHANGE [RIP; RAX; RDX; R8; R9; R10; R11; RBX; R12; R13; R14] ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 9)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the m < p_521 /\ n < p_521 assumption ***)

  ASM_CASES_TAC `m < p_521 /\ n < p_521` THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC);
    X86_SIM_TAC r.p521_dmc_exec (1--40)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  (*** Initial non-overflowing addition s = x + y + 1 ***)

  P521_DMC_ACCSTEPS_TAC r.p521_dmc_exec [3;5;7;9;11;13;15;17;19] (1--19) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [sum_s3;sum_s5;sum_s7;sum_s9;sum_s11;sum_s13;sum_s15;sum_s17;sum_s19] =
    m + n + 1`
  ASSUME_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`576`; `&0:real`] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`m < p_521`; `n < p_521`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_ADD] THEN
      REWRITE_TAC[p_521] THEN REAL_ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The net comparison s >= 2^521 <=> x + y >= p_521 ***)

  X86_STEPS_TAC r.p521_dmc_exec (20--21) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [SYM(NUM_REDUCE_CONV `2 EXP 9`); GSYM WORD_OF_BITS_SING_AS_WORD;
    WORD_OF_BITS_SING_AND_WORD]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [WORD_OF_BITS_SING_AS_WORD; NUM_REDUCE_CONV `2 EXP 9`]) THEN
  SUBGOAL_THEN `bit 9 (sum_s19:int64) <=> p_521 <= m + n` SUBST_ALL_TAC THENL
   [REWRITE_TAC[BIT_VAL_MOD] THEN
    SUBGOAL_THEN `val(sum_s19:int64) = (m + n + 1) DIV 2 EXP 512`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
      CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
      REWRITE_TAC[];
      MATCH_MP_TAC(MESON[MOD_LT]
       `y < n /\ (x <= y <=> q) ==> (x <= y MOD n <=> q)`) THEN
      MAP_EVERY UNDISCH_TAC [`m < p_521`; `n < p_521`] THEN
      REWRITE_TAC[p_521] THEN ARITH_TAC];
    ALL_TAC] THEN
  X86_STEPS_TAC r.p521_dmc_exec [22] THEN
  SUBGOAL_THEN
   `val(if p_521 <= m + n then word 512 else word 0:int64) < 512 <=>
    ~(p_521 <= m + n)`
  SUBST_ALL_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN

  (*** The final optional subtraction of either 1 or 2^521 ***)

  P521_DMC_ACCSTEPS_TAC r.p521_dmc_exec
   [23;25;27;29;31;33;35;37;39] (23--40) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN CONV_TAC(RAND_CONV BIGNUM_LEXPAND_CONV) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`64 * 9`;
    `if p_521 <= m + n then &(m + n + 1) - &2 pow 521
     else &(m + n + 1) - &1:real`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC;
    ASM_SIMP_TAC[MOD_ADD_CASES; GSYM NOT_LE; COND_SWAP] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_521] THEN REAL_ARITH_TAC] THEN
  ABBREV_TAC `s = m + n + 1` THEN POP_ASSUM(K ALL_TAC) THEN EXPAND_TAC "s" THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[WORD_AND_MASK; GSYM NOT_LE] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P521_HALVE_LEMMA = prove
 (`!w0 w1 w2 w3 w4 w5 w6 w7 w8:int64.
        bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7;w8] < p_521
        ==> bignum_of_wordlist
             [word_subword (word_join w1 w0:int128) (1,64);
              word_subword (word_join w2 w1:int128) (1,64);
              word_subword (word_join w3 w2:int128) (1,64);
              word_subword (word_join w4 w3:int128) (1,64);
              word_subword (word_join w5 w4:int128) (1,64);
              word_subword (word_join w6 w5:int128) (1,64);
              word_subword (word_join w7 w6:int128) (1,64);
              word_subword (word_join w8 w7:int128) (1,64);
              word_or (word_ushr w8 1) (word_shl (word_and (word 1) w0) 8)] =
            (2 EXP 520 * bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7;w8])
            MOD p_521`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `r = bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7;w8]` THEN
  W(fun (_,w) -> ABBREV_TAC(mk_eq(`out:num`,lhand(rand w)))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(w8:int64) < 2 EXP 9` ASSUME_TAC THENL
   [SUBGOAL_THEN `r DIV 2 EXP 512 < 2 EXP 9` MP_TAC THENL
     [UNDISCH_TAC `r < p_521` THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
      EXPAND_TAC "r" THEN
      CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV)) THEN
      REWRITE_TAC[]];
    ALL_TAC] THEN

  (*** The top word: the low bit of w0 goes to bit 8 (bit 520 overall) ***)

  SUBGOAL_THEN
   `val(word_or (word_ushr w8 1) (word_shl (word_and (word 1) w0) 8):int64) =
    val w8 DIV 2 + 2 EXP 8 * val w0 MOD 2`
  ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) VAL_WORD_OR_DISJOINT o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_USHR;
                  BIT_WORD_SHL; BIT_WORD_0; DIMINDEX_64] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `8 <= i` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~bit (i + 1) (w8:int64)` (fun th -> REWRITE_TAC[th]) THEN
      UNDISCH_TAC `val(w8:int64) < 2 EXP 9` THEN
      REWRITE_TAC[GSYM UPPER_BITS_ZERO] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[VAL_WORD_USHR; VAL_WORD_SHL; DIMINDEX_64] THEN
    ONCE_REWRITE_TAC[WORD_AND_SYM] THEN
    MP_TAC(ISPECL [`w0:int64`; `1`] VAL_WORD_AND_MASK_WORD) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(SPECL [`val(w0:int64)`; `2`] MOD_LT_EQ) THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** So 2 * out = r + p_521 * (r MOD 2), hence out = r / 2 mod p_521 ***)

  SUBGOAL_THEN `2 * out = r + p_521 * val(w0:int64) MOD 2` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (can (term_match []
     `val(word_or a b:int64) = n`) o concl)) THEN
    MAP_EVERY EXPAND_TAC ["out"; "r"] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[VAL_WORD_SUBWORD_JOIN_64; DIMINDEX_64; ARITH_LE; ARITH_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    MAP_EVERY (fun t -> MP_TAC(SPECL [t; `2`] (CONJUNCT1 DIVISION_SIMP)))
     [`val(w0:int64)`; `val(w1:int64)`; `val(w2:int64)`; `val(w3:int64)`;
      `val(w4:int64)`; `val(w5:int64)`; `val(w6:int64)`; `val(w7:int64)`;
      `val(w8:int64)`] THEN
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(w0:int64) MOD 2 <= r` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[bignum_of_wordlist] THEN
    MP_TAC(SPECL [`val(w0:int64)`; `2`] MOD_LE) THEN ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ THEN
  EXISTS_TAC `out - 2 EXP 520 * val(w0:int64) MOD 2` THEN
  MP_TAC(ARITH_RULE `val(w0:int64) MOD 2 < 2`) THEN
  MAP_EVERY UNDISCH_TAC
   [`r < p_521`; `2 * out = r + p_521 * val(w0:int64) MOD 2`;
    `val(w0:int64) MOD 2 <= r`] THEN
  REWRITE_TAC[p_521] THEN ARITH_TAC);;

let P521_DMC_SUB3HW_P521_TAC r lvs =
  r.p521_dmc_macro 112 lvs (p521_dmc_template r
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2 p4 n4.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) t = n
    ==>
    !k. read(memory :> bytes(word_add (read p4 t) (word n4),8 * 9)) t = k
    ==> nonoverlapping (word pc,rlen) (word_add (read p3 t) (word n3),72)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) rmc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read RCX s = read RCX t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) s =
              n /\
              read(memory :> bytes(word_add (read p4 t) (word n4),8 * 9)) s =
              k)
         (\s. read RIP s = pcout /\
              (m < 2 EXP 522 /\ n <= p_521 /\ k <= p_521
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                     8 * 9)) s) = ((&m - &n - &k) * &2 pow 520) rem &p_521))
            (MAYCHANGE [RIP; RAX; RBX; RBP; RDX; R8; R9;
                        R10; R11; R12; R13; R14; R15] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 9)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the bound assumption for simplicity ***)

  ASM_CASES_TAC `m < 2 EXP 522 /\ n <= p_521 /\ k <= p_521` THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC);
    X86_SIM_TAC r.p521_dmc_exec (1--112)] THEN

  (*** Digitize and introduce the sign-flipped versions of n and k ***)

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "k_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "m_" o lhand o concl) THEN
  ABBREV_TAC
   `n' = bignum_of_wordlist
    [word_not n_0; word_not n_1; word_not n_2; word_not n_3; word_not n_4;
     word_not n_5; word_not n_6; word_not n_7; word_xor n_8 (word 0x1FF)]` THEN
  ABBREV_TAC
   `k' = bignum_of_wordlist
    [word_not k_0; word_not k_1; word_not k_2; word_not k_3; word_not k_4;
     word_not k_5; word_not k_6; word_not k_7; word_xor k_8 (word 0x1FF)]` THEN

  MAP_EVERY (fun (v,w,b) ->
   SUBGOAL_THEN (mk_eq(mk_binop `(-):num->num->num` `p_521` v,w))
   ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `n + m:num = p ==> p - n = m`) THEN
    MAP_EVERY EXPAND_TAC [fst(dest_var v); fst(dest_var w)] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    SUBGOAL_THEN
     (subst [b,`x:int64`]
       `&(val(word_xor (x:int64) (word 511))):real = &2 pow 9 - &1 - &(val x)`)
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_VAL_WORD_XOR];
      REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64; p_521] THEN
      REAL_ARITH_TAC] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MATCH_MP_TAC(REAL_ARITH
     `n':real = n ==> (n + c) - &2 * n' = c - n`) THEN
    REWRITE_TAC[VAL_WORD_AND_MASK_WORD; ARITH_RULE `511 = 2 EXP 9 - 1`] THEN
    REWRITE_TAC[REAL_OF_NUM_EQ] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC (mk_binop `(<=):num->num->bool` v `p_521`) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
     `n <= p ==> n DIV 2 EXP 512 <= p DIV 2 EXP 512`)) THEN
    EXPAND_TAC (fst(dest_var v)) THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC])
  [`n:num`,`n':num`,`n_8:int64`; `k:num`,`k':num`,`k_8:int64`] THEN

  SUBGOAL_THEN
   `((&m - &n - &k) * &2 pow 520) rem &p_521 =
    ((&m + (&p_521 - &n) + (&p_521 - &k)) * &2 pow 520) rem &p_521`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; INT_OF_NUM_REM]] THEN

  (*** The initial three-operand addition s = ca, then forget the inputs ***)

  ABBREV_TAC `ca:num = m + n' + k'` THEN
  SUBGOAL_THEN `ca < 2 EXP 523` ASSUME_TAC THENL
   [EXPAND_TAC "ca" THEN
    UNDISCH_THEN `p_521 - n = n'` (SUBST1_TAC o SYM) THEN
    UNDISCH_THEN `p_521 - k = k'` (SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `m < 2 EXP 522` THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN

  P521_DMC_ACCSTEPS_TAC r.p521_dmc_exec
   [4;8;12;16;20;24;28;32;36;39;42;45;48;51;54;57;60;63] (1--64) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [sum_s39; sum_s42; sum_s45; sum_s48; sum_s51; sum_s54; sum_s57; sum_s60;
      word_add sum_s63 (word 1024)] = ca`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`576`; `&0:real`] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ca < 2 EXP 523` THEN REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
      ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[REAL_OF_NUM_MOD; GSYM REAL_OF_NUM_ADD] THEN
    EXPAND_TAC "ca" THEN
    UNDISCH_THEN `p_521 - n = n'` (SUBST1_TAC o SYM) THEN
    UNDISCH_THEN `p_521 - k = k'` (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; GSYM REAL_OF_NUM_ADD] THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"; "k"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_521] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `m:num` o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `n:num` o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `k:num` o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `n':num` o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `k':num` o concl)))] THEN

  (*** Breaking the problem down to (h + l) MOD p_521 ***)

  SUBGOAL_THEN `ca MOD p_521 = (ca DIV 2 EXP 521 + ca MOD 2 EXP 521) MOD p_521`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
     [ARITH_RULE `ca = 2 EXP 521 * ca DIV 2 EXP 521 + ca MOD 2 EXP 521`] THEN
    REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC(NUMBER_RULE
     `(e == 1) (mod p) ==> (e * h + l == h + l) (mod p)`) THEN
    REWRITE_TAC[p_521; CONG] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ca DIV 2 EXP 521 < 2 EXP 64 /\ ca MOD 2 EXP 521 < 2 EXP 521`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN UNDISCH_TAC `ca < 2 EXP 523` THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** Splitting up and stuffing 1 bits into the low part ***)

  X86_STEPS_TAC r.p521_dmc_exec (65--74) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_AND_ASSOC; DIMINDEX_64]) THEN
  MAP_EVERY ABBREV_TAC
   [`topw:int64 = word_add sum_s63 (word 1024)`;
    `h:int64 = word_ushr topw 9`;
    `d:int64 = word_or topw (word 18446744073709551104)`;
    `dd:int64 = word_and sum_s42 (word_and sum_s45 (word_and sum_s48
      (word_and sum_s51 (word_and sum_s54 (word_and sum_s57 sum_s60)))))`] THEN

  (*** The comparison in its direct condensed form ***)

  P521_DMC_ACCSTEPS_TAC r.p521_dmc_exec [76;78;80] (75--80) THEN

  SUBGOAL_THEN
   `&(val (word_add h (word 1):int64)):real = &(val h) + &1`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES; VAL_WORD_ADD_CASES] THEN
    REWRITE_TAC[DIMINDEX_64; VAL_WORD_1] THEN
    MATCH_MP_TAC(MESON[] `p ==> (if p then x else y) = x`) THEN
    SUBST1_TAC(SYM(ASSUME `word_ushr topw 9 = (h:int64)`)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `carry_s80 <=>
    2 EXP 192 <=
      2 EXP 128 * val(d:int64) + 2 EXP 64 * val(dd:int64) +
      val(h:int64) + val(sum_s39:int64) + 1`
  (ASSUME_TAC o SYM) THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `192` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The final carry chain and the rotation ***)

  P521_DMC_ACCSTEPS_TAC r.p521_dmc_exec (81--89) (81--90) THEN
  X86_STEPS_TAC r.p521_dmc_exec (91--112) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s112" THEN

  (*** The value r before the rotation is ca MOD p_521 ***)

  SUBGOAL_THEN
   `bignum_of_wordlist
     [sum_s81; sum_s82; sum_s83; sum_s84; sum_s85; sum_s86; sum_s87; sum_s88;
      word_and sum_s89 (word 511)] = ca MOD p_521`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl) o
      check (can (term_match [] `ca MOD p_521 = x`) o concl)) THEN

    (*** Evaluate d and un-condense the inequality ***)

    SUBGOAL_THEN
     `val(d:int64) = 2 EXP 9 * (2 EXP 55 - 1) + val(topw:int64) MOD 2 EXP 9`
    SUBST_ALL_TAC THENL
     [EXPAND_TAC "d" THEN ONCE_REWRITE_TAC[WORD_BITWISE_RULE
       `word_or a b = word_or b (word_and a (word_not b))`] THEN
      SIMP_TAC[VAL_WORD_OR_DISJOINT; WORD_BITWISE_RULE
       `word_and x (word_and y (word_not x)) = word 0`] THEN
      REWRITE_TAC[GSYM VAL_WORD_AND_MASK_WORD] THEN
      CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN

    SUBGOAL_THEN
     `2 EXP 512 * val(topw:int64) MOD 2 EXP 9 +
      bignum_of_wordlist
       [sum_s39; sum_s42; sum_s45; sum_s48; sum_s51; sum_s54; sum_s57; sum_s60] =
      ca MOD 2 EXP 521`
    (LABEL_TAC "*") THENL
     [CONV_TAC SYM_CONV THEN EXPAND_TAC "ca" THEN
      REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
      REWRITE_TAC[ARITH_RULE `2 EXP 521 = 2 EXP 512 * 2 EXP 9`] THEN
      REWRITE_TAC[SYM(NUM_REDUCE_CONV `64 * 8`)] THEN
      SIMP_TAC[LENGTH; ARITH_LT; ARITH_LE; MOD_MULT_MOD; ADD_CLAUSES;
               ARITH_SUC; BIGNUM_OF_WORDLIST_BOUND; MOD_LT; DIV_LT;
               MOD_MULT_ADD; DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
      REWRITE_TAC[BIGNUM_OF_WORDLIST_SING] THEN ARITH_TAC;
      ALL_TAC] THEN

    SUBGOAL_THEN
     `2 EXP 521 <= ca MOD 2 EXP 521 + val(h:int64) + 1 <=> carry_s80`
    MP_TAC THENL
     [REMOVE_THEN "*" (SUBST1_TAC o SYM) THEN EXPAND_TAC "carry_s80" THEN
      ONCE_REWRITE_TAC[bignum_of_wordlist] THEN
      MATCH_MP_TAC(TAUT
       `!p q. ((p ==> ~r) /\ (q ==> ~s)) /\ (p <=> q) /\ (~p /\ ~q ==> (r <=> s))
              ==> (r <=> s)`) THEN
      MAP_EVERY EXISTS_TAC
       [`bignum_of_wordlist
          [sum_s42; sum_s45; sum_s48; sum_s51; sum_s54; sum_s57; sum_s60] <
         2 EXP (64 * 7) - 1`;
        `val(dd:int64) < 2 EXP 64 - 1`] THEN
      CONJ_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC(ARITH_RULE
        `2 EXP 64 * b + d < 2 EXP 64 * (a + 1) + c ==> a < b ==> ~(c <= d)`) THEN
        MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN
        MP_TAC(SPEC `sum_s39:int64` VAL_BOUND_64) THEN ARITH_TAC;
        SIMP_TAC[BIGNUM_OF_WORDLIST_LT_MAX; LENGTH; ARITH_EQ; ARITH_SUC]] THEN
      REWRITE_TAC[GSYM NOT_ALL] THEN MP_TAC(ISPEC `dd:int64` VAL_EQ_MAX) THEN
      SIMP_TAC[VAL_BOUND_64; DIMINDEX_64; ARITH_RULE
        `a < n ==> (a < n - 1 <=> ~(a = n - 1))`] THEN
      DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "dd" THEN
      REWRITE_TAC[WORD_NOT_AND; ALL; WORD_OR_EQ_0] THEN
      REWRITE_TAC[WORD_RULE `word_not d = e <=> d = word_not e`] THEN
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
      REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_REDUCE_CONV THEN
      MP_TAC(ARITH_RULE `val(topw:int64) MOD 2 EXP 9 = 511 \/
                         val(topw:int64) MOD 2 EXP 9 < 511`) THEN
      MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN
      MP_TAC(SPEC `sum_s39:int64` VAL_BOUND_64) THEN ARITH_TAC;
      FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_iff(concl th) && rand(concl th) = `carry_s80:bool`))] THEN

    (*** Also evaluate h ***)

    SUBGOAL_THEN `val(h:int64) = ca DIV 2 EXP 521` SUBST_ALL_TAC THENL
     [EXPAND_TAC "h" THEN REWRITE_TAC[VAL_WORD_USHR] THEN
      EXPAND_TAC "ca" THEN
      CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN

    (*** Now complete the mathematics ***)

    SUBGOAL_THEN
     `2 EXP 521 <= ca MOD 2 EXP 521 + ca DIV 2 EXP 521 + 1 <=>
      p_521 <= ca DIV 2 EXP 521 + ca MOD 2 EXP 521`
    SUBST1_TAC THENL [REWRITE_TAC[p_521] THEN ARITH_TAC; DISCH_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
    MAP_EVERY EXISTS_TAC
     [`521`;
      `if ca DIV 2 EXP 521 + ca MOD 2 EXP 521 < p_521
       then &(ca DIV 2 EXP 521 + ca MOD 2 EXP 521)
       else &(ca DIV 2 EXP 521 + ca MOD 2 EXP 521) - &p_521`] THEN
    REPEAT CONJ_TAC THENL
     [BOUNDER_TAC[];
      REWRITE_TAC[p_521] THEN ARITH_TAC;
      REWRITE_TAC[p_521] THEN ARITH_TAC;
      ALL_TAC;
      W(MP_TAC o PART_MATCH (lhand o rand) MOD_CASES o rand o lhand o snd) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `ca < 2 EXP 523` THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      ONCE_REWRITE_TAC[COND_RAND] THEN
      SIMP_TAC[GSYM NOT_LE; COND_SWAP; GSYM REAL_OF_NUM_SUB; COND_ID]] THEN
    ASM_REWRITE_TAC[GSYM NOT_LE; COND_SWAP] THEN
    REMOVE_THEN "*" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
    REWRITE_TAC[VAL_WORD_AND_MASK_WORD; bignum_of_wordlist] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_MOD; p_521] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ALL_TAC] THEN

  (*** The rotation is the halving modulo p_521 ***)

  W(MP_TAC o PART_MATCH (lhand o rand) P521_HALVE_LEMMA o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ] THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (can (term_match []
    `bignum_of_wordlist l = ca MOD p_521`) o concl)) THEN
  CONV_TAC MOD_DOWN_CONV THEN REWRITE_TAC[MULT_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the local point operations, which is all the main        *)
(* safety proofs need (the event trace of the whole function depends on the  *)
(* scalars). The routine is stepped to its return, each call of the local    *)
(* mul or sqr being simulated by the memory-safety form of its subroutine    *)
(* theorem; calls is a list of (blob offset, callee mc, its pointer          *)
(* arguments, theorem).                                                      *)
(* ------------------------------------------------------------------------- *)

let P521_DMC_MS_CALL_TAC r off subtmc args th =
  X86_SUBROUTINE_SIM_TAC (r.p521_dmc_mc,r.p521_dmc_exec,off,subtmc,th)
    ([`read events s`] @ args @
     [mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),mk_small_numeral off);
      `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]);;

let P521_DMC_MS_ROUTINE_TAC r calls frame =
  let entry off =
    mk_comb(`word:num->int64`,
      mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),mk_small_numeral off)) in
  let tacs = map (fun (off,subtmc,args,th) ->
    entry off,P521_DMC_MS_CALL_TAC r off subtmc args th) calls in
  let ripof (asl,w) =
    rand(concl(snd(find (fun (_,th) ->
      can (term_match [] `read RIP s = a`) (concl th)) asl))) in
  let rec run (asl,w) =
    let rip = ripof (asl,w) in
    if rip = `returnaddress:int64` then ALL_TAC (asl,w) else
    let n = p521_dmc_state_num (asl,w) in
    let tac = match filter (fun (r',_) -> r' = rip) tacs with
                (_,t)::_ -> t (n+1)
              | [] -> X86_STEPS_TAC r.p521_dmc_exec [n+1] in
    (tac THEN run) (asl,w) in
  REPEAT(W(fun (asl,w) ->
    if name_of(fst(dest_forall w)) = "stackpointer" then NO_TAC
    else GEN_TAC)) THEN
  WORD_FORALL_OFFSET_TAC frame THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst r.p521_dmc_exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0" THEN run THEN P521_DMUL_MS_FINAL_TAC;;

(* ========================================================================= *)
(* The local wNAF recoding and checked mixed addition subroutines, the same  *)
(* code in both functions. Each proof states their theorems for its own      *)
(* code and stack frame, and proves them with the tactics below.             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The recoding subroutine.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The register values set up before the loop, for 2 <= w <= 8. *)

let P521_DMUL_RECODE_INIT = prove
 (`!w. w < 9
       ==> 2 <= w
       ==> word_zx (word_sub (word_zx (word_zx (word_zx (word w:int64):int32)
                                                :int64):int32)
                              (word 1)):int64 = word(w - 1) /\
           word_shl (word 1:int64)
             (val (word (val (word_zx (word_sub (word_zx (word_zx (word_zx
                (word w:int64):int32):int64):int32) (word 1)):int64) MOD 256)
                :byte) MOD 64) =
           word(2 EXP (w - 1)) /\
           word_sub (word_shl (word 1:int64)
             (val (word (val (word_zx (word_zx (word w:int64):int32):int64)
                         MOD 256):byte) MOD 64)) (word 1) =
           word(2 EXP w - 1)`,
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV));;

(* The bit of k shifted into the window (mov rdx,[rsi+8*rdx]; shr rdx,cl;
   and edx,1 with cl the low byte of the bit index j). *)

let P521_DMUL_RECODE_BIT = prove
 (`!k j. word_zx (word_and (word_zx (word_ushr
                    (word (bigdigit k (j DIV 64)):int64)
                    (val (word (j MOD 256):byte) MOD 64)):int32)
                  (word 1)):int64 =
         word(bitval(ODD(k DIV 2 EXP j)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_AND_1; BIT_WORD_ZX; BIT_WORD_USHR; BIT_WORD] THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; VAL_WORD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN; ARITH_RULE `256 = 2 EXP 8 /\ 64 = 2 EXP 6`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ADD_CLAUSES; GSYM(ARITH_RULE `2 EXP 6 = 64`); MOD_LT_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[P521_DMUL_ODD_BIGDIGIT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV);;

(* The next window and the current digit, as computed by the loop body. *)

let P521_DMUL_RECODE_WIN = prove
 (`!w k i.
        2 <= w /\ w <= 8 /\ i < 522
        ==> word_add
             (if bit 0 (word_ushr (word (p521_wnaf_win w k i):int64) 0)
              then word_and (word (p521_wnaf_win w k i)) (word (2 EXP (w - 1)))
              else word_ushr (word (p521_wnaf_win w k i)) 1)
             (word_and
               (word_neg
                (word_zx (word_and
                  (word_zx (word_ushr
                             (word (bigdigit k ((i + w) DIV 64)):int64)
                             (val (word ((i + w) MOD 256):byte) MOD 64)):int32)
                  (word 1)):int64))
               (word (2 EXP (w - 1)))) =
            word (p521_wnaf_win w k (i + 1)):int64`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[P521_DMUL_RECODE_BIT; WORD_AND_MASK; WORD_USHR_ZERO;
              BIT_LSB_WORD] THEN
  REWRITE_TAC[GSYM ADD1; p521_wnaf_win; GSYM BITVAL_ODD] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] P521_WNAF_WIN_BOUND) THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] P521_WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ODD(p521_wnaf_win w k i)` THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THENL
   [ASM_SIMP_TAC[P521_DMUL_WORD_AND_POW2_WIN; ARITH_RULE `2 <= w ==> 1 <= w`;
                 ARITH_RULE `w <= 8 ==> w <= 64`];
    SUBGOAL_THEN `p521_wnaf_win w k i < 2 EXP 64` ASSUME_TAC THENL
     [TRANS_TAC LET_TRANS `2 EXP w` THEN ASM_REWRITE_TAC[LT_EXP] THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[P521_DMUL_WORD_USHR_WORD_SMALL; EXP_1]]] THEN
  ASM_CASES_TAC `ODD(k DIV 2 EXP (i + w))` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] THEN
  REWRITE_TAC[WORD_ADD]);;

let P521_DMUL_RECODE_DIGIT = prove
 (`!w k i.
        2 <= w /\ w <= 8
        ==> (if ~bit 0 (word_ushr (word (p521_wnaf_win w k i):int64) 0)
             then word 0
             else word_add
                   (word_neg
                     (word_add
                       (word_and (word (p521_wnaf_win w k i))
                                 (word (2 EXP (w - 1))))
                       (word (val (word_and (word (p521_wnaf_win w k i))
                                            (word (2 EXP (w - 1))):int64)))))
                   (word (p521_wnaf_win w k i))) =
            iword(p521_wnaf_digit w k i):int64`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_USHR_ZERO; BIT_LSB_WORD; p521_wnaf_digit] THEN
  ASM_CASES_TAC `ODD(p521_wnaf_win w k i)` THEN
  ASM_REWRITE_TAC[GSYM WORD_IWORD] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] P521_WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[P521_DMUL_WORD_AND_POW2_WIN; ARITH_RULE `2 <= w ==> 1 <= w`;
               ARITH_RULE `w <= 8 ==> w <= 64`] THEN
  REWRITE_TAC[WORD_VAL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[GSYM WORD_ADD; GSYM MULT_2; GSYM(CONJUNCT2 EXP)] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= w ==> SUC(w - 1) = w`] THEN
    REWRITE_TAC[WORD_RULE `word_add (word_neg x) y = word_sub y x`] THEN
    REWRITE_TAC[INT_OF_NUM_POW; IWORD_INT_SUB; GSYM WORD_IWORD];
    REWRITE_TAC[WORD_ADD_0; WORD_NEG_0; GSYM WORD_IWORD]]);;

(* The proof of P521_DMUL_LOCAL_RECODE_MEMSAFE, for the subroutine at
   pc + entry of the code with execution theorem exec. *)

let P521_DMC_RECODE_MEMSAFE_TAC exec entry =
  let pcplus n = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral n) in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_WHILE_PUP_TAC `522` (pcplus(entry + 0x28)) (pcplus(entry + 0x6f))
   `\i s. (read RDI s = out /\ read RSI s = sc /\ read R8 s = word w /\
           read R9 s = word 0 /\ read R10 s = word(2 EXP (w - 1)) /\
           read RAX s = word(p521_wnaf_win w k i) /\ read R11 s = word i /\
           read RSP s = stackpointer /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           read (memory :> bytes(sc,72)) s = k /\
           read (memory :> bytes(out,i)) s = p521_wnaf_bytes w k i /\
           (exists ea. read events s = APPEND ea e /\
                       memaccess_inbounds ea [sc,72; out,522; stackpointer,8]
                                             [out,522])) /\
          (read ZF s <=> i = 522)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `read (memory :> bytes64 sc) s0 = word(bigdigit k 0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      REWRITE_TAC[ARITH_RULE `72 = 8 * 9`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
      REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0; WORD_VAL];
      ALL_TAC] THEN
    X86_STEPS_TAC exec (1--12) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN
    P521_DMUL_MEMSAFE_CONJ_TAC THEN
    MP_TAC(SPEC `w:num` P521_DMUL_RECODE_INIT) THEN
    ASM_REWRITE_TAC[ARITH_RULE `w < 9 <=> w <= 8`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[WORD_AND_MASK_WORD; p521_wnaf_win; VAL_WORD_BIGDIGIT] THEN
    REWRITE_TAC[p521_wnaf_bytes; bigdigit; MULT_CLAUSES; EXP; DIV_1] THEN
    ASM_SIMP_TAC[MOD_MOD_EXP_MIN; ARITH_RULE `w <= 8 ==> MIN 64 w = w`];

    (*** Loop body ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    VAL_INT64_TAC `i:num` THEN VAL_INT64_TAC `w:num` THEN
    REWRITE_TAC[P521_DMUL_READ_MEMORY_BYTES_STEP] THEN
    ENSURES_INIT_TAC "s0" THEN P521_DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC exec (1--12) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN
    SUBGOAL_THEN `read RDX s12:int64 = word((i + w) DIV 64)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
      ASM_SIMP_TAC[P521_DMUL_WORD_USHR_WORD_SMALL;
                   ARITH_RULE `i < 522 /\ w <= 8 ==> i + w < 2 EXP 64`] THEN
      CONV_TAC NUM_REDUCE_CONV;
      FIRST_X_ASSUM(K ALL_TAC o check
       (can (term_match [] `read RDX s12 = a`) o concl)) THEN
      DISCH_TAC] THEN
    SUBGOAL_THEN `val(word((i + w) DIV 64):int64) = (i + w) DIV 64`
    ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 522` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(i + w) DIV 64 < 9` ASSUME_TAC THENL
     [UNDISCH_TAC `i < 522` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes64 (word_add sc (word(8 * ((i + w) DIV 64))))) s12 =
      word(bigdigit k ((i + w) DIV 64))`
    ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      REWRITE_TAC[ARITH_RULE `72 = 8 * 9`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
      REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < 522 /\ w <= 8 ==> (i + w) DIV 64 < 9`] THEN
      REWRITE_TAC[WORD_VAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `read RCX s12:int64 = word(i + w)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM WORD_ADD];
      FIRST_X_ASSUM(K ALL_TAC o check
       (can (term_match [] `read RCX s12 = a`) o concl)) THEN
      DISCH_TAC] THEN
    SUBGOAL_THEN `val(word(i + w):int64) = i + w` ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 522` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    X86_STEPS_TAC exec (13--20) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    P521_DMUL_MEMSAFE_CONJ_TAC THEN
    ASM_SIMP_TAC[P521_DMUL_RECODE_WIN; P521_DMUL_RECODE_DIGIT;
                 P521_DMUL_ZF_522] THEN
    REWRITE_TAC[GSYM WORD_ADD; GSYM ADD1; p521_wnaf_bytes] THEN
    REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8; DIMINDEX_32;
                DIMINDEX_64; MOD_MOD_EXP_MIN; MOD_MOD_REFL] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL];

    (*** Back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LT_IMP_NE] THEN
    ENSURES_INIT_TAC "s0" THEN P521_DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC exec [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    P521_DMUL_MEMSAFE_CONJ_TAC;

    (*** Exit and return ***)

    REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN P521_DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC exec (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    P521_DMUL_MEMSAFE_CONJ_TAC];;

(* The plain correctness P521_DMUL_LOCAL_RECODE_CORRECT from the theorem th
   of P521_DMUL_LOCAL_RECODE_MEMSAFE, whose variables are those of the goal
   and then the initial event trace. *)

let P521_DMC_RECODE_CORRECT_TAC th (asl,w) =
  let vs = fst(strip_forall w) in
  (REPEAT GEN_TAC THEN DISCH_TAC THEN
   REWRITE_TAC[ensures] THEN X_GEN_TAC `s:x86state` THEN STRIP_TAC THEN
   MP_TAC(SPECL (vs @ [`read events s`]) th) THEN
   ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:x86state`) THEN
   ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
   SIMP_TAC[])
  (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The checked mixed addition subroutine.                                    *)
(* ------------------------------------------------------------------------- *)

let P521_DMUL_ADDCHK_SIGN = prove
 (`!neg idx.
        idx < 32
        ==> (ival(if neg then word_neg (word (2 * idx + 1))
                  else word (2 * idx + 1):int64) < &0 <=> neg)`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  BOOL_CASES_TAC `neg:bool` THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC INT_REDUCE_CONV);;

(* The table entry offset 144 * (|d| >> 1) as computed by mov; neg; cmovs;
   shr 1; lea [rax+8*rax]; shl 4. *)

let P521_DMUL_ADDCHK_OFFSET =
  CONV_RULE(TOP_DEPTH_CONV let_CONV) (prove
   (`!neg idx.
        idx < 32
        ==> let d = if neg then word_neg(word(2 * idx + 1))
                    else word(2 * idx + 1):int64 in
            let a = word_ushr (if ival(word_neg d) < &0 then d
                               else word_neg d) 1 in
            word_shl (word_add a (word(8 * val a))) 4 = word(144 * idx)`,
    GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
    BOOL_CASES_TAC `neg:bool` THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV)));;

(* The zero test by an OR chain (mov rax,[a]; or rax,[a+8]; ...). *)

let P521_DMUL_OR9_EQ_0 = prove
 (`!a b c d e f g h i:int64.
     val(word_or (word_or (word_or (word_or (word_or (word_or (word_or
          (word_or a b) c) d) e) f) g) h) i) = 0 <=>
     bignum_of_wordlist [a;b;c;d;e;f;g;h;i] = 0`,
  REWRITE_TAC[VAL_EQ_0; WORD_OR_EQ_0; BIGNUM_OF_WORDLIST_EQ_0; ALL] THEN
  CONV_TAC TAUT);;

(* The negation p_521 - y of a reduced y by complementing its 521 bits: NOT
   on the low 8 words and XOR 0x1FF on the top word. *)

let P521_DMUL_NEG9 = prove
 (`!y0 y1 y2 y3 y4 y5 y6 y7 y8:int64.
     bignum_of_wordlist [y0;y1;y2;y3;y4;y5;y6;y7;y8] <= p_521
     ==> bignum_of_wordlist
          [word_not y0; word_not y1; word_not y2; word_not y3; word_not y4;
           word_not y5; word_not y6; word_not y7; word_xor y8 (word 511)] =
         p_521 - bignum_of_wordlist [y0;y1;y2;y3;y4;y5;y6;y7;y8]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `n + m:num = p ==> m = p - n`) THEN
  SUBGOAL_THEN `val(y8:int64) < 2 EXP 9` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
     `n <= p ==> n DIV 2 EXP 512 <= p DIV 2 EXP 512`)) THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `word_and (y8:int64) (word 511) = y8` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
    REWRITE_TAC[ARITH_RULE `511 = 2 EXP 9 - 1`; VAL_WORD_AND_MASK_WORD] THEN
    ASM_SIMP_TAC[MOD_LT];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
  ASM_REWRITE_TAC[REAL_VAL_WORD_XOR; REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[p_521] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

(* Rewrite the (conditional) RIP of state s_n. *)

let P521_RIP_REWRITE_TAC n ths =
  let s = mk_var("s"^string_of_int n,`:x86state`) in
  let pat = vsubst [s,`s:x86state`] `read RIP s = a` in
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE ths o
    check (can (term_match [] pat) o concl));;

(* Case split on the condition of a conditional RIP at state n. *)

let P521_DMUL_BRANCH_TAC n (tac1:tactic) (tac2:tactic) =
  let s = mk_var("s"^string_of_int n,`:x86state`) in
  let pat = vsubst [s,`s:x86state`] `read RIP s = a` in
  FIRST_ASSUM(fun th ->
    let tm = concl th in
    if can (term_match [] pat) tm && is_cond (rand tm) then
      let c,_ = dest_cond(rand tm) in
      ASM_CASES_TAC c THENL
       [P521_RIP_REWRITE_TAC n [ASSUME c] THEN tac1;
        P521_RIP_REWRITE_TAC n [ASSUME (mk_neg c)] THEN tac2]
    else NO_TAC);;

(* The proofs of P521_DMUL_LOCAL_ADDCHK_CORRECT and                          *)
(* P521_DMUL_LOCAL_ADDCHK_MEMSAFE take the execution theorem exec of the     *)
(* code and the offset b of RSP at the call from the stack pointer of the    *)
(* main theorem (the return address is at b, the accumulator at b + 8 and    *)
(* the temporaries above it, up to b + 728), and the simulation tactics of   *)
(* the local mixed addition, multiplication and doubling. The correctness    *)
(* proof also takes the representation rep                                  *)
(* (p521_dmul_plain_representation), whose tactics start the proof of the    *)
(* postcondition at the end of each branch, add the comparison of the y      *)
(* coordinates and put the result of a multiplication in the form that the   *)
(* comparison expects.                                                       *)

let p521_dmc_stack_read b n s =
  vsubst [mk_small_numeral(b + n),`n:num`; mk_var(s,`:x86state`),`s:x86state`]
   `read (memory :> bytes (word_add stackpointer (word n),8 * 9)) s`;;

let p521_dmc_wl9 v =
  mk_list(map (fun i -> mk_var(v^"_"^string_of_int i,`:int64`)) (0--8),
          `:int64`);;

let p521_dmc_bwl9 v = mk_comb(`bignum_of_wordlist`,p521_dmc_wl9 v);;

let P521_DMC_ADDCHK_CORRECT_TAC exec b rep (mixadd,mul,double) =
  let prelude = rep.p521_dmr_addchk_prelude_tac
  and eqtac = rep.p521_dmr_addchk_eq_tac
  and mulres = rep.p521_dmr_mul_step_tac in
  let rd = p521_dmc_stack_read b in
  let reread n s v =
    SUBGOAL_THEN (mk_eq(rd n s,v)) ASSUME_TAC THENL
     [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
      ALL_TAC] in
  let az0 = mk_eq(p521_dmc_bwl9 "az",`0`)
  and vvy = mk_eq(p521_dmc_bwl9 "vv",`y:num`) in

  (*** Initial normalization ***)

  REWRITE_TAC[NONOVERLAPPING_CLAUSES; bignum_triple_from_memory; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP P521_DMUL_IWORD_SIGNED_ODD) THEN
  SPEC_TAC(`(d:int) < &0`,`neg:bool`) THEN GEN_TAC THEN
  REWRITE_TAC[WORD_RULE
   `word_add tab (word(144 * idx + 72)):int64 =
    word_add (word_add tab (word(144 * idx))) (word 72)`] THEN
  ABBREV_TAC `ent = word_add tab (word(144 * idx)):int64` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN

  (*** Pointer computation, copy of x, conditional negation of y ***)

  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "tx_" `read (memory :> bytes (ent,8 * 9)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "ty_"
   `read (memory :> bytes (word_add ent (word 72),8 * 9)) s0` THEN
  X86_STEPS_TAC exec (1--7) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    SIMP_RULE[P521_DMUL_ADDCHK_OFFSET; ASSUME `idx < 32`] o
    check (can (term_match [] `read RDI s7 = a`) o concl)) THEN
  RULE_ASSUM_TAC
   (REWRITE_RULE[ASSUME `word_add tab (word (144 * idx)) = ent`]) THEN
  X86_STEPS_TAC exec (8--29) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    SIMP_RULE[P521_DMUL_ADDCHK_SIGN; ASSUME `idx < 32`] o
    check (can (term_match [] `read SF s29 <=> a`) o concl)) THEN
  X86_STEPS_TAC exec (30--75) THEN

  (*** The mixed addition and the test of its z coordinate ***)

  ABBREV_TAC `tyy = bignum_of_wordlist
   [if neg then word_not ty_0 else ty_0; if neg then word_not ty_1 else ty_1;
    if neg then word_not ty_2 else ty_2; if neg then word_not ty_3 else ty_3;
    if neg then word_not ty_4 else ty_4; if neg then word_not ty_5 else ty_5;
    if neg then word_not ty_6 else ty_6; if neg then word_not ty_7 else ty_7;
    if neg then word_xor ty_8 (word 511) else ty_8]` THEN
  SUBGOAL_THEN
   (mk_conj(mk_eq(rd 440 "s75",`tx:num`),mk_eq(rd 512 "s75",`tyy:num`)))
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  mixadd 76 THEN
  BIGNUM_LDIGITIZE_TAC "ax_" (rd 224 "s76") THEN
  BIGNUM_LDIGITIZE_TAC "ay_" (rd 296 "s76") THEN
  BIGNUM_LDIGITIZE_TAC "az_" (rd 368 "s76") THEN
  X86_STEPS_TAC exec (77--86) THEN

  (*** Characterize the conditionally negated y coordinate ***)

  SUBGOAL_THEN `ty < p_521 ==> tyy = (if neg then p_521 - ty else ty)`
  ASSUME_TAC THENL
   [P521_DMUL_EXPAND_WL_TAC `tyy:num` THEN
    P521_DMUL_EXPAND_WL_TAC `ty:num` THEN
    DISCH_TAC THEN BOOL_CASES_TAC `neg:bool` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC P521_DMUL_NEG9 THEN ASM_SIMP_TAC[LT_IMP_LE];
    ALL_TAC] THEN

  (*** Case split on the z coordinate of the sum ***)

  P521_RIP_REWRITE_TAC 86 [P521_DMUL_OR9_EQ_0] THEN
  ASM_CASES_TAC az0 THENL
   [P521_RIP_REWRITE_TAC 86 [ASSUME az0] THEN

    (*** Zero z: compute y' * z^3 and compare it with y ***)

    X86_STEPS_TAC exec (87--90) THEN
    mul 91 THEN BIGNUM_LDIGITIZE_TAC "zza_" (rd 584 "s91") THEN mulres THEN
    X86_STEPS_TAC exec (92--95) THEN
    reread 584 "s95" (p521_dmc_bwl9 "zza") THEN
    mul 96 THEN BIGNUM_LDIGITIZE_TAC "zzb_" (rd 656 "s96") THEN mulres THEN
    X86_STEPS_TAC exec (97--100) THEN
    reread 656 "s100" (p521_dmc_bwl9 "zzb") THEN
    mul 101 THEN BIGNUM_LDIGITIZE_TAC "vv_" (rd 584 "s101") THEN mulres THEN
    BIGNUM_LDIGITIZE_TAC "y_" (rd 80 "s101") THEN
    X86_STEPS_TAC exec (102--128) THEN
    P521_RIP_REWRITE_TAC 128 [P521_DMUL_XOR9_EQ_0;
      ASSUME (mk_eq(p521_dmc_bwl9 "y",`y:num`))] THEN
    ASM_CASES_TAC vvy THENL
     [P521_RIP_REWRITE_TAC 128 [ASSUME vvy] THEN

      (*** Equal: the points coincide so double the accumulator ***)

      X86_STEPS_TAC exec (129--131) THEN
      reread 80 "s131" `y:num` THEN
      double 132 THEN
      BIGNUM_LDIGITIZE_TAC "dqx_" (rd 8 "s132") THEN
      BIGNUM_LDIGITIZE_TAC "dqy_" (rd 80 "s132") THEN
      BIGNUM_LDIGITIZE_TAC "dqz_" (rd 152 "s132") THEN
      X86_STEPS_TAC exec (133--134) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      prelude THEN eqtac THEN
      SUBGOAL_THEN `Q = (if neg then group_inv p521_group E else E)`
       (SUBST1_TAC o SYM) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o
        check (fun th -> is_forall (concl th) &&
                         length(fst(strip_forall(concl th))) = 1)) THEN
      ASM_REWRITE_TAC[];

      P521_RIP_REWRITE_TAC 128 [ASSUME (mk_neg vvy)] THEN

      (*** Not equal: the points are negatives, copy the zero sum ***)

      X86_STEPS_TAC exec (129--183) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      prelude THEN eqtac THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o
        check (fun th -> is_imp(concl th) && is_neg(lhand(concl th)))) THEN
      ASM_REWRITE_TAC[]];

    P521_RIP_REWRITE_TAC 86 [ASSUME (mk_neg az0)] THEN

    (*** Nonzero z: the points were distinct, copy the sum ***)

    X86_STEPS_TAC exec (87--141) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN prelude THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o concl)) THEN
    FIRST_ASSUM ACCEPT_TAC];;

let P521_DMC_ADDCHK_MEMSAFE_TAC exec b (mixadd,mul,double) =
  let rd = p521_dmc_stack_read b in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP P521_DMUL_IWORD_SIGNED_ODD) THEN
  SPEC_TAC(`(d:int) < &0`,`neg:bool`) THEN GEN_TAC THEN
  ABBREV_TAC `ent = word_add tab (word(144 * idx)):int64` THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC exec (1--7) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    SIMP_RULE[P521_DMUL_ADDCHK_OFFSET; ASSUME `idx < 32`] o
    check (can (term_match [] `read RDI s7 = a`) o concl)) THEN
  RULE_ASSUM_TAC
   (REWRITE_RULE[ASSUME `word_add tab (word (144 * idx)) = ent`]) THEN
  X86_STEPS_TAC exec (8--29) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    SIMP_RULE[P521_DMUL_ADDCHK_SIGN; ASSUME `idx < 32`] o
    check (can (term_match [] `read SF s29 <=> a`) o concl)) THEN
  X86_STEPS_TAC exec (30--75) THEN
  mixadd 76 THEN
  BIGNUM_LDIGITIZE_TAC "az_" (rd 368 "s76") THEN
  X86_STEPS_TAC exec (77--86) THEN
  P521_DMUL_BRANCH_TAC 86
   (X86_STEPS_TAC exec (87--141) THEN P521_DMUL_MS_FINAL_TAC)
   (X86_STEPS_TAC exec (87--90) THEN mul 91 THEN
    X86_STEPS_TAC exec (92--95) THEN mul 96 THEN
    X86_STEPS_TAC exec (97--100) THEN mul 101 THEN
    BIGNUM_LDIGITIZE_TAC "vv_" (rd 584 "s101") THEN
    BIGNUM_LDIGITIZE_TAC "y_" (rd 80 "s101") THEN
    X86_STEPS_TAC exec (102--128) THEN
    P521_DMUL_BRANCH_TAC 128
     (X86_STEPS_TAC exec (129--183) THEN P521_DMUL_MS_FINAL_TAC)
     (X86_STEPS_TAC exec (129--131) THEN double 132 THEN
      X86_STEPS_TAC exec (133--134) THEN P521_DMUL_MS_FINAL_TAC));;
