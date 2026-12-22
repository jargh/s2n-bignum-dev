(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Tactics and lemmas shared by the two x86 P-256 double scalar              *)
(* multiplication proofs p256_montjscalarmuldouble_VARIABLE_TIME{_alt,};     *)
(* what does not depend on the architecture is in                            *)
(* common/p256_scalarmuldouble.ml. This is the P-256 counterpart of          *)
(* x86/proofs/utils/p384_scalarmuldouble_common.ml, with P256_ (or p256_)    *)
(* in front of the names, so that the files load together.                  *)
(*                                                                           *)
(* The local point additions of these functions are the library code with   *)
(* every field multiplication and squaring done by a call of a local copy of *)
(* bignum_montmul_p256{_alt,} or bignum_montsqr_p256{_alt,}. Their proofs,   *)
(* on the blob of the local routines, use                                    *)
(*                                                                           *)
(*   P256_DMC_ACTIONS_TAC     the simulation of a list of p256_dmc_actions:  *)
(*                            plain steps, a call of the local mul or sqr,   *)
(*                            or a macro tactic for an inline field          *)
(*                            operation;                                     *)
(*   P256_DMC_SUB_P256_TAC    the macro tactic for the modular subtraction,  *)
(*                            the core tactic of the library point-operation *)
(*                            proofs as a function of a p256_dmc_routines    *)
(*                            record (the blob, its execution theorem and    *)
(*                            X86_MACRO_SIM_ABBREV_TAC on it);               *)
(*   P256_DMC_MS_ROUTINE_TAC  the memory safety of a local point operation.  *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "x86/proofs/consttime.ml";;
needs "common/p256_scalarmuldouble.ml";;

let DESUM_RULE' = cache DESUM_RULE and DECARRY_RULE' = cache DECARRY_RULE;;

(* ------------------------------------------------------------------------- *)
(* Accumulating steps. In the local routines the stack pointer is            *)
(* word_add stackpointer (word k), and ACCUMULATE_ARITH_TAC would take that  *)
(* sum for the result of a step that computes nothing (it picks the first    *)
(* arithmetic register fact), so these steps exclude RSP. The GEN forms take *)
(* a tactic to apply before each accumulation, as X86_GEN_ACCSTEPS_TAC does. *)
(* ------------------------------------------------------------------------- *)

let P256_DMC_ACCSTEP_TAC th aflag s =
  X86_SINGLE_STEP_TAC th s THEN
  (if aflag then TRY(ACCUMULATEX_ARITH_TAC [`RSP`] s THEN CLARIFY_TAC)
   else ALL_TAC);;

let P256_DMC_ACCSTEPS_TAC th anums snums =
  MAP_EVERY (fun n ->
    P256_DMC_ACCSTEP_TAC th (mem n anums) ("s"^string_of_int n))
            snums;;

let P256_DMC_GEN_ACCSTEP_TAC acc_preproc th aflag s =
  X86_SINGLE_STEP_TAC th s THEN
  (if aflag then
     acc_preproc THEN TRY(ACCUMULATEX_ARITH_TAC [`RSP`] s THEN CLARIFY_TAC)
   else ALL_TAC);;

let P256_DMC_GEN_ACCSTEPS_TAC acc_preproc th anums snums =
  MAP_EVERY (fun n ->
    let sn = "s"^string_of_int n in
    P256_DMC_GEN_ACCSTEP_TAC (acc_preproc sn) th (mem n anums) sn) snums;;

(* ------------------------------------------------------------------------- *)
(* The simulation of a local point operation as a list of actions: k plain   *)
(* steps, a call of the local mul or sqr whose output is named v (a stack    *)
(* temporary at offset off from the routine's stack pointer), or a macro     *)
(* tactic for an inline field operation with its arguments, output first.    *)
(* ------------------------------------------------------------------------- *)

type p256_dmc_action =
    Dmc256steps of int
  | Dmc256mul of string * int
  | Dmc256sqr of string * int
  | Dmc256macro of (int -> string list -> tactic) * string list;;

(* The number n of the current state sn, from its RIP assumption. *)

let p256_dmc_state_num (asl,w) =
  let fils = can (term_match [] `read RIP s = a`) o concl o snd in
  let rips = concl(snd(find fils asl)) in
  let sv = rand(lhand rips) in
  int_of_string(implode(tl(explode(fst(dest_var sv)))));;

(* Name the output of a call in state sn. After WORD_FORALL_OFFSET_TAC the   *)
(* routine's stack pointer is stackpointer + base, base being the stack used *)
(* by the field operations called, return address included (56 for          *)
(* bignum_montmul/montsqr_p256, 48 for bignum_montmul/montsqr_p256_alt).     *)

let P256_DMC_ABBREV_OUT_TAC base v off n (asl,w) =
  let addr = subst [mk_small_numeral(base + off),`k:num`]
               `word_add stackpointer (word k):int64` in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let rd = subst [addr,`a:int64`; sv,`s:x86state`]
             `read (memory :> bytes(a,8 * 4)) s` in
  let avoids = itlist (union o thm_frees o snd) asl (frees w) in
  let abv = mk_primed_var avoids (mk_var(v,`:num`)) in
  ABBREV_TAC(mk_eq(abv,rd)) (asl,w);;

let P256_DMC_ACTIONS_TAC exec base multac sqrtac =
  let act a (asl,w) =
    let n = p256_dmc_state_num (asl,w) in
    match a with
      Dmc256steps k -> X86_STEPS_TAC exec ((n+1)--(n+k)) (asl,w)
    | Dmc256macro(tac,args) -> tac 0 args (asl,w)
    | Dmc256mul(v,off) ->
        (multac (n+1) THEN P256_DMC_ABBREV_OUT_TAC base v off (n+1)) (asl,w)
    | Dmc256sqr(v,off) ->
        (sqrtac (n+1) THEN P256_DMC_ABBREV_OUT_TAC base v off (n+1)) (asl,w) in
  MAP_EVERY act;;

(* ------------------------------------------------------------------------- *)
(* The macro tactics for the inline field operations of the local point      *)
(* operations: the core tactics of the library point-operation proofs        *)
(* (x86/proofs/p256_montj{add,mixadd}{_alt,}.ml), stated for the blob of   *)
(* the local routines, whose bytes and length are written rmc and rlen in   *)
(* the templates. A p256_dmc_routines record holds the blob, its          *)
(* execution theorem and X86_MACRO_SIM_ABBREV_TAC applied to it, which       *)
(* decodes the blob, so that this is done once per proof.                    *)
(* ------------------------------------------------------------------------- *)

type p256_dmc_routines =
  {p256_dmc_mc: thm;
   p256_dmc_exec: thm * thm option array;
   p256_dmc_macro: int -> (string * term list) list -> term -> tactic ->
              int -> string list -> tactic};;

let mk_p256_dmc_routines mc =
  {p256_dmc_mc = mc; p256_dmc_exec = X86_MK_EXEC_RULE mc;
   p256_dmc_macro = X86_MACRO_SIM_ABBREV_TAC mc};;

let p256_dmc_template r tm =
  let c,l = dest_eq(concl r.p256_dmc_mc) in
  vsubst [c,`rmc:byte list`; mk_small_numeral(length(dest_list l)),`rlen:num`]
         tm;;

(* The modular subtraction of p256_montj{add,mixadd}{_alt,}: the core tactic *)
(* LOCAL_SUB_P256_TAC of x86/proofs/p256_montjmixadd.ml for the blob.        *)

let P256_DMC_SUB_P256_TAC r lvs =
  r.p256_dmc_macro 21 lvs (p256_dmc_template r
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = n
    ==>
    nonoverlapping (word pc,rlen) (word_add (read p3 t) (word n3),32)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) rmc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read RBP s = read RBP t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s =
              n)
             (\s. read RIP s = pcout /\
                  (m < p_256 /\ n < p_256
                   ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 4)) s) = (&m - &n) rem &p_256))
          (MAYCHANGE [RIP; RAX; RDX; RCX; R8; R9; R10; R11] ,,
           MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  P256_DMC_ACCSTEPS_TAC r.p256_dmc_exec (1--8) (1--8) THEN

  SUBGOAL_THEN `carry_s8 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  P256_DMC_ACCSTEPS_TAC r.p256_dmc_exec (14--21) (9--21) THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(LAND_CONV(RAND_CONV BIGNUM_EXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s21" THEN

  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ THEN
  EXISTS_TAC `--(&(bitval(m < n))):int` THEN REWRITE_TAC[INT_ABS_NUM] THEN
  REWRITE_TAC[INT_ARITH `m - n:int = --b * p + z <=> z = b * p + m - n`] THEN
  REWRITE_TAC[int_eq; int_le; int_lt] THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; int_sub_th] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC(REAL_ARITH
  `!t:real. p < t /\
            (&0 <= a /\ a < p) /\
            (&0 <= z /\ z < t) /\
            ((&0 <= z /\ z < t) /\ (&0 <= a /\ a < t) ==> z = a)
            ==> z = a /\ &0 <= z /\ z < p`) THEN
  EXISTS_TAC `(&2:real) pow 256` THEN

  CONJ_TAC THENL [REWRITE_TAC[p_256] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`m < p_256`; `n < p_256`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
    ASM_CASES_TAC `&m:real < &n` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[p_256] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; STRIP_TAC] THEN

  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[WORD_AND_MASK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_256] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the local point operations, which is all the main        *)
(* safety proofs need (the event trace of the whole function depends on the  *)
(* scalars). The routine is stepped to its return, each call of the local    *)
(* mul or sqr being simulated by the memory-safety form of its subroutine    *)
(* theorem; calls is a list of (blob offset, callee mc, its pointer          *)
(* arguments, theorem).                                                      *)
(* ------------------------------------------------------------------------- *)

let P256_DMC_MS_CALL_TAC r off subtmc args th =
  X86_SUBROUTINE_SIM_TAC (r.p256_dmc_mc,r.p256_dmc_exec,off,subtmc,th)
    ([`read events s`] @ args @
     [mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),mk_small_numeral off);
      `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]);;

let P256_DMC_MS_ROUTINE_TAC r calls frame =
  let entry off =
    mk_comb(`word:num->int64`,
      mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),mk_small_numeral off)) in
  let tacs = map (fun (off,subtmc,args,th) ->
    entry off,P256_DMC_MS_CALL_TAC r off subtmc args th) calls in
  let ripof (asl,w) =
    rand(concl(snd(find (fun (_,th) ->
      can (term_match [] `read RIP s = a`) (concl th)) asl))) in
  let rec run (asl,w) =
    let rip = ripof (asl,w) in
    if rip = `returnaddress:int64` then ALL_TAC (asl,w) else
    let n = p256_dmc_state_num (asl,w) in
    let tac = match filter (fun (r',_) -> r' = rip) tacs with
                (_,t)::_ -> t (n+1)
              | [] -> X86_STEPS_TAC r.p256_dmc_exec [n+1] in
    (tac THEN run) (asl,w) in
  REPEAT(W(fun (asl,w) ->
    if name_of(fst(dest_forall w)) = "stackpointer" then NO_TAC
    else GEN_TAC)) THEN
  WORD_FORALL_OFFSET_TAC frame THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst r.p256_dmc_exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0" THEN run THEN P256_DMUL_MS_FINAL_TAC;;

(* ========================================================================= *)
(* The local wNAF recoding and checked mixed addition subroutines, the same  *)
(* code in all four functions. Each proof states their theorems for its own  *)
(* code, stack frame and representation, and proves them with the tactics    *)
(* below.                                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The recoding subroutine.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The register values set up before the loop, for 2 <= w <= 8. *)

let P256_DMUL_RECODE_INIT = prove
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

let P256_DMUL_RECODE_BIT = prove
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
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[P256_DMUL_ODD_BIGDIGIT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV);;

(* The next window and the current digit, as computed by the loop body. *)

let P256_DMUL_RECODE_WIN = prove
 (`!w k i.
        2 <= w /\ w <= 8 /\ i < 257
        ==> word_add
             (if bit 0 (word_ushr (word (p256_wnaf_win w k i):int64) 0)
              then word_and (word (p256_wnaf_win w k i)) (word (2 EXP (w - 1)))
              else word_ushr (word (p256_wnaf_win w k i)) 1)
             (word_and
               (word_neg
                (word_zx (word_and
                  (word_zx (word_ushr
                             (word (bigdigit k ((i + w) DIV 64)):int64)
                             (val (word ((i + w) MOD 256):byte) MOD 64)):int32)
                  (word 1)):int64))
               (word (2 EXP (w - 1)))) =
            word (p256_wnaf_win w k (i + 1)):int64`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[P256_DMUL_RECODE_BIT; WORD_AND_MASK; WORD_USHR_ZERO;
              BIT_LSB_WORD] THEN
  REWRITE_TAC[GSYM ADD1; p256_wnaf_win; GSYM BITVAL_ODD] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] P256_WNAF_WIN_BOUND) THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] P256_WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ODD(p256_wnaf_win w k i)` THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THENL
   [ASM_SIMP_TAC[P256_DMUL_WORD_AND_POW2_WIN; ARITH_RULE `2 <= w ==> 1 <= w`;
                 ARITH_RULE `w <= 8 ==> w <= 64`];
    SUBGOAL_THEN `p256_wnaf_win w k i < 2 EXP 64` ASSUME_TAC THENL
     [TRANS_TAC LET_TRANS `2 EXP w` THEN ASM_REWRITE_TAC[LT_EXP] THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[P256_DMUL_WORD_USHR_WORD_SMALL; EXP_1]]] THEN
  ASM_CASES_TAC `ODD(k DIV 2 EXP (i + w))` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] THEN
  REWRITE_TAC[WORD_ADD]);;

let P256_DMUL_RECODE_DIGIT = prove
 (`!w k i.
        2 <= w /\ w <= 8
        ==> (if ~bit 0 (word_ushr (word (p256_wnaf_win w k i):int64) 0)
             then word 0
             else word_add
                   (word_neg
                     (word_add
                       (word_and (word (p256_wnaf_win w k i))
                                 (word (2 EXP (w - 1))))
                       (word (val (word_and (word (p256_wnaf_win w k i))
                                            (word (2 EXP (w - 1))):int64)))))
                   (word (p256_wnaf_win w k i))) =
            iword(p256_wnaf_digit w k i):int64`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_USHR_ZERO; BIT_LSB_WORD; p256_wnaf_digit] THEN
  ASM_CASES_TAC `ODD(p256_wnaf_win w k i)` THEN
  ASM_REWRITE_TAC[GSYM WORD_IWORD] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] P256_WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[P256_DMUL_WORD_AND_POW2_WIN; ARITH_RULE `2 <= w ==> 1 <= w`;
               ARITH_RULE `w <= 8 ==> w <= 64`] THEN
  REWRITE_TAC[WORD_VAL] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[GSYM WORD_ADD; GSYM MULT_2; GSYM(CONJUNCT2 EXP)] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= w ==> SUC(w - 1) = w`] THEN
    REWRITE_TAC[WORD_RULE `word_add (word_neg x) y = word_sub y x`] THEN
    REWRITE_TAC[INT_OF_NUM_POW; IWORD_INT_SUB; GSYM WORD_IWORD];
    REWRITE_TAC[WORD_ADD_0; WORD_NEG_0; GSYM WORD_IWORD]]);;

(* The proof of P256_DMUL_LOCAL_RECODE_MEMSAFE, for the subroutine at
   pc + entry of the code with execution theorem exec. *)

let P256_DMC_RECODE_MEMSAFE_TAC exec entry =
  let pcplus n = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral n) in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_WHILE_PUP_TAC `257` (pcplus(entry + 0x28)) (pcplus(entry + 0x6f))
   `\i s. (read RDI s = out /\ read RSI s = sc /\ read R8 s = word w /\
           read R9 s = word 0 /\ read R10 s = word(2 EXP (w - 1)) /\
           read RAX s = word(p256_wnaf_win w k i) /\ read R11 s = word i /\
           read RSP s = stackpointer /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           read (memory :> bytes(sc,40)) s = k /\
           read (memory :> bytes(out,i)) s = p256_wnaf_bytes w k i /\
           (exists ea. read events s = APPEND ea e /\
                       memaccess_inbounds ea [sc,40; out,257; stackpointer,8]
                                             [out,257])) /\
          (read ZF s <=> i = 257)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `read (memory :> bytes64 sc) s0 = word(bigdigit k 0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      REWRITE_TAC[ARITH_RULE `40 = 8 * 5`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
      REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0; WORD_VAL];
      ALL_TAC] THEN
    X86_STEPS_TAC exec (1--12) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN
    P256_DMUL_MEMSAFE_CONJ_TAC THEN
    MP_TAC(SPEC `w:num` P256_DMUL_RECODE_INIT) THEN
    ASM_REWRITE_TAC[ARITH_RULE `w < 9 <=> w <= 8`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[WORD_AND_MASK_WORD; p256_wnaf_win; VAL_WORD_BIGDIGIT] THEN
    REWRITE_TAC[p256_wnaf_bytes; bigdigit; MULT_CLAUSES; EXP; DIV_1] THEN
    ASM_SIMP_TAC[MOD_MOD_EXP_MIN; ARITH_RULE `w <= 8 ==> MIN 64 w = w`];

    (*** Loop body ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    VAL_INT64_TAC `i:num` THEN VAL_INT64_TAC `w:num` THEN
    REWRITE_TAC[P256_DMUL_READ_MEMORY_BYTES_STEP] THEN
    ENSURES_INIT_TAC "s0" THEN P256_DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC exec (1--12) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN
    SUBGOAL_THEN `read RDX s12:int64 = word((i + w) DIV 64)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
      ASM_SIMP_TAC[P256_DMUL_WORD_USHR_WORD_SMALL;
                   ARITH_RULE `i < 257 /\ w <= 8 ==> i + w < 2 EXP 64`] THEN
      CONV_TAC NUM_REDUCE_CONV;
      FIRST_X_ASSUM(K ALL_TAC o check
       (can (term_match [] `read RDX s12 = a`) o concl)) THEN
      DISCH_TAC] THEN
    SUBGOAL_THEN `val(word((i + w) DIV 64):int64) = (i + w) DIV 64`
    ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 257` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(i + w) DIV 64 < 5` ASSUME_TAC THENL
     [UNDISCH_TAC `i < 257` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes64 (word_add sc (word(8 * ((i + w) DIV 64))))) s12 =
      word(bigdigit k ((i + w) DIV 64))`
    ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      REWRITE_TAC[ARITH_RULE `40 = 8 * 5`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
      REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < 257 /\ w <= 8 ==> (i + w) DIV 64 < 5`] THEN
      REWRITE_TAC[WORD_VAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `read RCX s12:int64 = word(i + w)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM WORD_ADD];
      FIRST_X_ASSUM(K ALL_TAC o check
       (can (term_match [] `read RCX s12 = a`) o concl)) THEN
      DISCH_TAC] THEN
    SUBGOAL_THEN `val(word(i + w):int64) = i + w` ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 257` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    X86_STEPS_TAC exec (13--20) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    P256_DMUL_MEMSAFE_CONJ_TAC THEN
    ASM_SIMP_TAC[P256_DMUL_RECODE_WIN; P256_DMUL_RECODE_DIGIT;
                 P256_DMUL_ZF_257] THEN
    REWRITE_TAC[GSYM WORD_ADD; GSYM ADD1; p256_wnaf_bytes] THEN
    REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8; DIMINDEX_32;
                DIMINDEX_64; MOD_MOD_EXP_MIN; MOD_MOD_REFL] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL];

    (*** Back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LT_IMP_NE] THEN
    ENSURES_INIT_TAC "s0" THEN P256_DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC exec [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    P256_DMUL_MEMSAFE_CONJ_TAC;

    (*** Exit and return ***)

    REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN P256_DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC exec (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    P256_DMUL_MEMSAFE_CONJ_TAC];;

(* The plain correctness P256_DMUL_LOCAL_RECODE_CORRECT from the theorem
   th of P256_DMUL_LOCAL_RECODE_MEMSAFE, whose variables are those of the
   goal and then the initial event trace. *)

let P256_DMC_RECODE_CORRECT_TAC th (asl,w) =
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

let P256_DMUL_ADDCHK_SIGN = prove
 (`!neg idx.
        idx < 64
        ==> (ival(if neg then word_neg (word (2 * idx + 1))
                  else word (2 * idx + 1):int64) < &0 <=> neg)`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  BOOL_CASES_TAC `neg:bool` THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC INT_REDUCE_CONV);;

(* The table entry offset 64 * (|d| >> 1) as computed by mov; neg; cmovs;
   shr 1; shl 6. *)

let P256_DMUL_ADDCHK_OFFSET =
  CONV_RULE(TOP_DEPTH_CONV let_CONV) (prove
   (`!neg idx.
        idx < 64
        ==> let d = if neg then word_neg(word(2 * idx + 1))
                    else word(2 * idx + 1):int64 in
            let a = word_ushr (if ival(word_neg d) < &0 then d
                               else word_neg d) 1 in
            word_shl a 6 = word(64 * idx)`,
    GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
    BOOL_CASES_TAC `neg:bool` THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV)));;

(* The zero test by an OR chain (mov rax,[a]; or rax,[a+8]; ...). *)

let P256_DMUL_OR4_EQ_0 = prove
 (`!a b c d:int64.
     val(word_or (word_or (word_or a b) c) d) = 0 <=>
     bignum_of_wordlist [a;b;c;d] = 0`,
  REWRITE_TAC[VAL_EQ_0; WORD_OR_EQ_0; BIGNUM_OF_WORDLIST_EQ_0; ALL] THEN
  CONV_TAC TAUT);;

(* Rewrite the (conditional) RIP of state s_n. *)

let P256_RIP_REWRITE_TAC n ths =
  let s = mk_var("s"^string_of_int n,`:x86state`) in
  let pat = vsubst [s,`s:x86state`] `read RIP s = a` in
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE ths o
    check (can (term_match [] pat) o concl));;

(* Case split on the condition of a conditional RIP at state n. *)

let P256_DMUL_BRANCH_TAC n (tac1:tactic) (tac2:tactic) =
  let s = mk_var("s"^string_of_int n,`:x86state`) in
  let pat = vsubst [s,`s:x86state`] `read RIP s = a` in
  FIRST_ASSUM(fun th ->
    let tm = concl th in
    if can (term_match [] pat) tm && is_cond (rand tm) then
      let c,_ = dest_cond(rand tm) in
      ASM_CASES_TAC c THENL
       [P256_RIP_REWRITE_TAC n [ASSUME c] THEN tac1;
        P256_RIP_REWRITE_TAC n [ASSUME (mk_neg c)] THEN tac2]
    else NO_TAC);;

(* The proofs of P256_DMUL_LOCAL_ADDCHK_CORRECT and                          *)
(* P256_DMUL_LOCAL_ADDCHK_MEMSAFE take the execution theorem exec of the     *)
(* code and the offset b of RSP at the call from the stack pointer of the    *)
(* main theorem (the return address is at b, the accumulator at b + 8 and    *)
(* the temporaries above it, up to b + 328), and the simulation tactics of   *)
(* the local mixed addition, multiplication and doubling. The correctness    *)
(* proof also takes the representation rep (p256_dmul_mont_representation),  *)
(* whose tactics start the proof of the postcondition at the end of each     *)
(* branch, add the comparison of the y coordinates and put the result of a   *)
(* multiplication in the form that the comparison expects.                   *)

let p256_dmc_stack_read b n s =
  vsubst [mk_small_numeral(b + n),`n:num`; mk_var(s,`:x86state`),`s:x86state`]
   `read (memory :> bytes (word_add stackpointer (word n),8 * 4)) s`;;

let P256_DMC_ADDCHK_CORRECT_TAC exec b rep (mixadd,mul,double) =
  let prelude = rep.p256_dmr_addchk_prelude_tac
  and eqtac = rep.p256_dmr_addchk_eq_tac
  and mulres = rep.p256_dmr_mul_step_tac in
  let rd = p256_dmc_stack_read b in
  let reread n s v =
    SUBGOAL_THEN (mk_eq(rd n s,v)) ASSUME_TAC THENL
     [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
      ALL_TAC] in

  (*** Initial normalization ***)

  REWRITE_TAC[NONOVERLAPPING_CLAUSES; bignum_triple_from_memory; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP P256_DMUL_IWORD_SIGNED_ODD) THEN
  SPEC_TAC(`(d:int) < &0`,`neg:bool`) THEN GEN_TAC THEN
  REWRITE_TAC[WORD_RULE
   `word_add tab (word(64 * idx + 32)):int64 =
    word_add (word_add tab (word(64 * idx))) (word 32)`] THEN
  ABBREV_TAC `ent = word_add tab (word(64 * idx)):int64` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN

  (*** Pointer computation, copy of x, conditional negation of y ***)

  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "tx_" `read (memory :> bytes (ent,8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "ty_"
   `read (memory :> bytes (word_add ent (word 32),8 * 4)) s0` THEN
  X86_STEPS_TAC exec (1--6) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    SIMP_RULE[P256_DMUL_ADDCHK_OFFSET; ASSUME `idx < 64`] o
    check (can (term_match [] `read RDI s6 = a`) o concl)) THEN
  RULE_ASSUM_TAC
   (REWRITE_RULE[ASSUME `word_add tab (word (64 * idx)) = ent`]) THEN
  X86_STEPS_TAC exec (7--14) THEN
  X86_ACCSTEPS_TAC exec [16;18;20;22] (15--22) THEN
  X86_STEPS_TAC exec (23--23) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    SIMP_RULE[P256_DMUL_ADDCHK_SIGN; ASSUME `idx < 64`] o
    check (can (term_match [] `read SF s23 <=> a`) o concl)) THEN
  X86_STEPS_TAC exec (24--35) THEN

  (*** The mixed addition and the test of its z coordinate ***)

  ABBREV_TAC `tyy = bignum_of_wordlist
   [if ~neg then ty_0 else sum_s16; if ~neg then ty_1 else sum_s18;
    if ~neg then ty_2 else sum_s20; if ~neg then ty_3 else sum_s22]` THEN
  SUBGOAL_THEN
   (mk_conj(mk_eq(rd 200 "s35",`tx:num`),mk_eq(rd 232 "s35",`tyy:num`)))
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  mixadd 36 THEN
  BIGNUM_LDIGITIZE_TAC "ax_" (rd 104 "s36") THEN
  BIGNUM_LDIGITIZE_TAC "ay_" (rd 136 "s36") THEN
  BIGNUM_LDIGITIZE_TAC "az_" (rd 168 "s36") THEN
  X86_STEPS_TAC exec (37--41) THEN

  (*** Characterize the conditionally negated y coordinate ***)

  SUBGOAL_THEN `ty < p_256 ==> tyy = (if neg then p_256 - ty else ty)`
  ASSUME_TAC THENL
   [P256_DMUL_EXPAND_WL_TAC `tyy:num` THEN
    P256_DMUL_EXPAND_WL_TAC `ty:num` THEN
    DISCH_TAC THEN BOOL_CASES_TAC `neg:bool` THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CONG_IMP_EQ THEN
    EXISTS_TAC `2 EXP 256` THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[p_256] THEN ARITH_TAC;
      BOUNDER_TAC[];
      ALL_TAC] THEN
    SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB; LT_IMP_LE; ASSUME
      `bignum_of_wordlist [ty_0; ty_1; ty_2; ty_3] < p_256`] THEN
    REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
    REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_POW_EQ_0] THEN
    REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN
    REWRITE_TAC[bignum_of_wordlist; p_256; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ALL_TAC] THEN

  (*** Case split on the z coordinate of the sum ***)

  P256_RIP_REWRITE_TAC 41 [P256_DMUL_OR4_EQ_0] THEN
  ASM_CASES_TAC
   `bignum_of_wordlist [az_0; az_1; az_2; az_3] = 0` THENL
   [P256_RIP_REWRITE_TAC 41 [ASSUME
     `bignum_of_wordlist [az_0; az_1; az_2; az_3] = 0`] THEN

    (*** Zero z: compute y' * z^3 and compare it with y ***)

    X86_STEPS_TAC exec (42--45) THEN
    mul 46 THEN BIGNUM_LDIGITIZE_TAC "zza_" (rd 264 "s46") THEN mulres THEN
    X86_STEPS_TAC exec (47--50) THEN
    reread 264 "s50" `bignum_of_wordlist [zza_0; zza_1; zza_2; zza_3]` THEN
    mul 51 THEN BIGNUM_LDIGITIZE_TAC "zzb_" (rd 296 "s51") THEN mulres THEN
    X86_STEPS_TAC exec (52--55) THEN
    reread 296 "s55" `bignum_of_wordlist [zzb_0; zzb_1; zzb_2; zzb_3]` THEN
    mul 56 THEN BIGNUM_LDIGITIZE_TAC "vv_" (rd 264 "s56") THEN mulres THEN
    BIGNUM_LDIGITIZE_TAC "y_" (rd 40 "s56") THEN
    X86_STEPS_TAC exec (57--68) THEN
    P256_RIP_REWRITE_TAC 68 [P256_DMUL_XOR4_EQ_0;
      ASSUME `bignum_of_wordlist [y_0; y_1; y_2; y_3] = y`] THEN
    ASM_CASES_TAC `bignum_of_wordlist [vv_0; vv_1; vv_2; vv_3] = y` THENL
     [P256_RIP_REWRITE_TAC 68 [ASSUME
       `bignum_of_wordlist [vv_0; vv_1; vv_2; vv_3] = y`] THEN

      (*** Equal: the points coincide so double the accumulator ***)

      X86_STEPS_TAC exec (69--71) THEN
      reread 40 "s71" `y:num` THEN
      double 72 THEN
      BIGNUM_LDIGITIZE_TAC "dqx_" (rd 8 "s72") THEN
      BIGNUM_LDIGITIZE_TAC "dqy_" (rd 40 "s72") THEN
      BIGNUM_LDIGITIZE_TAC "dqz_" (rd 72 "s72") THEN
      X86_STEPS_TAC exec (73--74) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      prelude THEN eqtac THEN
      SUBGOAL_THEN `Q = (if neg then group_inv p256_group E else E)`
       (SUBST1_TAC o SYM) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o
        check (fun th -> is_forall (concl th) &&
                         length(fst(strip_forall(concl th))) = 1)) THEN
      ASM_REWRITE_TAC[];

      P256_RIP_REWRITE_TAC 68 [ASSUME
       `~(bignum_of_wordlist [vv_0; vv_1; vv_2; vv_3] = y)`] THEN

      (*** Not equal: the points are negatives, copy the zero sum ***)

      X86_STEPS_TAC exec (69--93) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      prelude THEN eqtac THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o
        check (fun th -> is_imp(concl th) && is_neg(lhand(concl th)))) THEN
      ASM_REWRITE_TAC[]];

    P256_RIP_REWRITE_TAC 41 [ASSUME
     `~(bignum_of_wordlist [az_0; az_1; az_2; az_3] = 0)`] THEN

    (*** Nonzero z: the points were distinct, copy the sum ***)

    X86_STEPS_TAC exec (42--66) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN prelude THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o concl)) THEN
    FIRST_ASSUM ACCEPT_TAC];;

let P256_DMC_ADDCHK_MEMSAFE_TAC exec b (mixadd,mul,double) =
  let rd = p256_dmc_stack_read b in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP P256_DMUL_IWORD_SIGNED_ODD) THEN
  SPEC_TAC(`(d:int) < &0`,`neg:bool`) THEN GEN_TAC THEN
  ABBREV_TAC `ent = word_add tab (word(64 * idx)):int64` THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC exec (1--6) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    SIMP_RULE[P256_DMUL_ADDCHK_OFFSET; ASSUME `idx < 64`] o
    check (can (term_match [] `read RDI s6 = a`) o concl)) THEN
  RULE_ASSUM_TAC
   (REWRITE_RULE[ASSUME `word_add tab (word (64 * idx)) = ent`]) THEN
  X86_STEPS_TAC exec (7--23) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    SIMP_RULE[P256_DMUL_ADDCHK_SIGN; ASSUME `idx < 64`] o
    check (can (term_match [] `read SF s23 <=> a`) o concl)) THEN
  X86_STEPS_TAC exec (24--35) THEN
  mixadd 36 THEN
  BIGNUM_LDIGITIZE_TAC "az_" (rd 168 "s36") THEN
  X86_STEPS_TAC exec (37--41) THEN
  P256_DMUL_BRANCH_TAC 41
   (X86_STEPS_TAC exec (42--66) THEN P256_DMUL_MS_FINAL_TAC)
   (X86_STEPS_TAC exec (42--45) THEN mul 46 THEN
    X86_STEPS_TAC exec (47--50) THEN mul 51 THEN
    X86_STEPS_TAC exec (52--55) THEN mul 56 THEN
    BIGNUM_LDIGITIZE_TAC "vv_" (rd 264 "s56") THEN
    BIGNUM_LDIGITIZE_TAC "y_" (rd 40 "s56") THEN
    X86_STEPS_TAC exec (57--68) THEN
    P256_DMUL_BRANCH_TAC 68
     (X86_STEPS_TAC exec (69--93) THEN P256_DMUL_MS_FINAL_TAC)
     (X86_STEPS_TAC exec (69--71) THEN double 72 THEN
      X86_STEPS_TAC exec (73--74) THEN P256_DMUL_MS_FINAL_TAC));;
