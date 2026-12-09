(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Lemmas of the proof of the tail I of s2n_pg_tails_spec.ml: the            *)
(* derivation of the pure facts of the tail H from the antecedent of the     *)
(* statement of the function (S2N_PGG_H_PURE), with the lemmas about         *)
(* apartness of the regions that the function reads (the live blocks of the  *)
(* allocator, the regions of the read set, the static data of the image,     *)
(* the sub-windows of the stack) and about the contents of the connection    *)
(* after the extensions (the bytes that the callbacks keep).                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* Apartness lemmas, the read set, the static structures.                    *)
(* ------------------------------------------------------------------------- *)


let S2N_PGG_ALL_LOS = prove(`!P (f:num->A) n. ALL P (list_of_seq f n) <=> (!i.
  i < n ==> P (f i))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[list_of_seq; ALL; LT];
    REWRITE_TAC[list_of_seq; ALL_APPEND; ALL; LT] THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
       FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN CONJ_TAC THENL [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; FIRST_X_ASSUM(MP_TAC
        o SPEC `n:num`) THEN REWRITE_TAC[]]]]);;
let S2N_PGG_MEM_LOS = prove
 (`!(f:num->A) n i. i < n ==> MEM (f i) (list_of_seq f n)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LT];
    X_GEN_TAC `i:num` THEN REWRITE_TAC[LT; list_of_seq; MEM_APPEND; MEM] THEN
    STRIP_TAC THENL
     [ASM_REWRITE_TAC[];
      DISJ1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;
let S2N_PGG_EX_MEM = prove
 (`!(P:A->bool) l. EX P l <=> (?x. MEM x l /\ P x)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[EX; MEM] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let S2N_PGG_LIVE_APART = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s p n X.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h) /\ ALL (nonoverlapping X) regions
     ==> nonoverlapping (p,n) X`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun am -> ASSUME_TAC(CONJUNCT1 am))
                              STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h:H`; `s:armstate`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(p:int64,n:num)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let th' = CONV_RULE(DEPTH_CONV GEN_BETA_CONV) th in
    ASSUME_TAC(CONJUNCT2(CONJUNCT2 th'))) THEN
  MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[]);;

let S2N_PGG_NOV_SYM = prove
 (`!(x:int64#num) y. nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM; NONOVERLAPPING_SYM]);;

let S2N_PGG_FOREIGN_APART = prove
 (`!pc blocks sec r X regions align (heap_repr:H->armstate->bool) live alloc
    free h s.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ (!b. MEM b blocks ==> MEM b (live h)) /\
     S2N_CHV2_FOREIGN pc blocks sec r /\
     ALL (nonoverlapping X)
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size] /\
     ALL (nonoverlapping X) regions
     ==> nonoverlapping r X`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CHV2_FOREIGN] THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`r:int64#num`; `X:int64#num`;
      `[word 0,4096; word pc,libs2n_size;
        word(pc + libs2n_data),libs2n_data_size]:(int64#num)list`]
      EX_CONTAINED_NONOVERLAPPING) THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `EX (contained (r:int64#num)) (blocks:(int64#num)list)` THEN
    REWRITE_TAC[S2N_PGG_EX_MEM] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:int64#num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `nonoverlapping (b:int64#num) X` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
        `FST(b:int64#num)`; `SND(b:int64#num)`; `X:int64#num`]
        S2N_PGG_LIVE_APART) THEN
      REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `b:int64#num` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `nonoverlapping (b:int64#num) (X:int64#num)`
      then ACCEPT_TAC(ONCE_REWRITE_RULE[S2N_PGG_NOV_SYM] th)
      else NO_TAC)]);;

let S2N_PGG_FOREIGN_SEC = prove
 (`!pc blocks sec r.
     S2N_CHV2_FOREIGN pc blocks sec r /\
     ALL (nonoverlapping (sec,8))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size]
     ==> nonoverlapping r (sec,8)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CHV2_FOREIGN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:int64#num`; `(sec:int64,8)`;
      `[word 0,4096; word pc,libs2n_size;
        word(pc + libs2n_data),libs2n_data_size]:(int64#num)list`]
      EX_CONTAINED_NONOVERLAPPING) THEN ASM_REWRITE_TAC[]);;

let pgg_has_cond c = can (find_term is_cond) c;;
let pgg_mentions v c = can (find_term (fun u -> u = v)) c;;
let PGG_USE2 vs ex = FIRST_X_ASSUM(fun th -> let c = concl th in
   if pgg_has_cond c && forall (fun v -> pgg_mentions v c) vs && not (exists
     (fun v -> pgg_mentions v c) ex) then MP_TAC th else NO_TAC);;
let PGG_USE vs = PGG_USE2 vs [];;
let PGG_SEL pred = FIRST_X_ASSUM(fun th -> if pred (concl th) then MP_TAC th
  else NO_TAC);;
let S2N_PGG_RS_APART_STMT =
 `!(pc:num) (blocks:(int64#num)list) (sec:int64) (override:int64)
   (cpolicy:int64)
   (pol:int64) (a_prefs:int64) (a_count:num) (a_sarr:int64) (a_sch:num->int64)
   (a_curve:num->int64) (dc:num->int64) (a_ch:num->int64) (a_hd:num->int64)
   (psk:int64) (ocs:int64) (mp:(int64#num)list) (gp:int64) (cnt:byte)
   (ids:int64) (X:int64#num).
    ALL (S2N_CHV2_FOREIGN pc blocks sec)
     (S2N_CHV2_READSET override cpolicy pol a_prefs a_count a_sarr a_sch
       a_curve dc a_ch a_hd psk ocs mp gp cnt ids) /\
    (!r. S2N_CHV2_FOREIGN pc blocks sec r ==> nonoverlapping r X)
    ==> ALL (\r. nonoverlapping r X) mp /\
        (~(pol = word 0) ==> nonoverlapping (pol,72) X) /\
        (~(psk = word 0) ==> nonoverlapping (word_add psk (word 56),4) X) /\
        nonoverlapping (word_add ocs (word 24),2) X /\
        (~(gp = word 0) ==> nonoverlapping (gp,16) X /\
                            nonoverlapping (ids,2 * val cnt) X) /\
        (~(override = word 0 /\ cpolicy = word 0) /\ ~(a_prefs = word 0)
         ==> nonoverlapping (a_prefs,16) X /\
             nonoverlapping (a_sarr,8 * a_count) X /\
             (!i. i < a_count /\ ~(a_sch i = word 0)
                  ==> nonoverlapping (a_sch i,56) X /\
                      nonoverlapping (word_add (a_curve i) (word 4),4) X)) /\
        (!t. t < 4 /\ ~(dc t = word 0) ==> nonoverlapping (dc t,16) X) /\
        (!t. t < 4 /\ ~(dc t = word 0) /\ ~(a_ch t = word 0)
             ==> nonoverlapping (word_add (a_ch t) (word 8),8) X) /\
        (!t. t < 4 /\ ~(dc t = word 0) /\ ~(a_ch t = word 0) /\
             ~(a_hd t = word 0)
             ==> nonoverlapping (a_hd t,68) X)`;;
let S2N_PGG_RS_APART = prove(S2N_PGG_RS_APART_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\r. nonoverlapping r (X:int64#num)) (S2N_CHV2_READSET
    override cpolicy pol a_prefs a_count a_sarr a_sch a_curve dc a_ch a_hd psk
    ocs mp gp cnt ids)` MP_TAC THENL
   [MATCH_MP_TAC ALL_IMP THEN EXISTS_TAC `S2N_CHV2_FOREIGN pc blocks sec` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `r:int64#num` THEN STRIP_TAC THEN BETA_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  REWRITE_TAC[S2N_CHV2_READSET; ALL_APPEND; ALL; S2N_PGG_ALL_LOS; S2N_CHV2_BLK]
    THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN PGG_USE [`pol:int64`] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN PGG_USE [`psk:int64`] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN CONJ_TAC THENL
     [PGG_USE2 [`gp:int64`] [`ids:int64`] THEN ASM_REWRITE_TAC[];
      PGG_USE [`ids:int64`] THEN ASM_REWRITE_TAC[]];
    STRIP_TAC THEN PGG_USE [`a_prefs:int64`] THEN
    ASM_REWRITE_TAC[ALL; ALL_APPEND; S2N_PGG_ALL_LOS] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN CONJ_TAC THENL
     [PGG_SEL (fun c -> is_forall c && pgg_mentions `a_sch:num->int64` c && not
       (pgg_mentions `a_curve:num->int64` c)) THEN
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[];
      PGG_SEL (fun c -> is_forall c && pgg_mentions `a_curve:num->int64` c)
        THEN
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    PGG_SEL (fun c -> is_forall c && pgg_mentions `dc:num->int64` c && not
      (pgg_mentions `a_ch:num->int64` c)) THEN
    DISCH_THEN(MP_TAC o SPEC `t:num`) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    PGG_SEL (fun c -> is_forall c && pgg_mentions `a_ch:num->int64` c && not
      (pgg_mentions `a_hd:num->int64` c)) THEN
    DISCH_THEN(MP_TAC o SPEC `t:num`) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    PGG_SEL (fun c -> is_forall c && pgg_mentions `a_hd:num->int64` c) THEN
    DISCH_THEN(MP_TAC o SPEC `t:num`) THEN ASM_REWRITE_TAC[]]);;

let S2N_PGG_STATIC_APART = prove
 (`!pc r (X:int64#num).
     S2N_CHV2_STATIC pc r /\
     ALL (nonoverlapping X) [word pc,libs2n_size;
                             word(pc + libs2n_data),libs2n_data_size]
     ==> nonoverlapping r X`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CHV2_STATIC] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:int64#num`; `X:int64#num`;
    `[word pc,libs2n_size; word(pc +
      libs2n_data),libs2n_data_size]:(int64#num)list`]
    EX_CONTAINED_NONOVERLAPPING) THEN ASM_REWRITE_TAC[]);;

let S2N_PGG_COMPAT = prove
 (`!(ex:byte) (wc:byte) (em:int64) (wm:int64) (dc:int64).
     (em = word 0 \/ em = dc) /\ (wm = word 0 \/ wm = dc)
     ==> s2n_compatible_cert_gcc13_O2 ex wc em wm dc = word 0 \/
         s2n_compatible_cert_gcc13_O2 ex wc em wm dc = dc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_compatible_cert_gcc13_O2] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `ex:byte = word 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `wc:byte = word 0` THEN ASM_REWRITE_TAC[]);;

let S2N_PGG_ALL_SYM = prove
 (`!(l:(int64#num)list) (X:int64#num).
     ALL (\r. nonoverlapping r X) l ==> ALL (nonoverlapping X) l`,
  GEN_TAC THEN GEN_TAC THEN SPEC_TAC(`l:(int64#num)list`,`l:(int64#num)list`)
    THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ALL];
    REWRITE_TAC[ALL] THEN STRIP_TAC THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[S2N_PGG_NOV_SYM] THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let S2N_PGG_NZ = prove
 (`!(a:int64) m (k:num). nonoverlapping (a,m) (word 0,k) /\ 0 < m /\ 0 < k
     ==> ~(a = word 0)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl
    th) && (let (h,_) = strip_comb(concl th) in is_const h && fst(dest_const h)
    = "nonoverlapping"))) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[nonoverlapping_modulo; VAL_WORD_0; DE_MORGAN_THM; NOT_EXISTS_THM]
    THEN
  DISCH_THEN(MP_TAC o SPECL [`0`; `0`]) THEN
  REWRITE_TAC[VAL_WORD_0; ADD_CLAUSES; CONG_REFL] THEN ASM_ARITH_TAC);;

let S2N_PGG_EFF_NORM = prove
 (`!(av:byte). ~(av = word 30)
     ==> (!cs csv i. s2n_sca_eff_gcc13_O2 av cs csv i = (cs:num->int64) i) /\
         (!csv svv i. s2n_sca_effv_gcc13_O2 av csv svv i = (csv:num->num) i)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_sca_eff_gcc13_O2; s2n_sca_effv_gcc13_O2] THEN
  ASM_REWRITE_TAC[]);;
let S2N_PGG_NE30 = prove
 (`!(av:byte). val av = 34 ==> ~(av = word 30)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `val(word 30:byte) = 34` THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;
let S2N_PGG_NE30_0 = prove
 (`~((word 0:byte) = word 30)`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8] THEN CONV_TAC
    NUM_REDUCE_CONV);;
let S2N_PGG_VAL34 = prove
 (`!(av:byte). val av = 34 ==> 33 < val av`,
  GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_PGG_VACT = prove
 (`!(av:byte) (vmin:byte) (vact:byte).
     val av = 34 /\ vact = (if val av <= 33 then vmin else av)
     ==> vact = av`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val (av:byte) <= 33)` (fun th -> ASM_REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Numbers as the bytes of memory: the contents of the connection.           *)
(* ------------------------------------------------------------------------- *)


let S2N_PGG_LOW = prove
 (`!P Q N j m. P < 2 EXP N /\ j + m <= N
     ==> ((P + 2 EXP N * Q) DIV 2 EXP j) MOD 2 EXP m = (P DIV 2 EXP j) MOD 2
       EXP m`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[DIV_MOD; GSYM EXP_ADD] THEN
  SUBGOAL_THEN `(P + 2 EXP N * Q) MOD 2 EXP (j + m) = P MOD 2 EXP (j + m)`
    SUBST1_TAC THENL
   [SUBGOAL_THEN `2 EXP N = 2 EXP (j+m) * 2 EXP (N - (j+m))` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC]
       THEN
    REWRITE_TAC[GSYM MULT_ASSOC; MOD_MULT_ADD];
    REFL_TAC]);;

let S2N_PGG_HIGH = prove
 (`!P Q N j m. P < 2 EXP N /\ N <= j
     ==> ((P + 2 EXP N * Q) DIV 2 EXP j) MOD 2 EXP m = (Q DIV 2 EXP (j - N))
       MOD 2 EXP m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP j = 2 EXP N * 2 EXP (j - N)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC]
     THEN
  REWRITE_TAC[GSYM DIV_DIV] THEN
  SUBGOAL_THEN `(P + 2 EXP N * Q) DIV 2 EXP N = Q` SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `P:num` THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    REFL_TAC]);;


let S2N_PGG_NOB_MOD = prove
 (`!(h:byte) N q. ~(q = 0)
     ==> (val h + 256 * N) MOD (256 * q) = val h + 256 * (N MOD q)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_UNIQ THEN
  EXISTS_TAC `N DIV q` THEN
  MP_TAC(SPECL [`N:num`; `q:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ABBREV_TAC `Q = N DIV q` THEN ABBREV_TAC `R = N MOD q` THEN
  ABBREV_TAC `H = val(h:byte)` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `256 * N = 256 * (Q * q + R)` SUBST1_TAC THENL
     [AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN ARITH_TAC;
    SUBGOAL_THEN `256 * (R + 1) <= 256 * q` MP_TAC THENL
     [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_ARITH_TAC]);;
let S2N_PGG_NOB_DIV = prove
 (`!(h:byte) N. (val h + 256 * N) DIV 256 = N`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `val(h:byte)` THEN
  MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_PGG_NOB_SUBLIST = prove
 (`!(l:byte list) n m. num_of_bytelist (SUB_LIST (n,m) l) =
       (num_of_bytelist l DIV 256 EXP n) MOD 256 EXP m`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SUB_LIST_CLAUSES; num_of_bytelist; DIV_0; MOD_0];
    REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THENL
     [STRUCT_CASES_TAC(SPEC `m:num` num_CASES) THENL
       [REWRITE_TAC[SUB_LIST_CLAUSES; num_of_bytelist; EXP; DIV_1; MOD_1];
        REWRITE_TAC[SUB_LIST_CLAUSES; num_of_bytelist; EXP; DIV_1] THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `n:num`]) THEN
        REWRITE_TAC[EXP; DIV_1] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC EQ_SYM THEN MATCH_MP_TAC S2N_PGG_NOB_MOD THEN
        REWRITE_TAC[EXP_EQ_0] THEN ARITH_TAC];
      REWRITE_TAC[SUB_LIST_CLAUSES; num_of_bytelist] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`n':num`; `m:num`]) THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[EXP; GSYM DIV_DIV; S2N_PGG_NOB_DIV]]]);;

let S2N_PGG_SPLICE_A = prove
 (`!c v. s2n_prch_splice_gcc13_O2 c 0 66 [(0,32,v); (64,1,1)] =
     v MOD 2 EXP 256 + 2 EXP 256 * ((c DIV 2 EXP 256) MOD 2 EXP 256 +
       2 EXP 256 * (1 + 2 EXP 8 * ((c DIV 2 EXP 520) MOD 2 EXP 8)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_prch_splice_gcc13_O2; FST; SND] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[DIV_1; MOD_1; ADD_CLAUSES; MULT_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[ARITH_RULE `1 MOD 256 = 1`; MULT_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV));;

let S2N_PGG_MODDIV = prove
 (`!v N j m. j + m <= N
     ==> ((v MOD 2 EXP N) DIV 2 EXP j) MOD 2 EXP m = (v DIV 2 EXP j) MOD 2 EXP
       m`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[DIV_MOD; GSYM EXP_ADD; MOD_MOD_EXP_MIN] THEN
  SUBGOAL_THEN `MIN N (j + m) = j + m` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REFL_TAC]);;

let S2N_PGG_SPLICE_B = prove
 (`!c v. s2n_prch_splice_gcc13_O2 c 0 66 [(32,32,v); (65,1,1)] =
     c MOD 2 EXP 256 + 2 EXP 256 * (v MOD 2 EXP 256 +
       2 EXP 256 * ((c DIV 2 EXP 512) MOD 256 + 256))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_prch_splice_gcc13_O2; FST; SND] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[DIV_1; MOD_1; ADD_CLAUSES; MULT_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV));;

(* the pointer words of the four splices: bytes of the number *)
let S2N_PGG_A_FEM = prove
 (`!c v t. t < 4
     ==> s2n_elp_bytes_gcc13_O2
          (s2n_prch_splice_gcc13_O2 c 0 66 [(0,32,v); (64,1,1)]) (8 * t) 8 =
         s2n_elp_bytes_gcc13_O2 v (8 * t) 8`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_PGG_SPLICE_A; s2n_elp_bytes_gcc13_O2] THEN
  MP_TAC(SPECL [`v MOD 2 EXP 256`;
    `(c DIV 2 EXP 256) MOD 2 EXP 256 +
       2 EXP 256 * (1 + 2 EXP 8 * ((c DIV 2 EXP 520) MOD 2 EXP 8))`;
    `256`; `8 * (8 * t)`; `8 * 8`] S2N_PGG_LOW) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0] THEN ARITH_TAC;
     ASM_ARITH_TAC]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC S2N_PGG_MODDIV THEN ASM_ARITH_TAC);;

let S2N_PGG_A_FWM = prove
 (`!c v t. t < 4
     ==> s2n_elp_bytes_gcc13_O2
          (s2n_prch_splice_gcc13_O2 c 0 66 [(0,32,v); (64,1,1)]) (32 + 8 * t) 8
            =
         s2n_elp_bytes_gcc13_O2 c (32 + 8 * t) 8`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_PGG_SPLICE_A; s2n_elp_bytes_gcc13_O2] THEN
  MP_TAC(SPECL [`v MOD 2 EXP 256`;
    `(c DIV 2 EXP 256) MOD 2 EXP 256 +
       2 EXP 256 * (1 + 2 EXP 8 * ((c DIV 2 EXP 520) MOD 2 EXP 8))`;
    `256`; `8 * (32 + 8 * t)`; `8 * 8`] S2N_PGG_HIGH) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0] THEN ARITH_TAC;
     ASM_ARITH_TAC]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `8 * (32 + 8 * t) - 256 = 8 * (8 * t)` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`(c DIV 2 EXP 256) MOD 2 EXP 256`;
    `1 + 2 EXP 8 * ((c DIV 2 EXP 520) MOD 2 EXP 8)`;
    `256`; `8 * (8 * t)`; `8 * 8`] S2N_PGG_LOW) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0] THEN ARITH_TAC;
     ASM_ARITH_TAC]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `((c DIV 2 EXP 256) MOD 2 EXP 256 DIV 2 EXP (8 * (8 * t))) MOD 2
    EXP (8 * 8) =
                ((c DIV 2 EXP 256) DIV 2 EXP (8 * (8 * t))) MOD 2 EXP (8 * 8)`
                  SUBST1_TAC THENL
   [MATCH_MP_TAC S2N_PGG_MODDIV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ARITH_TAC);;

let S2N_PGG_B_FEM = prove
 (`!c v t. t < 4
     ==> s2n_elp_bytes_gcc13_O2
          (s2n_prch_splice_gcc13_O2 c 0 66 [(32,32,v); (65,1,1)]) (8 * t) 8 =
         s2n_elp_bytes_gcc13_O2 c (8 * t) 8`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_PGG_SPLICE_B; s2n_elp_bytes_gcc13_O2] THEN
  MP_TAC(SPECL [`c MOD 2 EXP 256`;
    `v MOD 2 EXP 256 + 2 EXP 256 * ((c DIV 2 EXP 512) MOD 256 + 256)`;
    `256`; `8 * (8 * t)`; `8 * 8`] S2N_PGG_LOW) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0] THEN ARITH_TAC;
     ASM_ARITH_TAC]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC S2N_PGG_MODDIV THEN ASM_ARITH_TAC);;

let S2N_PGG_B_FWM = prove
 (`!c v t. t < 4
     ==> s2n_elp_bytes_gcc13_O2
          (s2n_prch_splice_gcc13_O2 c 0 66 [(32,32,v); (65,1,1)]) (32 + 8 * t)
            8 =
         s2n_elp_bytes_gcc13_O2 v (8 * t) 8`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_PGG_SPLICE_B; s2n_elp_bytes_gcc13_O2] THEN
  MP_TAC(SPECL [`c MOD 2 EXP 256`;
    `v MOD 2 EXP 256 + 2 EXP 256 * ((c DIV 2 EXP 512) MOD 256 + 256)`;
    `256`; `8 * (32 + 8 * t)`; `8 * 8`] S2N_PGG_HIGH) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0] THEN ARITH_TAC;
     ASM_ARITH_TAC]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `8 * (32 + 8 * t) - 256 = 8 * (8 * t)` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`v MOD 2 EXP 256`;
    `(c DIV 2 EXP 512) MOD 256 + 256`;
    `256`; `8 * (8 * t)`; `8 * 8`] S2N_PGG_LOW) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0] THEN ARITH_TAC;
     ASM_ARITH_TAC]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC S2N_PGG_MODDIV THEN ASM_ARITH_TAC);;

let S2N_PGG_256EXP = prove
 (`!n. 256 EXP n = 2 EXP (8 * n)`,
  GEN_TAC THEN
  SUBGOAL_THEN `256 = 2 EXP 8` (fun th -> GEN_REWRITE_TAC (LAND_CONV o
    LAND_CONV) [th]) THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[EXP_EXP]);;
let S2N_PGG_BYTES_NOB = prove
 (`!(l:byte list) t. s2n_elp_bytes_gcc13_O2 (num_of_bytelist l) (8 * t) 8 =
        num_of_bytelist (SUB_LIST (8 * t,8) l)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_PGG_NOB_SUBLIST; s2n_elp_bytes_gcc13_O2; S2N_PGG_256EXP] THEN
  REWRITE_TAC[ARITH_RULE `8 * 8 = 64`]);;

let S2N_PGG_WIN2_PTRS_STMT =
 `!(sn:byte list) mfound mval win0 (dc:num->int64) t.
     t < 4 /\
     (!k. mfound k ==> LENGTH (mval k) = 32) /\
     (!k t. mfound k /\ t < 4
            ==> S2N_CHV2_MAPPTR (mval k) t = word 0 \/
                S2N_CHV2_MAPPTR (mval k) t = dc t) /\
     ((word (s2n_elp_bytes_gcc13_O2 win0 (8 * t) 8):int64) = word 0 \/
      (word (s2n_elp_bytes_gcc13_O2 win0 (8 * t) 8):int64) = dc t) /\
     ((word (s2n_elp_bytes_gcc13_O2 win0 (32 + 8 * t) 8):int64) = word 0 \/
      (word (s2n_elp_bytes_gcc13_O2 win0 (32 + 8 * t) 8):int64) = dc t)
     ==> ((word (s2n_elp_bytes_gcc13_O2
                  (S2N_CHV2_FNMC_WIN sn mfound mval win0) (8 * t) 8):int64) =
          word 0 \/
          (word (s2n_elp_bytes_gcc13_O2
                  (S2N_CHV2_FNMC_WIN sn mfound mval win0) (8 * t) 8):int64) =
          dc t) /\
         ((word (s2n_elp_bytes_gcc13_O2
                  (S2N_CHV2_FNMC_WIN sn mfound mval win0) (32 + 8 * t)
                    8):int64) =
          word 0 \/
          (word (s2n_elp_bytes_gcc13_O2
                  (S2N_CHV2_FNMC_WIN sn mfound mval win0) (32 + 8 * t)
                    8):int64) =
          dc t)`;;
let pgg_lt4 = ASSUME `t < 4`;;
let s2n_pgg_splice_rules =
  map (fun th -> GENL [`c:num`; `v:num`] (MP (SPECL [`c:num`; `v:num`; `t:num`]
    th) pgg_lt4))
   [S2N_PGG_A_FEM; S2N_PGG_A_FWM; S2N_PGG_B_FEM; S2N_PGG_B_FWM];;
let pgg_hyp_ptr = ASSUME `!(k:byte list) t. (mfound:byte list->bool) k /\ t < 4
  ==> S2N_CHV2_MAPPTR ((mval:byte list->byte list) k) t = word 0 \/
  S2N_CHV2_MAPPTR (mval k) t = (dc:num->int64) t`;;
let PGG_PTR_LEAF =
  (TRY (FIRST_ASSUM(fun th -> if concl th = `(mfound:byte list->bool) key` then
    ASSUME_TAC (REWRITE_RULE[S2N_CHV2_MAPPTR] (MP (SPECL [`key:byte list`;
    `t:num`] pgg_hyp_ptr) (CONJ th pgg_lt4))) else NO_TAC))) THEN
  (TRY (FIRST_ASSUM(fun th -> if concl th = `(mfound:byte list->bool) wk` then
    ASSUME_TAC (REWRITE_RULE[S2N_CHV2_MAPPTR] (MP (SPECL [`wk:byte list`;
    `t:num`] pgg_hyp_ptr) (CONJ th pgg_lt4))) else NO_TAC))) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[] THEN NO_TAC];;
let S2N_PGG_WIN2_PTRS = prove(S2N_PGG_WIN2_PTRS_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[S2N_CHV2_FNMC_WIN; LET_DEF; LET_END_DEF] THEN
  ABBREV_TAC `key = s2n_fnmc_key_gcc13_O2 sn` THEN
  ABBREV_TAC `wk = s2n_cwh_wildcard_gcc13_O2 key` THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC (S2N_PGG_BYTES_NOB :: s2n_pgg_splice_rules) THEN
  PGG_PTR_LEAF);;

let S2N_PGG_BYTES_SUB = prove
 (`!x a n b m. b + m <= n
     ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_bytes_gcc13_O2 x a n) b m =
         s2n_elp_bytes_gcc13_O2 x (a + b) m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  MP_TAC(SPECL [`x DIV 2 EXP (8 * a)`; `8 * n`; `8 * b`; `8 * m`]
    S2N_PGG_MODDIV) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ARITH_TAC);;

let S2N_PGG_SPLICE1_AFTER = prove
 (`!c a l v n q k. a + l <= q /\ q + k <= n
     ==> s2n_elp_bytes_gcc13_O2 (s2n_prch_splice_gcc13_O2 c 0 n [(a,l,v)]) q k
       =
         s2n_elp_bytes_gcc13_O2 c q k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_prch_splice_gcc13_O2; FST; SND; s2n_elp_bytes_gcc13_O2;
              MULT_CLAUSES; SUB_0; EXP; DIV_1; ADD_CLAUSES] THEN
  MP_TAC(SPECL [`c MOD 2 EXP (8 * a)`;
    `v MOD 2 EXP (8 * l) + 2 EXP (8 * l) *
       ((c DIV 2 EXP (8 * (a + l))) MOD 2 EXP (8 * (n - (a + l))))`;
    `8 * a`; `8 * q`; `8 * k`] S2N_PGG_HIGH) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0] THEN ARITH_TAC;
     ASM_ARITH_TAC]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`v MOD 2 EXP (8 * l)`;
    `(c DIV 2 EXP (8 * (a + l))) MOD 2 EXP (8 * (n - (a + l)))`;
    `8 * l`; `8 * q - 8 * a`; `8 * k`] S2N_PGG_HIGH) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0] THEN ARITH_TAC;
     ASM_ARITH_TAC]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`c DIV 2 EXP (8 * (a + l))`; `8 * (n - (a + l))`;
                `8 * q - 8 * a - 8 * l`; `8 * k`] S2N_PGG_MODDIV) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC);;

let S2N_PGG_KEEPS_1413 = prove
 (`!ccx ccp. s2n_erg_keeps_gcc13_O2 S2N_CHV2_KEEPS_LIST ccx ccp
      ==> s2n_elp_bytes_gcc13_O2 ccp 1413 173 =
          s2n_elp_bytes_gcc13_O2 ccx 1413 173`,
  REWRITE_TAC[s2n_erg_keeps_gcc13_O2; S2N_CHV2_KEEPS_LIST; ALL] THEN
  MESON_TAC[]);;

let S2N_PGG_SUBRANGE = prove
 (`!x y a l. s2n_elp_bytes_gcc13_O2 x 1413 173 =
             s2n_elp_bytes_gcc13_O2 y 1413 173 /\ 1413 <= a /\ a + l <= 1586
             ==> s2n_elp_bytes_gcc13_O2 x a l = s2n_elp_bytes_gcc13_O2 y a l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 x a l =
                s2n_elp_bytes_gcc13_O2 (s2n_elp_bytes_gcc13_O2 x 1413 173)
                                       (a - 1413) l` SUBST1_TAC THENL
   [MP_TAC(SPECL [`x:num`; `1413`; `173`; `a - 1413`; `l:num`]
                 S2N_PGG_BYTES_SUB) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 y a l =
                s2n_elp_bytes_gcc13_O2 (s2n_elp_bytes_gcc13_O2 y 1413 173)
                                       (a - 1413) l` SUBST1_TAC THENL
   [MP_TAC(SPECL [`y:num`; `1413`; `173`; `a - 1413`; `l:num`]
                 S2N_PGG_BYTES_SUB) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_PGG_CCP_C0 = prove
 (`!c0 cci ccx ccp sv v.
     (cci = c0 \/ cci = s2n_prch_splice_gcc13_O2 c0 0 4280 [162,2,sv]) /\
     ccx = s2n_prch_splice_gcc13_O2 cci 0 4280 [600,8,v] /\
     s2n_erg_keeps_gcc13_O2 S2N_CHV2_KEEPS_LIST ccx ccp
     ==> !a l. 1413 <= a /\ a + l <= 1586
               ==> s2n_elp_bytes_gcc13_O2 ccp a l =
                   s2n_elp_bytes_gcc13_O2 c0 a l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 ccp a l =
                s2n_elp_bytes_gcc13_O2 ccx a l` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGG_SUBRANGE THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> ACCEPT_TAC(MATCH_MP S2N_PGG_KEEPS_1413 th));
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 ccx a l =
                s2n_elp_bytes_gcc13_O2 cci a l` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_eq (concl th) && lhand (concl th) = `ccx:num`
                            then SUBST1_TAC th else NO_TAC) THEN
    MP_TAC(SPECL [`cci:num`; `600`; `8`; `v:num`; `4280`; `a:num`; `l:num`]
           S2N_PGG_SPLICE1_AFTER) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC) THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`c0:num`; `162`; `2`; `sv:num`; `4280`; `a:num`; `l:num`]
           S2N_PGG_SPLICE1_AFTER) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[]]);;

let S2N_PGG_WIN0_BYTES = prove
 (`!c0 cci ccx ccp sv v t.
     (cci = c0 \/ cci = s2n_prch_splice_gcc13_O2 c0 0 4280 [162,2,sv]) /\
     ccx = s2n_prch_splice_gcc13_O2 cci 0 4280 [600,8,v] /\
     s2n_erg_keeps_gcc13_O2 S2N_CHV2_KEEPS_LIST ccx ccp /\ t < 4
     ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccp 1440 66) (8 * t) 8
       =
         s2n_elp_bytes_gcc13_O2 c0 (1440 + 8 * t) 8 /\
         s2n_elp_bytes_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccp 1440 66)
                                (32 + 8 * t) 8 =
         s2n_elp_bytes_gcc13_O2 c0 (1472 + 8 * t) 8`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`c0:num`; `cci:num`; `ccx:num`; `ccp:num`; `sv:num`; `v:num`]
              S2N_PGG_CCP_C0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`ccp:num`; `1440`; `66`; `8 * t`; `8`] S2N_PGG_BYTES_SUB)
     THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`1440 + 8 * t`; `8`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN REWRITE_TAC[];
    MP_TAC(SPECL [`ccp:num`; `1440`; `66`; `32 + 8 * t`; `8`]
                 S2N_PGG_BYTES_SUB) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`1440 + (32 + 8 * t)`; `8`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `1440 + (32 + 8 * t) = 1472 + 8 * t` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN REWRITE_TAC[]]);;

let S2N_PGG_COND_DISJ = prove
 (`!(b:bool) (x:num) (y:num) (z:num).
     z = (if b then x else y) ==> z = x \/ z = y`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_PGG_FEM6_STMT =
 `!(sn:byte list) (mfound:byte list->bool) (mval:byte list->byte list)
   (mdata:byte list->int64) (conn:int64) (c0:num) (cci:num) (ccx:num) (ccp:num)
   (sv:num) (v:num) (b:bool) (dc:num->int64) (fem:num->int64) (fwm:num->int64)
   (fem6:num->int64) (fwm6:num->int64) (win2:num).
   win2 = S2N_CHV2_FNMC_WIN sn mfound mval
                            (s2n_elp_bytes_gcc13_O2 ccp 1440 66)
   ==> (!t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 win2 (8 * t) 8) = fem6 t)
   ==> (!t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 win2 (32 + 8 * t) 8) =
                      fwm6 t)
   ==> (!k. mfound k ==> LENGTH (mval k) = 32 /\
        nonoverlapping (mdata k,32) (word_add conn (word 1440),64))
   ==> (!k t. mfound k /\ t < 4
          ==> S2N_CHV2_MAPPTR (mval k) t = word 0 \/
              S2N_CHV2_MAPPTR (mval k) t = dc t)
   ==> cci = (if b then c0
              else s2n_prch_splice_gcc13_O2 c0 0 4280 [162,2,sv])
   ==> ccx = s2n_prch_splice_gcc13_O2 cci 0 4280 [600,8,v]
   ==> s2n_erg_keeps_gcc13_O2 S2N_CHV2_KEEPS_LIST ccx ccp
   ==> (!t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 c0 (1440 + 8 * t) 8) = fem
     t)
   ==> (!t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 c0 (1472 + 8 * t) 8) = fwm
     t)
   ==> (!t. t < 4 ==> (fem t = word 0 \/ fem t = dc t) /\
                      (fwm t = word 0 \/ fwm t = dc t))
   ==> !t. t < 4 ==> (fem6 t = word 0 \/ fem6 t = dc t) /\
                     (fwm6 t = word 0 \/ fwm6 t = dc t)`;;

let S2N_PGG_FEM6 = prove(S2N_PGG_FEM6_STMT,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  X_GEN_TAC `t:num` THEN DISCH_TAC THEN
  W(fun (asl,w) ->
    let [h_win2; h_fem6; h_fwm6; h_map; h_ptr; h_cci0; h_ccx; h_keeps;
         h_fem; h_fwm; h_dc; pgg_lt4] = rev (map snd asl) in
    let h_cci = MATCH_MP S2N_PGG_COND_DISJ h_cci0 in
    let i40 = MP (SPEC `t:num` h_fem6) pgg_lt4 in
    let i41 = MP (SPEC `t:num` h_fwm6) pgg_lt4 in
    let wb = MP (SPECL [`c0:num`; `cci:num`; `ccx:num`; `ccp:num`; `sv:num`;
                        `v:num`; `t:num`] S2N_PGG_WIN0_BYTES)
                (end_itlist CONJ [h_cci; h_ccx; h_keeps; pgg_lt4]) in
    let f1 = MP (SPEC `t:num` h_fem) pgg_lt4 in
    let f2 = MP (SPEC `t:num` h_fwm) pgg_lt4 in
    let d3 = MP (SPEC `t:num` h_dc) pgg_lt4 in
    let (wb1,wb2) = CONJ_PAIR wb in
    let q1 = TRANS (AP_TERM `word:num->int64` wb1) f1 in
    let q2 = TRANS (AP_TERM `word:num->int64` wb2) f2 in
    let (d3a,d3b) = CONJ_PAIR d3 in
    let p1 = REWRITE_RULE [GSYM q1] d3a in
    let p2 = REWRITE_RULE [GSYM q2] d3b in
    let w2 = SPECL [`sn:byte list`; `mfound:byte list->bool`;
                    `mval:byte list->byte list`;
                    `s2n_elp_bytes_gcc13_O2 ccp 1440 66`; `dc:num->int64`;
                    `t:num`] S2N_PGG_WIN2_PTRS in
    let kk = `k:byte list` in
    let mk = `(mfound:byte list->bool) k` in
    let prem1 = GEN kk (DISCH mk (CONJUNCT1 (MP (SPEC kk h_map) (ASSUME mk))))
      in
    let w2i = MP w2 (end_itlist CONJ [pgg_lt4; prem1; h_ptr; p1; p2]) in
    ACCEPT_TAC(REWRITE_RULE [i40; i41] (REWRITE_RULE [SYM h_win2] w2i))));;

(* ------------------------------------------------------------------------- *)
(* The derivation of the pure facts of the tail H (S2N_PGG_H_PURE).          *)
(* ------------------------------------------------------------------------- *)


let s2n_pgg_inner_parts =
  let (s,w1,w2,w3,enull,elp) =
    (let (s,body) = dest_abs s2n_pgg_post in
     let cs = conjuncts body in
     let (c,(enull,elp)) = dest_cond (el 3 cs) in
     (s,el 0 cs,el 1 cs,el 2 cs,enull,elp)) in
  let (elperr,elpok) = dest_disj elp in
  let rec strip_ex t = if is_exists t then let (v,b) = dest_exists t in let
    (vs,b') = strip_ex b in (v::vs,b') else ([],t) in
  let (vs1,b1) = strip_ex elpok in
  let cs1 = conjuncts b1 in
  let (vs2,b2) = strip_ex (el 2 cs1) in
  (vs1,el 0 cs1,vs2,conjuncts b2);;
let (s2n_pgg_elp_vars,s2n_pgg_reach,s2n_pgg_ghost_vars,s2n_pgg_inner) =
  s2n_pgg_inner_parts;;

let S2N_PGG_H_PURE_STMT =
  let (hvs,hb) = strip_forall S2N_PGG_TAIL_H_STMT in
  let (hante,_) = dest_imp hb in
  let hpure = conjuncts hante in
  let inst = [`m':num`,`mk:num`; `s2n_elp_bytes_gcc13_O2 ccp 1440
    66`,`win0:num`] in
  let concls = map (vsubst inst) hpure in
  let eqs = butlast s2n_pgg_inner in
  let hy = s2n_pgg_pure @
    [`~((eccp:int64) = word 0)`; s2n_pgg_reach] @ eqs @
    [`s2n_erg_keeps_gcc13_O2 S2N_CHV2_KEEPS_LIST ccx ccp`;
     `LENGTH (a_ss:(int16)list) <= 128`;
     `exists i. i < 256 /\ EL i (sn:(byte)list) = word 0`;
     `val (av0:byte) = 34`;
     `ALL (\p. p = word 0 \/ (exists i. i < val (ecnt:byte) /\ p =
       (ecv:num->int64) i)) [p0; p1; p2; p3; cc:int64]`;
     `(ko:num->K) m' = ko m`;
     `(mdr:num->int64->num->(byte)list->bool) m' = mdr m`;
     `(heap_repr:H->armstate->bool) h s0`] in
  let body = mk_imp(list_mk_conj hy, list_mk_conj concls) in
  list_mk_forall(frees body,body);;

let S2N_PGG_EXPAND_ALL =
  W(fun (asl,w) ->
    let is_target c =
      (let (h,args) = strip_comb c in
       is_const h && mem (fst(dest_const h)) ["ALL";"ALLPAIRS"] &&
       can (find_term (fun u -> u =
         `nonoverlapping:int64#num->int64#num->bool`)) c) in
    let ths = mapfilter (fun (_,th) ->
      if is_target (concl th) then CONJUNCTS(REWRITE_RULE[ALL; ALLPAIRS] th)
      else failwith "no") asl in
    MAP_EVERY ASSUME_TAC (List.concat ths));;

let s2n_pgg_xa_stmt x =
  subst [x,`X:int64#num`]
   `ALL (nonoverlapping X) [word 0,4096; word pc,libs2n_size;
                            word(pc + libs2n_data),libs2n_data_size] /\
    ALL (nonoverlapping X) (regions:(int64#num)list)`;;
let s2n_pgg_xs =
  [`(word_sub (stackpointer:int64) (word 65760),65760)`;
    `(stackpointer:int64,64)`;
   `(tlsb:int64,libs2n_tls_size)`; `(ka:int64,kl:num)`;
     `(conn:int64,s2n_connection_size)`];;
let PGG_XA_TAC =
  MAP_EVERY (fun x ->
    SUBGOAL_THEN (s2n_pgg_xa_stmt x) ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ALL] THEN NO_TAC; ALL_TAC]) s2n_pgg_xs;;

let s2n_pgg_mp = `s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval`;;
let s2n_pgg_fa_stmt x =
  subst [x,`X:int64#num`]
   `!r. S2N_CHV2_FOREIGN pc blocks sec r ==> nonoverlapping r (X:int64#num)`;;
let PGG_RS_TAC x =
  SUBGOAL_THEN (s2n_pgg_fa_stmt x) ASSUME_TAC THENL
   [X_GEN_TAC `r:int64#num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`pc:num`; `blocks:(int64#num)list`; `sec:int64`;
      `r:int64#num`; x;
        `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
        `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
        `h:H`; `s0:armstate`] S2N_PGG_FOREIGN_APART) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`pc:num`; `blocks:(int64#num)list`; `sec:int64`;
    `override:int64`;
      `cpolicy:int64`; `pol:int64`; `a_prefs:int64`; `a_count:num`;
        `a_sarr:int64`;
      `a_sch:num->int64`; `a_curve:num->int64`; `dc:num->int64`;
        `a_ch:num->int64`;
      `a_hd:num->int64`; `psk:int64`; `ocs:int64`; s2n_pgg_mp; `gp:int64`;
        `cnt:byte`;
      `ids:int64`; x] S2N_PGG_RS_APART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  STRIP_TAC;;
let S2N_PGG_SEC8 = prove
 (`!sec:int64 b:int64 n. nonoverlapping (sec,952) (b,n) ==> nonoverlapping
   (sec,8) (b,n)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;
let PGG_SEC_LIVE =
  SUBGOAL_THEN `MEM (sec:int64,952) (live (h:H))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `~(sec:int64 = word 0) ==> MEM (sec,952) (live (h:H))`
      then MATCH_MP_TAC th else NO_TAC) THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    ALL_TAC];;
let s2n_pgg_ys =
  [`(word 0:int64,4096)`; `(word pc:int64,libs2n_size)`;
   `(word(pc + libs2n_data):int64,libs2n_data_size)`; `(ea:int64,el:num)`;
   `(xa:int64,xl:num)`] @ s2n_pgg_xs;;
let PGG_SEC_TAC =
  MAP_EVERY (fun y ->
    SUBGOAL_THEN (subst [y,`Y:int64#num`] `nonoverlapping (sec:int64,8) Y`)
      ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_PGG_SEC8 THEN
      MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s0:armstate`;
        `sec:int64`; `952`; y] S2N_PGG_LIVE_APART) THEN
      ASM_REWRITE_TAC[] THEN NO_TAC;
      ALL_TAC]) s2n_pgg_ys;;
let PGG_RS_SEC_TAC =
  let x = `(sec:int64,8)` in
  SUBGOAL_THEN (s2n_pgg_fa_stmt x) ASSUME_TAC THENL
   [X_GEN_TAC `r:int64#num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`pc:num`; `blocks:(int64#num)list`; `sec:int64`;
      `r:int64#num`]
        S2N_PGG_FOREIGN_SEC) THEN
    ASM_REWRITE_TAC[ALL] THEN NO_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`pc:num`; `blocks:(int64#num)list`; `sec:int64`;
    `override:int64`;
      `cpolicy:int64`; `pol:int64`; `a_prefs:int64`; `a_count:num`;
        `a_sarr:int64`;
      `a_sch:num->int64`; `a_curve:num->int64`; `dc:num->int64`;
        `a_ch:num->int64`;
      `a_hd:num->int64`; `psk:int64`; `ocs:int64`; s2n_pgg_mp; `gp:int64`;
        `cnt:byte`;
      `ids:int64`; x] S2N_PGG_RS_APART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
  STRIP_TAC;;
let s2n_pgg_root a =
  let rec r t =
    match t with
      Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),k)) when is_numeral
        k -> r b
    | Comb(Comb(Const("word_sub",_),b),Comb(Const("word",_),k)) when is_numeral
      k -> r b
    | Comb(Const("word",_),e) when is_binary "+" e && is_var(lhand e) &&
      is_numeral(rand e) -> lhand e
    | Comb(Const("word",_),e) when is_numeral e -> `0`
    | _ -> t in
  r a;;
let s2n_pgg_nov_atom c =
  try let (h,args) = strip_comb c in
      if is_const h && fst(dest_const h) = "nonoverlapping" then
        (match args with
           [x;y] -> let (a1,_) = dest_pair x and (a2,_) = dest_pair y in
                    Some (s2n_pgg_root a1, s2n_pgg_root a2)
         | _ -> None)
      else None
  with Failure _ -> None;;
let pgg_ariths : thm list ref = ref [];;
let pgg_set_ariths () =
  let (_,gl,_) = hd (!current_goalstack) in
  let (asl,_) = hd gl in
  let thl = map snd asl in
  pgg_ariths := FILTER_CANONIZE_ASSUMPTIONS
       (filter (fun th -> not (can (find_term (fun u -> u =
         `nonoverlapping:int64#num->int64#num->bool`)) (concl th))) thl);;
let PGG_NOV_TAC : tactic = fun (asl,w as g) ->
  let thl = map snd asl in
  match s2n_pgg_nov_atom w with
    None -> failwith "PGG_NOV_TAC: not atomic"
  | Some (g1,g2) ->
    let rel = filter (fun th ->
        match s2n_pgg_nov_atom (concl th) with
          Some (r1,r2) -> (r1 = g1 && r2 = g2) || (r1 = g2 && r2 = g1)
        | None -> false) thl in
    let drivers = NONOVERLAPPING_DRIVERS rel
    and ariths = !pgg_ariths in
    let th = NONOVERLAPPING_RULE(drivers,ariths) w in
    ACCEPT_TAC th g;;
(* unguarding of implications whose antecedents are assumptions *)
let PGG_UNGUARD_ONCE =
  W(fun (asl,w) ->
    let facts = map (fun (_,th) -> concl th) asl in
    let ok c = is_imp c &&
      (let p,q = dest_imp c in forall (fun x -> mem x facts) (conjuncts p)) in
    FIRST_X_ASSUM(fun th ->
      let c = concl th in
      if not(ok c) then failwith "PGG_UNGUARD_ONCE" else
      let p,q = dest_imp c in
      let ps = conjuncts p in
      STRIP_ASSUME_TAC(MP th (end_itlist CONJ
        (map (fun x -> snd(find (fun (_,t) -> concl t = x) asl)) ps)))));;
let PGG_UNGUARD = REPEAT PGG_UNGUARD_ONCE;;
(* specialize the assumptions !v. ... to a term t when they are of the form
   !v. v < c /\ ... ==> ... or !v. v < c ==> ... *)
let PGG_INST t =
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      let c = concl th in
      if is_forall c && (let (v,b) = dest_forall c in type_of v = `:num` &&
        is_imp b) then
        SPEC t th else failwith "no") asl in
    MAP_EVERY STRIP_ASSUME_TAC ths);;
let PGG_TAC1 = FIRST_ASSUM ACCEPT_TAC;;
let PGG_TAC2 = REPEAT STRIP_TAC THEN PGG_UNGUARD THEN REWRITE_TAC[ALL] THEN
               REPEAT CONJ_TAC THEN PGG_NOV_TAC;;
let pgg_goals () = let (_,gl,_) = hd (!current_goalstack) in gl;;
let pgg_loop tacs maxn =
  let fails = ref [] in
  let n = ref 0 in
  let t0 = Sys.time() in
  let total = length (pgg_goals()) in
  let rec go k =
    if k >= total || !n >= maxn then () else
    (let (asl,w) = hd (pgg_goals()) in
     let t1 = Sys.time() in
     let ok = (try ignore(e (FIRST tacs)); true with Failure s -> false) in
     Printf.printf "GOAL %d %s %.1fs\n%!" k (if ok then "OK" else "FAIL")
       (Sys.time() -. t1);
     if not ok then (fails := (k,w) :: !fails; ignore(r 1));
     incr n; go (k+1)) in
  go 0;
  Printf.printf "LOOP DONE %.1fs fails %d\n%!" (Sys.time() -. t0) (length
    !fails);
  rev !fails;;
let s2n_pgg_x6 = s2n_pgg_xs @ [`(sec:int64,8)`];;
(* config apart from X *)
let PGG_CONF_TAC =
  MAP_EVERY (fun x ->
    SUBGOAL_THEN (subst [x,`X:int64#num`] `nonoverlapping (config:int64,552)
      X`) ASSUME_TAC THENL
     [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `(xa:int64,xl:num)` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
      ALL_TAC]) s2n_pgg_x6;;
(* the message block: apart from the same regions *)
let s2n_pgg_wire_len = `(val (word_subword (csz:int32) (1,16):int16) + 1) *
  2`;;
let s2n_pgg_wire = mk_pair(`wire:int64`,s2n_pgg_wire_len);;
let PGG_MSG_TAC =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_imp c && (let (p,q) = dest_imp c in p = `~(wire:int64 = word 0)` &&
                    can (find_term (fun u -> is_const u && fst(dest_const u) =
                      "S2N_CHV2_MSGAPART")) q)
    then STRIP_ASSUME_TAC(REWRITE_RULE[S2N_CHV2_MSGAPART; ALL] th) else NO_TAC)
      THEN
  SUBGOAL_THEN (subst [s2n_pgg_wire,`W:int64#num`]
     `~(wire:int64 = word 0) ==> nonoverlapping (sec:int64,8) W`) ASSUME_TAC
       THENL
   [DISCH_TAC THEN PGG_UNGUARD THEN MATCH_MP_TAC S2N_PGG_SEC8 THEN
    MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s0:armstate`;
        `sec:int64`; `952`; s2n_pgg_wire] S2N_PGG_LIVE_APART) THEN
    ASM_REWRITE_TAC[] THEN NO_TAC;
    ALL_TAC];;
(* the curve pointers *)
let PGG_K6_TAC =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if can (find_term (fun u -> u = `ecnt:byte`)) c &&
       (let (h,_) = strip_comb c in is_const h && fst(dest_const h) = "ALL")
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[ALL] th)) else NO_TAC);;
let PGG_PTR_TAC =
  PGG_K6_TAC THEN
  MAP_EVERY (fun p ->
    SUBGOAL_THEN
     (subst [p,`P:int64`]
       `ALL (nonoverlapping (P:int64,2)) [word_sub (stackpointer:int64) (word
         65760),65760; stackpointer,64; tlsb:int64,libs2n_tls_size;
         ka:int64,kl; conn:int64,s2n_connection_size; sec:int64,8]`)
     ASSUME_TAC THENL
     [REWRITE_TAC[ALL] THEN
      FIRST_X_ASSUM(fun th ->
        if concl th = subst [p,`P:int64`] `(P:int64) = word 0 \/ (exists i. i <
          val (ecnt:byte) /\ P = (ecv:num->int64) i)`
        then DISJ_CASES_TAC th else NO_TAC) THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN PGG_NOV_TAC;
        FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `S2N_CHV2_STATIC pc (ecv (i:num):int64,2)` ASSUME_TAC
          THENL
         [PGG_UNGUARD THEN
          FIRST_ASSUM(fun th -> if is_forall (concl th) && can (find_term (fun
            u -> u = `ecv:num->int64`)) (concl th) &&
                                   can (find_term (fun u -> u =
                                     `S2N_CHV2_STATIC`)) (concl th)
                      then MATCH_MP_TAC (SPEC `i:num` th) else NO_TAC) THEN
          FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
        MATCH_MP_TAC S2N_PGG_STATIC_APART THEN EXISTS_TAC `pc:num` THEN
          ASM_REWRITE_TAC[ALL] THEN NO_TAC];
      ALL_TAC]) [`p0:int64`; `p1:int64`; `p2:int64`; `p3:int64`; `cc:int64`];;
(* the pieces of the map *)
let PGG_PIECES_TAC =
  MAP_EVERY (fun x ->
    SUBGOAL_THEN (subst [x,`X:int64#num`; s2n_pgg_mp,`MP:(int64#num)list`] `ALL
      (nonoverlapping (X:int64#num)) (MP:(int64#num)list)`) ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_PGG_ALL_SYM THEN ASM_REWRITE_TAC[] THEN NO_TAC;
       ALL_TAC]) s2n_pgg_xs;;
(* normalization of the version dependent suites *)
let PGG_EFF_PREP =
  SUBGOAL_THEN `~(av0:byte = word 30)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGG_NE30 THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `vact:byte = av0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`av0:byte`; `vmin:byte`; `vact:byte`] S2N_PGG_VACT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN REWRITE_TAC[];
       ALL_TAC];;
let s2n_pgg_eff_av0 =
  CONJUNCTS(MP (SPEC `av0:byte` S2N_PGG_EFF_NORM) (ASSUME `~(av0:byte = word
    30)`));;
let s2n_pgg_eff_00 =
  CONJUNCTS(MP (SPEC `word 0:byte` S2N_PGG_EFF_NORM) S2N_PGG_NE30_0);;
let PGG_EFF_COPIES =
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      let c = concl th in
      if can (find_term (fun u -> u = `s2n_sca_eff_gcc13_O2` || u =
        `s2n_sca_effv_gcc13_O2`)) c &&
         can (find_term (fun u -> u = `word 0:byte`)) c
      then REWRITE_RULE (S2N_CHV2_STATICD :: s2n_pgg_eff_00) th
      else failwith "no") asl in
    MAP_EVERY STRIP_ASSUME_TAC ths);;
(* a recursive solver for the pure facts *)
let PGG_INST_FOR v =
  W(fun (asl,w) ->
    let fs = setify (mapfilter (fun u ->
        if is_comb u && rand u = v && is_var (rator u) then rator u else
          failwith "no")
        (find_terms is_comb w)) in
    let ths = mapfilter (fun (_,th) ->
      let c = concl th in
      if is_forall c && type_of (fst(dest_forall c)) = `:num` &&
         exists (fun f -> can (find_term (fun u -> u = f)) c) fs
      then SPEC v th else failwith "no") asl in
    MAP_EVERY STRIP_ASSUME_TAC ths);;
let pgg_is_all_nov w =
  let (h,args) = strip_comb w in
  is_const h && fst(dest_const h) = "ALL" &&
  can (find_term (fun u -> u = `nonoverlapping:int64#num->int64#num->bool`))
    w;;
let rec PGG_SOLVE : tactic = fun g ->
  let (asl,w) = g in
  (if is_conj w then (CONJ_TAC THEN PGG_SOLVE)
   else if is_imp w then (STRIP_TAC THEN PGG_UNGUARD THEN PGG_SOLVE)
   else if is_forall w then
     (let (v,_) = dest_forall w in
      if type_of v = `:num` then
        (X_GEN_TAC v THEN PGG_INST_FOR v THEN PGG_UNGUARD THEN PGG_SOLVE)
      else FAIL_TAC "pointer forall")
   else if pgg_is_all_nov w then (REWRITE_TAC[ALL] THEN PGG_SOLVE)
   else if s2n_pgg_nov_atom w <> None then (FIRST [FIRST_ASSUM ACCEPT_TAC;
     PGG_NOV_TAC])
   else FIRST_ASSUM ACCEPT_TAC) g;;
(* specials *)
let PGG_STATICX =
  X_GEN_TAC `x:int64` THEN STRIP_TAC THENL
   [(* x = static 1 *)
    FIRST_X_ASSUM SUBST_ALL_TAC THEN CONJ_TAC THENL
     [PGG_NOV_TAC; REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN PGG_NOV_TAC];
    FIRST_X_ASSUM SUBST_ALL_TAC THEN CONJ_TAC THENL
     [PGG_NOV_TAC; REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN PGG_NOV_TAC];
    FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    PGG_INST_FOR `i:num` THEN PGG_UNGUARD THEN
    CONJ_TAC THENL
     [PGG_NOV_TAC; REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN PGG_NOV_TAC]];;
let PGG_NZ40 =
  MATCH_MP_TAC(SPECL [`word_add (stackpointer:int64) (word 40)`; `2`; `4096`]
    S2N_PGG_NZ) THEN
  CONJ_TAC THENL [PGG_NOV_TAC; ARITH_TAC];;
(* the pointer facts of the window after the call of the lookup *)
let PGG_FEM6_TAC : tactic = fun (asl,w as g) ->
  let thms = map snd asl in
  let th = ref S2N_PGG_FEM6 in
  for i = 1 to 11 do
    let x = tryfind (fun x -> ignore(MATCH_MP (SPEC_ALL !th) x); x) thms in
    th := MATCH_MP (SPEC_ALL !th) x
  done;
  ASSUME_TAC !th g;;

(* the policy pointer: pol is not NULL when override and cpolicy are not
   both *)
let S2N_PGG_POL_NZ = prove
 (`!(pol:int64) (override:int64) (cpolicy:int64).
     pol = (if override = word 0 then cpolicy else override) /\
     ~(override = word 0 /\ cpolicy = word 0)
     ==> ~(pol = word 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[]);;
let pgg_pol_eq = `(pol:int64) = (if (override:int64) = word 0 then
  (cpolicy:int64) else override)`;;
let pgg_pol_nb = `~((override:int64) = word 0 /\ (cpolicy:int64) = word 0)`;;
let PGG_POL_PREP : tactic = fun (asl,w as g) ->
  let th1 = snd(find (fun (_,th) -> concl th = pgg_pol_eq) asl) in
  let th2 = snd(find (fun (_,th) -> concl th = pgg_pol_nb) asl) in
  ASSUME_TAC (MATCH_MP S2N_PGG_POL_NZ (CONJ th1 th2)) g;;
let pgg_if_pol = `if (override:int64) = word 0 then (cpolicy:int64) else
  override`;;
let PGG_POL_REW = FIRST_ASSUM(fun th -> if concl th = `(pol:int64) = (if
  (override:int64) = word 0 then (cpolicy:int64) else override)` then
  REWRITE_TAC[SYM th] else NO_TAC);;
(* nonoverlapping facts whose bases are applications (a_sch i): abbreviate *)
let pgg_abb_count = ref 0;;
let PGG_NOV_ABBREV : tactic = fun (asl,w as g) ->
  match s2n_pgg_nov_atom w with
    None -> failwith "PGG_NOV_ABBREV: not atomic"
  | Some (g1,g2) ->
    let apps = filter (fun t -> is_comb t && is_var (rator t)) (setify [g1;g2])
      in
    if apps = [] then failwith "PGG_NOV_ABBREV: no application" else
    (EVERY (map (fun t ->
        incr pgg_abb_count;
        ABBREV_TAC (mk_eq(mk_var("pabb" ^ string_of_int !pgg_abb_count,
          `:int64`), t))) apps)
     THEN PGG_NOV_TAC) g;;
let PGG_NOV_TAC2 : tactic = FIRST [PGG_NOV_TAC; PGG_NOV_ABBREV];;
let rec PGG_SOLVE2 : tactic = fun g ->
  let (asl,w) = g in
  (if is_conj w then (CONJ_TAC THEN PGG_SOLVE2)
   else if is_imp w then (STRIP_TAC THEN PGG_UNGUARD THEN PGG_SOLVE2)
   else if is_forall w then
     (let (v,_) = dest_forall w in
      if type_of v = `:num` then
        (X_GEN_TAC v THEN PGG_INST_FOR v THEN PGG_UNGUARD THEN PGG_SOLVE2)
      else FAIL_TAC "pointer forall")
   else if pgg_is_all_nov w then (REWRITE_TAC[ALL] THEN PGG_SOLVE2)
   else if s2n_pgg_nov_atom w <> None then (FIRST [FIRST_ASSUM ACCEPT_TAC;
     PGG_NOV_TAC2])
   else FIRST_ASSUM ACCEPT_TAC) g;;
let PGG_POL_TOP2 : tactic = fun (asl,w as g) ->
  if not (can (find_term (fun u -> u = pgg_if_pol)) w) then failwith
    "PGG_POL_TOP2: no if" else
  (PGG_POL_PREP THEN PGG_POL_REW THEN PGG_SOLVE2) g;;

(* the cert of the compatible certificate tuple is the one of the table or 0 *)
let pgg_mentions_compat w = can (find_term (fun u -> u =
  `s2n_compatible_cert_gcc13_O2`)) w;;
let PGG_COMPAT_ASM : tactic =
  FIRST_ASSUM(fun th ->
    if concl th = `!t. t < 4 ==> ((fem6:num->int64) t = word 0 \/ fem6 t =
      (dc:num->int64) t) /\ ((fwm6:num->int64) t = word 0 \/ fwm6 t = dc t)`
    then MP_TAC(SPECL [`fex6:byte`; `fwc6:byte`] (MATCH_MP S2N_PGG_COMPAT (MP
      (SPEC `t:num` th) (ASSUME `t < 4`))))
    else NO_TAC);;
let PGG_COMPAT_TAC2 : tactic = fun (asl,w as g) ->
  if not (pgg_mentions_compat w) then failwith "PGG_COMPAT_TAC2: no compat"
    else
  (X_GEN_TAC `t:num` THEN STRIP_TAC THEN
   PGG_COMPAT_ASM THEN
   DISCH_THEN(DISJ_CASES_THEN2
     (fun e0 -> FIRST_X_ASSUM(fun nt -> if concl nt = mk_neg(concl e0) then
       CONTR_TAC(MP (NOT_ELIM nt) e0) else NO_TAC))
     (fun e1 ->
        FIRST_X_ASSUM(fun nt -> if is_neg (concl nt) && pgg_mentions_compat
          (concl nt) then ASSUME_TAC(REWRITE_RULE[e1] nt) else NO_TAC) THEN
        REWRITE_TAC[e1] THEN PGG_INST_FOR `t:num` THEN PGG_UNGUARD THEN
          PGG_SOLVE2))) g;;

(* the pointers of the static structures and of the schemes of the policy *)
let PGG_STATIC_END =
  CONJ_TAC THENL [PGG_NOV_TAC; REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    PGG_NOV_TAC];;
let PGG_STATICX2 =
  X_GEN_TAC `x:int64` THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN PGG_STATIC_END;
    FIRST_X_ASSUM SUBST_ALL_TAC THEN PGG_STATIC_END;
    W(fun (asl,w) ->
      let th = snd(find (fun (_,th) -> let c = concl th in is_eq c && lhs c =
        `x:int64` && is_comb (rhs c) && rator (rhs c) = `a_sch:num->int64`)
        asl) in
      let i = rand (rhs (concl th)) in
      SUBST_ALL_TAC th THEN PGG_UNGUARD THEN PGG_INST_FOR i THEN PGG_UNGUARD
        THEN
      ABBREV_TAC (mk_eq(`p:int64`, mk_comb(`a_sch:num->int64`, i))) THEN
        PGG_STATIC_END)];;


let pgg_eff_mentions w = can (find_term (fun u -> u = `s2n_sca_eff_gcc13_O2` ||
  u = `s2n_sca_effv_gcc13_O2`)) w;;
let PGG_SOLVE_TOP2 : tactic = fun (asl,w as g) ->
  if pgg_eff_mentions w then (REWRITE_TAC s2n_pgg_eff_av0 THEN PGG_SOLVE2) g
    else PGG_SOLVE2 g;;
let PGG_VAL34 = FIRST_ASSUM(fun th -> if concl th = `val (av0:byte) = 34` then
  MP_TAC th THEN ARITH_TAC else NO_TAC);;
let PGG_G16 = REWRITE_TAC s2n_pgg_eff_av0 THEN PGG_POL_REW THEN FIRST_ASSUM
  ACCEPT_TAC;;
let PGG_SET_ARITHS : tactic = fun (asl,w as g) ->
  pgg_ariths := FILTER_CANONIZE_ASSUMPTIONS
       (filter (fun th -> not (can (find_term (fun u -> u =
         `nonoverlapping:int64#num->int64#num->bool`)) (concl th))) (map snd
         asl));
  ALL_TAC g;;
let PGG_GOAL_TAC : tactic =
  FIRST [PGG_TAC1; PGG_COMPAT_TAC2; PGG_POL_TOP2; PGG_STATICX2; PGG_NZ40;
         PGG_VAL34; PGG_G16; PGG_SOLVE_TOP2];;
let S2N_PGG_H_PURE = prove(S2N_PGG_H_PURE_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_PGG_EXPAND_ALL THEN PGG_XA_TAC THEN
  PGG_RS_TAC (hd s2n_pgg_xs) THEN MAP_EVERY PGG_RS_TAC (tl s2n_pgg_xs) THEN
  PGG_SEC_LIVE THEN PGG_SEC_TAC THEN PGG_RS_SEC_TAC THEN PGG_CONF_TAC THEN
  PGG_MSG_TAC THEN PGG_PTR_TAC THEN PGG_PIECES_TAC THEN PGG_FEM6_TAC THEN
  PGG_EFF_PREP THEN PGG_EFF_COPIES THEN S2N_PGG_EXPAND_ALL THEN
  PGG_SET_ARITHS THEN REPEAT CONJ_TAC THEN PGG_GOAL_TAC);;
