(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Generic lemmas for the proof of s2n_negotiate (s2n_negotiate_proof.ml):   *)
(* the agreement of two states outside a list of regions (what a frame       *)
(* keeps), the preservation of the allocator's state, containment in the     *)
(* regions of the allocator, the lift of a theorem about a piece of the code *)
(* to the whole statement (the rule of the lifts of the handlers, copied     *)
(* with the prefix S2N_NEGW_) and the chaining of the pieces.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negw_defs.ml";;
needs "arm/proofs/utils/alloc_call.ml";;


let S2N_NEGW_SEQ_KEEP = prove
 (`!(c:(armstate,num)component) R1 R2.
     (!s s'. R1 s s' ==> read c s' = read c s) /\
     (!s s'. R2 s s' ==> read c s' = read c s)
     ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
  REWRITE_TAC[seq] THEN MESON_TAC[]);;

let S2N_NEGW_REGS_KEEP = prove
 (`!(a:int64) k (s:armstate) s'.
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP]) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  let seq_tac =
    MATCH_MP_TAC S2N_NEGW_SEQ_KEEP THEN CONJ_TAC in
  let keep_tac (asl,w) =
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w) in
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(MESON[]
   `(!s s'. (R:armstate->armstate->bool) s s' ==>
     read (c:(armstate,num)component) s' = read c s)
    ==> (R s s' ==> read c s' = read c s)`) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac);;

let S2N_NEGW_FRAME_BYTES = prove
 (`!(W:(int64#num)list) (a:int64) k (s:armstate) s'.
     ALL (nonoverlapping (a,k)) W /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  MP_TAC(ISPECL [`memory :> bytes(a:int64,k:num)`;
                 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                  MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP]`;
                 `MAYCHANGE (MAP (\r. memory :> bytes r) (W:(int64#num)list))`]
                S2N_NEGW_SEQ_KEEP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MESON_TAC[S2N_NEGW_REGS_KEEP];
      MAP_EVERY X_GEN_TAC [`s2:armstate`; `s3:armstate`] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`a:int64`; `k:num`; `W:(int64#num)list`;
                    `s2:armstate`; `s3:armstate`]
              (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    REWRITE_TAC[GSYM SEQ_ASSOC] THEN ASM_REWRITE_TAC[]]);;

let S2N_NEGW_READ_BYTES64 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes64 a) s = word(read (memory :> bytes(a,8)) s)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;
let S2N_NEGW_READ_BYTES32 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes32 a) s = word(read (memory :> bytes(a,4)) s)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;
let S2N_NEGW_READ_BYTES8 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes8 a) s = word(read (memory :> bytes(a,1)) s)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

(* a frame of the shape of the pieces keeps the bytes outside its regions *)

let S2N_NEGW_FRAME_AGREE = prove
 (`!(W:(int64#num)list) (s:armstate) s'.
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
     ==> s2n_negw_agree W s s'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_negw_agree] THEN
  X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_NEGW_READ_BYTES8] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_NEGW_FRAME_BYTES THEN EXISTS_TAC `W:(int64#num)list` THEN
  ASM_REWRITE_TAC[]);;


let S2N_NEGW_NONOV_SYM = prove
 (`!(x:int64#num) (y:int64#num). nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_SYM]);;

let S2N_NEGW_AGREE_BYTES = prove
 (`!(W:(int64#num)list) (a:int64) k (s:armstate) s'.
     s2n_negw_agree W s s' /\ ALL (nonoverlapping (a,k)) W
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_negw_agree] THEN STRIP_TAC THEN
  REWRITE_TAC[READ_MEMORY_BYTES_EQ_BYTES8] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `word_add a (word i):int64`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `ALL (nonoverlapping (a:int64,k)) W` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `w:int64#num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(a:int64,k:num)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTAINED_BYTE THEN ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN ASM_REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_NEGW_HEAP_KEEP = prove
 (`!regions align heap_repr live alloc free (h:H) (s:armstate) s'
    (W:(int64#num)list).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     ALL (\w. ALL (nonoverlapping w) regions \/ EX (contained w) (live h)) W /\
     s2n_negw_agree W s s'
     ==> heap_repr h s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model; s2n_negw_agree] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (LABEL_TAC "AXIOM") (K ALL_TAC)))
    (CONJUNCTS_THEN2 (LABEL_TAC "HR")
       (CONJUNCTS_THEN2 (LABEL_TAC "WIN") (LABEL_TAC "AGREE")))) THEN
  USE_THEN "AXIOM" (MP_TAC o SPECL [`h:H`; `s:armstate`; `s':armstate`]) THEN
  USE_THEN "HR" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
  USE_THEN "AGREE" MATCH_MP_TAC THEN
  USE_THEN "WIN" MP_TAC THEN MATCH_MP_TAC MONO_ALL THEN
  X_GEN_TAC `w:int64#num` THEN BETA_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
   [DISCH_TAC THEN MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(live:H->(int64#num)list) h` THEN ASM_REWRITE_TAC[]]);;

let S2N_NEGW_CONTAINED_NOWRAP = prove
 (`!(x:int64) k (a:int64) n.
     contained (x,k) (a,n) /\ val a + n < 2 EXP 64
     ==> val x + k <= 2 EXP 64`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[contained; contained_modulo; DIMINDEX_64] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `x:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?j. j < n /\ (2 EXP 64 == val(a:int64) + j) (mod (2 EXP 64))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `2 EXP 64 - val(x:int64)`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    SUBGOAL_THEN `val(x:int64) + 2 EXP 64 - val x = 2 EXP 64`
     (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?j. j < n /\ (2 EXP 64 - 1 == val(a:int64) + j) (mod (2 EXP 64))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `2 EXP 64 - val(x:int64) - 1`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    SUBGOAL_THEN `val(x:int64) + 2 EXP 64 - val x - 1 = 2 EXP 64 - 1`
     (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> t = `j':num`)) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> t = `j:num`)) (concl th))) THEN
  REWRITE_TAC[CONG] THEN
  SUBGOAL_THEN `(val(a:int64) + j) MOD 2 EXP 64 = val a + j` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(a:int64) + j') MOD 2 EXP 64 = val a + j'` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(2 EXP 64 - 1) MOD 2 EXP 64 = 2 EXP 64 - 1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `2 EXP 64 MOD 2 EXP 64 = 0` SUBST1_TAC THENL
   [REWRITE_TAC[MOD_REFL]; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_NEGW_CONTAINED_OFF = prove
 (`!(x:int64) j k n. j + k <= n /\ n < 2 EXP 64
                     ==> contained (word_add x (word j),k) (x,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (x:int64) y) x = y`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `j MOD 2 EXP 64 = j` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_NEGW_PAIRWISE_NONOV = prove
 (`!(l:(int64#num)list) b1 b2.
     PAIRWISE nonoverlapping l /\ MEM b1 l /\ MEM b2 l /\ ~(b1 = b2)
     ==> nonoverlapping b1 b2`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; PAIRWISE; GSYM ALL_MEM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "ALLH") (LABEL_TAC "PW"))
    (CONJUNCTS_THEN2 (DISJ_CASES_THEN2 (LABEL_TAC "B1H") (LABEL_TAC "B1T"))
      (CONJUNCTS_THEN2 (DISJ_CASES_THEN2 (LABEL_TAC "B2H") (LABEL_TAC "B2T"))
         (LABEL_TAC "NE")))) THENL
   [USE_THEN "NE" MP_TAC THEN USE_THEN "B1H" MP_TAC THEN
    USE_THEN "B2H" MP_TAC THEN MESON_TAC[];
    USE_THEN "B1H" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ALLH" (MP_TAC o SPEC `b2:int64#num`) THEN
    USE_THEN "B2T" (fun th -> REWRITE_TAC[th]);
    USE_THEN "B2H" (fun th -> REWRITE_TAC[th]) THEN
    ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    USE_THEN "ALLH" (MP_TAC o SPEC `b1:int64#num`) THEN
    USE_THEN "B1T" (fun th -> REWRITE_TAC[th]);
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    USE_THEN "PW" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "B1T" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "B2T" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "NE" (fun th -> REWRITE_TAC[th])]);;

let S2N_NEGW_EX_CONTAINED_SUB = prove
 (`!(x:int64#num) (y:int64#num) l.
     EX (contained y) l /\ contained x y ==> EX (contained x) l`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`xa:int64`; `xn:num`; `ya:int64`; `yn:num`] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX] THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`za:int64`; `zn:num`] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC CONTAINED_TRANS THEN
    MAP_EVERY EXISTS_TAC [`ya:int64`; `yn:num`] THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_NEGW_EX_NOWRAP = prove
 (`!(regions:(int64#num)list) (x:int64) k.
     EX (contained (x,k)) regions /\
     ALL (\(a:int64,n:num). val a + n < 2 EXP 64) regions
     ==> val x + k <= 2 EXP 64`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX; ALL] THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_CONTAINED_NOWRAP THEN
    MAP_EVERY EXISTS_TAC [`a:int64`; `n:num`] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_NEGW_STACK_SUB = prove
 (`!(sp:int64) m mm. m <= mm /\ mm < 2 EXP 64
     ==> contained (word_sub sp (word m),m) (word_sub sp (word mm),mm)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_sub (sp:int64) a) (word_sub sp b) = word_sub b a`] THEN
  SUBGOAL_THEN `word_sub (word mm) (word m):int64 = word(mm - m)`
   SUBST1_TAC THENL [ASM_REWRITE_TAC[WORD_SUB]; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(mm - m) MOD 2 EXP 64 = mm - m` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;


(* the lift rule (as S2N_HSL_ENSURES_LIFT) *)
let S2N_NEGW_LIFT = prove
 (`!step (P:A->bool) P' (a:bool) Q Q' (C:A->A->bool) C'.
     (a ==> ensures step P' Q' C') /\
     (!s. P s ==> a /\ P' s) /\
     (!s s'. P s /\ Q' s' /\ C' s s' ==> Q s' /\ C s s')
     ==> ensures step P Q C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:bool) /\ (P':A->bool) s` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `a:bool`)) THEN
  ASM_REWRITE_TAC[ensures] THEN
  DISCH_THEN(MP_TAC o SPEC `s:A`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  ASM_MESON_TAC[]);;

let S2N_NEGW_CHAIN1 = prove
 (`!(step:A->A->bool) P Aa Q (C:A->A->bool).
     C ,, C = C /\
     ensures step P (\s. Aa s \/ Q s) C /\ ensures step Aa Q C
     ==> ensures step P Q C`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "CC")
    (CONJUNCTS_THEN2 (LABEL_TAC "E1") (LABEL_TAC "E2"))) THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:A` THEN DISCH_TAC THEN
  USE_THEN "E1" (MP_TAC o REWRITE_RULE[ensures]) THEN
  DISCH_THEN(MP_TAC o SPEC `s:A`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[]
   `(!s:A. eventually step R s ==> eventually step Q' s)
    ==> eventually step R s ==> eventually step Q' s`) THEN
  GEN_REWRITE_TAC I [EVENTUALLY_IMP_EVENTUALLY] THEN
  X_GEN_TAC `s1:A` THEN BETA_TAC THEN STRIP_TAC THENL
   [(* Aa s1 *)
    USE_THEN "E2" (MP_TAC o REWRITE_RULE[ensures]) THEN
    DISCH_THEN(MP_TAC o SPEC `s1:A`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
    X_GEN_TAC `s2:A` THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `((C:A->A->bool) ,, C) (s:A) s2` MP_TAC THENL
     [REWRITE_TAC[seq] THEN ASM_MESON_TAC[]; ASM_REWRITE_TAC[]];
    (* Q s1 *)
    MATCH_MP_TAC(CONJUNCT1(SPEC_ALL eventually_RULES)) THEN BETA_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The environment of s2n_negotiate_impl from that of s2n_negotiate: the     *)
(* callee's stack pointer is 112 bytes below and its window 112 bytes        *)
(* shorter at the same bottom.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGW_ALL_NONOV_SUB = prove
 (`!(x:int64#num) (y:int64#num) (l:(int64#num)list).
     ALL (nonoverlapping x) l /\ contained y x ==> ALL (nonoverlapping y) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `x:int64#num` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_NEGW_ALIGN_112 = prove
 (`!sp:int64. aligned 16 sp ==> aligned 16 (word_sub sp (word 112))`,
  GEN_TAC THEN DISCH_TAC THEN ALIGNED_WORD_TAC);;

let S2N_NEGW_VAL_SUB_112 = prove
 (`!sp:int64 sk. sk + 131072 <= val sp
                 ==> sk + 130960 <= val (word_sub sp (word 112))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let S2N_NEGW_WIN_SUB = prove
 (`!(sp:int64) sk (l:(int64#num)list).
     ALL (nonoverlapping (word_sub sp (word (sk + 131072)),sk + 131072)) l
     ==> ALL (nonoverlapping (word_sub (word_sub sp (word 112))
                                (word (sk + 130960)),sk + 130960)) l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC S2N_NEGW_ALL_NONOV_SUB THEN
  EXISTS_TAC `(word_sub (sp:int64) (word (sk + 131072)),sk + 131072)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub (sp:int64) (word 112))
                         (word (sk + 130960)) =
                word_sub sp (word (sk + 131072))` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Regions inside the regions of the allocator: a live block is in           *)
(* one of them, and what is apart from all of them is apart from it.         *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGW_LIVE_CONTAINED = prove
 (`!(regions:(int64#num)list) align (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H)
    (h:H) (s:armstate) (b:int64#num).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM b (live h)
     ==> EX (contained b) regions`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPECL [`h:H`; `s:armstate`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `b:int64#num`) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`b:int64#num`,`b:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let S2N_NEGW_EX_ALL_NONOV = prove
 (`!(regions:(int64#num)list) (x:int64#num) (b:int64#num).
     EX (contained b) regions /\ ALL (nonoverlapping x) regions
     ==> nonoverlapping x b`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`regions:(int64#num)list`,`regions:(int64#num)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX; ALL] THEN
  STRIP_TAC THENL
   [ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `h:int64#num` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* Agreement of states outside a list of regions: monotone in the            *)
(* list, transitive, and the reads of single words that it keeps; the        *)
(* code, the GOT slots and (ea,el) that a piece does not touch stay.         *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGW_SUB_NONOV = prove
 (`!(W:(int64#num)list) (S:(int64#num)list) (x:int64#num).
     ALL (\w. ALL (nonoverlapping w) S) W /\ EX (contained x) S
     ==> ALL (nonoverlapping x) W`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN EXISTS_TAC `S:(int64#num)list` THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `S:(int64#num)list` THEN
    ASM_REWRITE_TAC[]]);;

let S2N_NEGW_ALL_NONOV_CONTAINED = prove
 (`!(Wa:(int64#num)list) (W:(int64#num)list) (x:int64#num).
     ALL (\w. EX (contained w) W) Wa /\ ALL (nonoverlapping x) W
     ==> ALL (nonoverlapping x) Wa`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
    EXISTS_TAC `W:(int64#num)list` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `W:(int64#num)list` THEN
    ASM_REWRITE_TAC[]]);;

let S2N_NEGW_AGREE_MONO = prove
 (`!(Wa:(int64#num)list) (W:(int64#num)list) (s:armstate) s'.
     ALL (\w. EX (contained w) W) Wa /\ s2n_negw_agree Wa s s'
     ==> s2n_negw_agree W s s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_negw_agree] THEN STRIP_TAC THEN
  X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC S2N_NEGW_ALL_NONOV_CONTAINED THEN
  EXISTS_TAC `W:(int64#num)list` THEN ASM_REWRITE_TAC[]);;

let S2N_NEGW_AGREE_TRANS = prove
 (`!(W:(int64#num)list) (s:armstate) s' s''.
     s2n_negw_agree W s s' /\ s2n_negw_agree W s' s''
     ==> s2n_negw_agree W s s''`,
  REWRITE_TAC[s2n_negw_agree] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:int64`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:int64`) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[]);;

let S2N_NEGW_AGREE_REFL = prove
 (`!(W:(int64#num)list) (s:armstate). s2n_negw_agree W s s`,
  REWRITE_TAC[s2n_negw_agree]);;

(* single reads kept by an agreement *)
let S2N_NEGW_AGREE_READ64 = prove
 (`!(W:(int64#num)list) (a:int64) (s:armstate) s'.
     s2n_negw_agree W s s' /\ ALL (nonoverlapping (a,8)) W
     ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_NEGW_READ_BYTES64] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC S2N_NEGW_AGREE_BYTES THEN
  EXISTS_TAC `W:(int64#num)list` THEN ASM_REWRITE_TAC[]);;

let S2N_NEGW_AGREE_READ32 = prove
 (`!(W:(int64#num)list) (a:int64) (s:armstate) s'.
     s2n_negw_agree W s s' /\ ALL (nonoverlapping (a,4)) W
     ==> read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_NEGW_READ_BYTES32] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC S2N_NEGW_AGREE_BYTES THEN
  EXISTS_TAC `W:(int64#num)list` THEN ASM_REWRITE_TAC[]);;

let S2N_NEGW_AGREE_READ8 = prove
 (`!(W:(int64#num)list) (a:int64) (s:armstate) s'.
     s2n_negw_agree W s s' /\ ALL (nonoverlapping (a,1)) W
     ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_NEGW_READ_BYTES8] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC S2N_NEGW_AGREE_BYTES THEN
  EXISTS_TAC `W:(int64#num)list` THEN ASM_REWRITE_TAC[]);;


let S2N_NEGW_CONTAINED_PC = prove
 (`!pc a k d n. d <= a /\ a + k <= d + n /\ n < 2 EXP 64
                ==> contained (word(pc + a):int64,k) (word(pc + d):int64,n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `pc + a = (pc + d) + (a - d)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD] THEN
  MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN ASM_ARITH_TAC);;

(* a GOT slot or the flag of the stack traces keeps its value *)
let S2N_NEGW_KEEP_DATA_TAC rd a =
  MP_TAC(SPECL [`W:(int64#num)list`; a; `s:armstate`; `s':armstate`] rd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "EX"))
            (concl th)
      then MATCH_MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[EX] THEN DISJ2_TAC THEN DISJ1_TAC THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_PC THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];;

let S2N_NEGW_KEPT_AGREE = prove
 (`!pc imp ea el ev (W:(int64#num)list) (s:armstate) s'.
     s2n_negw_kept pc imp ea el ev s /\ s2n_negw_agree W s s' /\
     ALL (\w. ALL (nonoverlapping w)
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             ea,el]) W
     ==> s2n_negw_kept pc imp ea el ev s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_negw_kept] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:int64#num. EX (contained x)
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el]
      ==> ALL (nonoverlapping x) W`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_NEGW_SUB_NONOV THEN
    EXISTS_TAC `[word pc:int64,libs2n_size; word(pc + libs2n_data):int64,
                 libs2n_data_size; ea:int64,el]` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc`
     THEN
    REWRITE_TAC[aligned_bytes_loaded; bytes_loaded; READ_BYTELIST_EQ_BYTES;
                LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes(word pc:int64,846976)) s' =
      read (memory :> bytes(word pc:int64,846976)) s`
    (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC S2N_NEGW_AGREE_BYTES THEN EXISTS_TAC `W:(int64#num)list` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[EX; CONTAINED_REFL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [S2N_NEGW_KEEP_DATA_TAC S2N_NEGW_AGREE_READ64 `word(pc + 1047856):int64`;
    S2N_NEGW_KEEP_DATA_TAC S2N_NEGW_AGREE_READ64 `word(pc + 1047472):int64`;
    S2N_NEGW_KEEP_DATA_TAC S2N_NEGW_AGREE_READ64 `word(pc + 1048496):int64`;
    S2N_NEGW_KEEP_DATA_TAC S2N_NEGW_AGREE_READ64 `word(pc + 1046224):int64`;
    S2N_NEGW_KEEP_DATA_TAC S2N_NEGW_AGREE_READ8 `word(pc + 1147304):int64`;
    MP_TAC(SPECL [`W:(int64#num)list`; `ea:int64`; `el:num`; `s:armstate`;
                  `s':armstate`] S2N_NEGW_AGREE_BYTES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[EX; CONTAINED_REFL];
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[]]]);;


(* ------------------------------------------------------------------------- *)
(* Facts that the parts of the invariant give at once: the flag, the         *)
(* bit of the buffers (bit 15 of the first word of the connection), the      *)
(* callbacks of the configuration, the GOT slots of the environment.         *)
(* ------------------------------------------------------------------------- *)

(* extraction of facts from the parts of the invariant *)


let S2N_NEGW_WORD_MOD_256 = prove
 (`!x. word (x MOD 256):byte = word x`,
  GEN_TAC THEN MP_TAC(ISPEC `x:num` (INST_TYPE [`:8`,`:N`] WORD_MOD_SIZE)) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

(* bit 7 of the byte at offset 1 of the connection is bit 15 of its first
   word *)
let S2N_NEGW_BIT15 = prove
 (`!(conn:int64) (s:armstate).
     ~bit 7 (read (memory :> bytes8 (word_add conn (word 1))) s)
     ==> ~bit 15 (read (memory :> bytes32 conn) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_NEGW_READ_BYTES8; S2N_NEGW_READ_BYTES32] THEN
  SUBGOAL_THEN
   `word(read (memory :> bytes(word_add conn (word 1):int64,1)) s):byte =
    word(read (memory :> bytes(word_add conn (word 1):int64,3)) s)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`word_add conn (word 1):int64`; `3`; `1`;
                   `read memory (s:armstate)`] READ_BYTES_MOD) THEN
    REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[S2N_NEGW_WORD_MOD_256];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add conn (word 1):int64,3)) s =
    read (memory :> bytes(conn,4)) s DIV 2 EXP (8 * 1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[BIT_WORD; DIMINDEX_8; DIMINDEX_32; DIV_DIV; GSYM EXP_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let negw_has_const name tm =
  can (find_term (fun t -> is_const t && fst(dest_const t) = name)) tm;;

(* the GOT slots and the flag of the stack traces, from the writable data of
   the image of the invariant *)
let S2N_NEGW_ENV_GOT = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
         imp "__tls_get_addr" /\
         read (memory :> bytes64(word(pc + got_strcmp))) s = imp "strcmp" /\
         read (memory :> bytes64(word(pc + got_s2n_ecdhe))) s =
         word(pc + data_s2n_ecdhe) /\
         read (memory :> bytes64(word(pc + got_clock_gettime))) s =
         imp "clock_gettime" /\
         read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled)))
              s = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if negw_has_const "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [0xffd30; 0xffbb0; 0xfffb0; 0xff6d0]) th))
    else NO_TAC) THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[]);;


let S2N_NEGW_MEM_FLAG0 = prove
 (`!pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg tr rest
    (s:armstate).
     s2n_srv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
       tr rest s
     ==> read (memory :> bytes8
           (word_add conn (word s2n_connection__negotiate_in_use))) s =
         word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_mem; s2n_srv_fields] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_NEGW_DMEM_FLAG1 = prove
 (`!pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg tr rest
    (s:armstate).
     s2n_drv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
       tr rest s
     ==> read (memory :> bytes8
           (word_add conn (word s2n_connection__negotiate_in_use))) s =
         word 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_drv_mem; s2n_srv_fields_in] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the facts of the configuration that the wrapper uses *)
let S2N_NEGW_CFG_OK_EXT = prove
 (`!pc conn (s:armstate).
     s2n_cfg_ok pc conn s
     ==> ~bit 15 (read (memory :> bytes32 conn) s) /\
         read (memory :> bytes64
           (word_add (read (memory :> bytes64
                            (word_add conn (word s2n_connection__config))) s)
                     (word s2n_config__on_timing_checkpoint_cb))) s =
         word 0 /\
         read (memory :> bytes64
           (word_add (read (memory :> bytes64
                            (word_add conn (word s2n_connection__config))) s)
                     (word s2n_config__on_handshake_event))) s = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_NEGW_BIT15 THEN ASM_REWRITE_TAC[]);;

(* the code, the GOT slots and the library region from the environment *)
let S2N_NEGW_KEPT_OF_ENV = prove
 (`!pc imp hs12 sm12 ea el ev (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s /\
     aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
     read (memory :> bytes(ea,el)) s = ev
     ==> s2n_negw_kept pc imp ea el ev s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_NEGW_ENV_GOT) THEN
  REWRITE_TAC[s2n_negw_kept] THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The regions that the wrapper writes (s2n_negw_win) and the other          *)
(* regions of the statement: apartness and containment.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGW_MEM_EX = prove
 (`!(l:(int64#num)list) (y:int64#num) (x:int64#num).
     MEM y l /\ contained x y ==> EX (contained x) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; EX] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `y:int64#num` THEN ASM_REWRITE_TAC[]]);;

(* a region apart from the window of the callees, the regions, the
   thread-local block and errno is apart from every region that the wrapper
   itself writes *)
let S2N_NEGW_ALL_NONOV_WIN = prove
 (`!(x:int64#num) (sp:int64) (sk:num) (conn:int64) (tlsb:int64) (eloc:int64)
    (regions:(int64#num)list).
     nonoverlapping x (word_sub sp (word (sk + 131072)),sk + 131072) /\
     ALL (nonoverlapping x) regions /\
     EX (contained (conn,s2n_connection_size)) regions /\
     nonoverlapping x (tlsb,libs2n_tls_size) /\ nonoverlapping x (eloc,4) /\
     sk + 131072 <= val sp /\ val conn + s2n_connection_size <= 2 EXP 64
     ==> ALL (nonoverlapping x) (s2n_negw_win sp conn tlsb eloc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_negw_win; ALL] THEN
  REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(word_sub (sp:int64) (word (sk + 131072)),sk + 131072)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC S2N_NEGW_STACK_SUB THEN
      MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
      ASM_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_EX_CONTAINED_SUB THEN
    EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC S2N_NEGW_EX_ALL_NONOV THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_EX_CONTAINED_SUB THEN
    EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* the regions that the wrapper writes are not live blocks except through
   the connection *)
let S2N_NEGW_WIN_HEAP = prove
 (`!(sp:int64) (sk:num) (conn:int64) (tlsb:int64) (eloc:int64)
    (regions:(int64#num)list) (live:H->(int64#num)list) (h:H).
     ALL (nonoverlapping (word_sub sp (word (sk + 131072)),sk + 131072))
         regions /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) regions /\
     ALL (nonoverlapping (eloc,4)) regions /\
     MEM (conn,s2n_connection_size) (live h) /\
     sk + 131072 <= val sp /\ val conn + s2n_connection_size <= 2 EXP 64
     ==> ALL (\w. ALL (nonoverlapping w) regions \/ EX (contained w) (live h))
             (s2n_negw_win sp conn tlsb eloc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_negw_win; ALL] THEN BETA_TAC THEN
  REPEAT CONJ_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC S2N_NEGW_ALL_NONOV_SUB THEN
    EXISTS_TAC `(word_sub (sp:int64) (word (sk + 131072)),sk + 131072)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_NEGW_STACK_SUB THEN
    MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
    ASM_ARITH_TAC;
    DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_MEM_EX THEN
    EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
    DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_MEM_EX THEN
    EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
    DISJ1_TAC THEN ASM_REWRITE_TAC[];
    DISJ1_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_NEGW_ALL_SWAP3 = prove
 (`!(W:(int64#num)list) (x1:int64#num) (x2:int64#num) (x3:int64#num).
     ALL (nonoverlapping x1) W /\ ALL (nonoverlapping x2) W /\
     ALL (nonoverlapping x3) W
     ==> ALL (\w. ALL (nonoverlapping w) [x1;x2;x3]) W`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN
    ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`x1:int64#num`; `x2:int64#num`;
                                  `x3:int64#num`]) THEN
    ASM_REWRITE_TAC[ALL]]);;


(* two offsets from the same base *)
let S2N_NEGW_CONTAINED_OFF2 = prove
 (`!(x:int64) j1 j2 k n. j1 <= j2 /\ j2 + k <= j1 + n /\ n < 2 EXP 64
     ==> contained (word_add x (word j2),k) (word_add x (word j1),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_add (x:int64) (word j2)) (word_add x (word j1))
    = word (j2 - j1)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(j2 - j1) MOD 2 EXP 64 = j2 - j1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* the window of the callee is inside the window of s2n_negotiate *)
let S2N_NEGW_WINDOW_SUB = prove
 (`!(sp:int64) sk.
     sk + 131072 <= val sp
     ==> contained (word_sub (word_sub sp (word 112)) (word (sk + 130960)),
                    sk + 130960)
                   (word_sub sp (word (sk + 131072)),sk + 131072)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub (sp:int64) (word 112)) (word (sk + 130960))
    =
                word_sub sp (word (sk + 131072))` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN ARITH_TAC);;


(* the window of s2n_negotiate_impl is adjacent to the frame of
   s2n_negotiate *)
let S2N_NEGW_CELL_NONOV = prove
 (`!(sp:int64) sk.
     sk + 131072 <= val sp
     ==> nonoverlapping (word_sub (word_sub sp (word 112))
                           (word (sk + 130960)),sk + 130960)
                        (word_sub sp (word 112),48)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nonoverlapping; DIMINDEX_64] THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(sk + 130960) MOD 2 EXP 64 = sk + 130960` ASSUME_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `112 MOD 2 EXP 64 = 112` ASSUME_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub sp (word 112):int64) = val sp - 112`
    ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub (word_sub sp (word 112)) (word (sk +
    130960)):int64) = val sp - 112 - (sk + 130960)`
    ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NONOVERLAPPING_MODULO_SIMPLE THEN
  ASM_ARITH_TAC);;

let S2N_NEGW_CELL_SUB = prove
 (`!(sp:int64) sk.
     sk + 131072 <= val sp
     ==> contained (word_sub sp (word 112),48)
                   (word_sub sp (word (sk + 131072)),sk + 131072)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_sub (sp:int64) a) (word_sub sp b) = word_sub b a`] THEN
  (SUBGOAL_THEN `112 <= sk + 131072` ASSUME_TAC THENL
   [ARITH_TAC; ALL_TAC]) THEN
  (SUBGOAL_THEN `word_sub (word (sk + 131072)) (word 112):int64 =
                word((sk + 131072) - 112)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[WORD_SUB]; ALL_TAC]) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  (SUBGOAL_THEN `((sk + 131072) - 112) MOD 2 EXP 64 = (sk + 131072) - 112`
    SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC]) THEN
  ASM_ARITH_TAC);;

let S2N_NEGW_ALL_NONOV_IMPL = prove
 (`!(x:int64#num) (sp:int64) sk (blocked:int64) (tlsb:int64) (ka:int64) kl
    (io:int64) iol (eloc:int64) (regions:(int64#num)list).
     nonoverlapping x (word_sub sp (word (sk + 131072)),sk + 131072) /\
     ALL (nonoverlapping x) regions /\
     nonoverlapping x (blocked,4) /\ nonoverlapping x (tlsb,libs2n_tls_size) /\
     nonoverlapping x (ka,kl) /\ nonoverlapping x (io,iol) /\
     nonoverlapping x (eloc,4) /\ sk + 131072 <= val sp
     ==> ALL (nonoverlapping x)
           (APPEND [word_sub (word_sub sp (word 112)) (word (sk + 130960)),
                    sk + 130960; blocked,4; tlsb,libs2n_tls_size; ka,kl;
                    io,iol; eloc,4] regions)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ALL_APPEND; ALL] THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub (sp:int64) (word (sk + 131072)),sk + 131072)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_WINDOW_SUB THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let S2N_NEGW_CELL_NONOV_IMPL = prove
 (`!(sp:int64) sk (blocked:int64) (tlsb:int64) (ka:int64) kl
    (io:int64) iol (eloc:int64) (regions:(int64#num)list).
     ALL (nonoverlapping (word_sub sp (word (sk + 131072)),sk + 131072))
         regions /\
     nonoverlapping (word_sub sp (word (sk + 131072)),sk + 131072)
                    (blocked,4) /\
     nonoverlapping (word_sub sp (word (sk + 131072)),sk + 131072)
                    (tlsb,libs2n_tls_size) /\
     nonoverlapping (word_sub sp (word (sk + 131072)),sk + 131072) (ka,kl) /\
     nonoverlapping (word_sub sp (word (sk + 131072)),sk + 131072) (io,iol) /\
     nonoverlapping (word_sub sp (word (sk + 131072)),sk + 131072)
                    (eloc,4) /\ sk + 131072 <= val sp
     ==> ALL (nonoverlapping (word_sub sp (word 112),48))
           (APPEND [word_sub (word_sub sp (word 112)) (word (sk + 130960)),
                    sk + 130960; blocked,4; tlsb,libs2n_tls_size; ka,kl;
                    io,iol; eloc,4] regions)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ALL_APPEND; ALL] THEN
  REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    MATCH_MP_TAC S2N_NEGW_CELL_NONOV THEN ASM_REWRITE_TAC[];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  TRY(MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `(word_sub (sp:int64) (word (sk + 131072)),sk + 131072)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC S2N_NEGW_CELL_SUB THEN ASM_REWRITE_TAC[];
        ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN ASM_REWRITE_TAC[]] THEN
      NO_TAC) THEN
  MATCH_MP_TAC S2N_NEGW_ALL_NONOV_SUB THEN
  EXISTS_TAC `(word_sub (sp:int64) (word (sk + 131072)),sk + 131072)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_NEGW_CELL_SUB THEN
  ASM_REWRITE_TAC[]);;


let S2N_NEGW_CELL_READ64 = prove
 (`!(W:(int64#num)list) (sp':int64) k (s:armstate) s'.
     s2n_negw_agree W s s' /\ ALL (nonoverlapping (sp',48)) W /\ k <= 40
     ==> read (memory :> bytes64 (word_add sp' (word k))) s' =
         read (memory :> bytes64 (word_add sp' (word k))) s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_NEGW_AGREE_READ64 THEN
  EXISTS_TAC `W:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_NEGW_ALL_NONOV_SUB THEN
  EXISTS_TAC `(sp':int64,48)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN ASM_ARITH_TAC);;

let S2N_NEGW_FRAME_KEEP = prove
 (`!(W:(int64#num)list) (sp':int64) a b c d e f (s:armstate) s'.
     s2n_negw_agree W s s' /\ ALL (nonoverlapping (sp',48)) W
     ==> (s2n_negw_frame sp' a b c d e f s <=>
          s2n_negw_frame sp' a b c d e f s')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`W:(int64#num)list`; `sp':int64`; `0`; `s:armstate`;
    `s':armstate`] S2N_NEGW_CELL_READ64) THEN
  MP_TAC(SPECL [`W:(int64#num)list`; `sp':int64`; `8`; `s:armstate`;
    `s':armstate`] S2N_NEGW_CELL_READ64) THEN
  MP_TAC(SPECL [`W:(int64#num)list`; `sp':int64`; `16`; `s:armstate`;
    `s':armstate`] S2N_NEGW_CELL_READ64) THEN
  MP_TAC(SPECL [`W:(int64#num)list`; `sp':int64`; `24`; `s:armstate`;
    `s':armstate`] S2N_NEGW_CELL_READ64) THEN
  MP_TAC(SPECL [`W:(int64#num)list`; `sp':int64`; `32`; `s:armstate`;
    `s':armstate`] S2N_NEGW_CELL_READ64) THEN
  MP_TAC(SPECL [`W:(int64#num)list`; `sp':int64`; `40`; `s:armstate`;
    `s':armstate`] S2N_NEGW_CELL_READ64) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[s2n_negw_frame] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;


(* the errno slot is inside the thread-local block *)
let S2N_NEGW_ERRNO_NONOV = prove
 (`!(x:int64#num) (tlsb:int64).
     nonoverlapping x (tlsb,libs2n_tls_size)
     ==> nonoverlapping x (word_add tlsb (word tls_s2n_errno),4)`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(tlsb:int64,libs2n_tls_size)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* The registers and the memory of the frames of the pieces and of           *)
(* the callee: what the frames keep.                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGW_SEQ_KEEP_GEN = prove
 (`!(c:(armstate,A)component) R1 R2.
     (!s s'. R1 s s' ==> read c s' = read c s) /\
     (!s s'. R2 s s' ==> read c s' = read c s)
     ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
  REWRITE_TAC[seq] THEN MESON_TAC[]);;

(* the ABI registers and the saved ones keep any component that is
   orthogonal to them *)
let negw_keep_tac =
  let seq_tac = MATCH_MP_TAC S2N_NEGW_SEQ_KEEP_GEN THEN CONJ_TAC in
  let keep_tac (asl,w) =
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w) in
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac;;

(* the registers of a narrow lemma and the registers of the statements *)
let negw_regs8 =
  `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP]`;;

let negw_regsE =
  `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
   MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
     SP]`;;

let negw_keep_th regs c =
  let rd = `read:(armstate,int64)component->armstate->int64` in
  prove(mk_forall(`s:armstate`, mk_forall(`s':armstate`,
    mk_imp(mk_comb(mk_comb(regs,`s:armstate`),`s':armstate`),
           mk_eq(mk_comb(mk_comb(rd, c), `s':armstate`),
                 mk_comb(mk_comb(rd, c), `s:armstate`))))),
    REPEAT GEN_TAC THEN
    MATCH_MP_TAC(MESON[] `(!s s'. (R:armstate->armstate->bool) s s' ==> read
      (c:(armstate,int64)component) s' = read c s)
                          ==> (R s s' ==> read c s' = read c s)`) THEN
    negw_keep_tac);;

let negw_keep_bytes_th regs =
  prove(mk_forall(`a:int64`, mk_forall(`k:num`, mk_forall(`s:armstate`,
    mk_forall(`s':armstate`,
    mk_imp(mk_comb(mk_comb(regs,`s:armstate`),`s':armstate`),
           `read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k))
             s`))))),
    REPEAT GEN_TAC THEN
    MATCH_MP_TAC(MESON[] `(!s s'. (R:armstate->armstate->bool) s s' ==> read
      (c:(armstate,num)component) s' = read c s)
                          ==> (R s s' ==> read c s' = read c s)`) THEN
    negw_keep_tac);;

let S2N_NEGW_KEEP8_X23 = negw_keep_th negw_regs8 `X23`;;

let S2N_NEGW_KEEP8_X24 = negw_keep_th negw_regs8 `X24`;;

let S2N_NEGW_KEEP8_X25 = negw_keep_th negw_regs8 `X25`;;

let S2N_NEGW_KEEP8_X26 = negw_keep_th negw_regs8 `X26`;;

let S2N_NEGW_KEEP8_X27 = negw_keep_th negw_regs8 `X27`;;

let S2N_NEGW_KEEP8_X28 = negw_keep_th negw_regs8 `X28`;;

(* the registers of the statements *)
let S2N_NEGW_REGSE_KEEP_BYTES = negw_keep_bytes_th negw_regsE;;

(* the bytes outside W are those of the first state when only the regions W
   are written, for a frame with the saved registers (narrow lemmas) *)
let S2N_NEGW_FRAMEE_BYTES = prove
 (`!(W:(int64#num)list) (a:int64) k (s:armstate) s'.
     ALL (nonoverlapping (a,k)) W /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`memory :> bytes(a:int64,k:num)`;
                 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18]
                   ,,
                  MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28;
                             X29; X30; SP]`;
                 `MAYCHANGE (MAP (\r. memory :> bytes r) (W:(int64#num)list))`]
                S2N_NEGW_SEQ_KEEP_GEN) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MESON_TAC[S2N_NEGW_REGSE_KEEP_BYTES];
      MAP_EVERY X_GEN_TAC [`s2:armstate`; `s3:armstate`] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`a:int64`; `k:num`; `W:(int64#num)list`;
                    `s2:armstate`; `s3:armstate`]
              (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    REWRITE_TAC[GSYM SEQ_ASSOC] THEN ASM_REWRITE_TAC[]]);;

let S2N_NEGW_FRAMEE_AGREE = prove
 (`!(W:(int64#num)list) (s:armstate) s'.
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
     ==> s2n_negw_agree W s s'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_negw_agree] THEN
  X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_NEGW_READ_BYTES8] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_NEGW_FRAMEE_BYTES THEN EXISTS_TAC `W:(int64#num)list` THEN
  ASM_REWRITE_TAC[]);;

let S2N_NEGW_MC_APPEND = prove
 (`!(A:(int64#num)list) (B:(int64#num)list).
     MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND A B)) =
     MAYCHANGE (MAP (\r. memory :> bytes r) A) ,,
     MAYCHANGE (MAP (\r. memory :> bytes r) B)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; MAP; MAYCHANGE; SEQ_ID] THEN
  ASM_REWRITE_TAC[SEQ_ASSOC]);;

(* the memory facts of the frame of s2n_negotiate_impl *)
let S2N_NEGW_IMPL_FRAME = prove
 (`!(sp':int64) sk (blocked:int64) (tlsb:int64) (ka:int64) kl (io:int64) iol
    (eloc:int64) (regions:(int64#num)list) (s:armstate) s'.
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE [X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30;
                 SP] ,,
      MAYCHANGE [memory :> bytes(word_sub sp' (word (sk + 130960)),
                                 sk + 130960);
                 memory :> bytes(blocked,4);
                 memory :> bytes(tlsb,libs2n_tls_size);
                 memory :> bytes(ka,kl); memory :> bytes(io,iol);
                 memory :> bytes(eloc,4)] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) regions)) s s'
     ==> s2n_negw_agree
           (APPEND [word_sub sp' (word (sk + 130960)),sk + 130960;
                    blocked,4; tlsb,libs2n_tls_size; ka,kl; io,iol; eloc,4]
                   regions) s s'`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`APPEND [word_sub (sp':int64) (word (sk + 130960)),sk +
    130960;
                    blocked:int64,4; tlsb:int64,libs2n_tls_size; ka:int64,kl;
                    io:int64,iol; eloc:int64,4]
                   (regions:(int64#num)list)`; `s:armstate`; `s':armstate`]
         S2N_NEGW_FRAMEE_AGREE) THEN
  REWRITE_TAC[S2N_NEGW_MC_APPEND; MAP; MAYCHANGE; SEQ_ID; SEQ_ASSOC] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MESON_TAC[]);;

(* the saved registers X23 to X28 are kept by the frame of a narrow lemma *)
let S2N_NEGW_NARROW_REGS_KEEP = prove
 (`!(W:(int64#num)list) (s:armstate) s'.
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
      MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
     ==> read X23 s' = read X23 s /\ read X24 s' = read X24 s /\
         read X25 s' = read X25 s /\ read X26 s' = read X26 s /\
         read X27 s' = read X27 s /\ read X28 s' = read X28 s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let one th c =
    MP_TAC(ISPECL [c;
        `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
         MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP]`;
        `MAYCHANGE (MAP (\r. memory :> bytes r) (W:(int64#num)list))`]
       S2N_NEGW_SEQ_KEEP_GEN) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MESON_TAC[th];
        MAP_EVERY X_GEN_TAC [`s2:armstate`; `s3:armstate`] THEN DISCH_TAC THEN
        MP_TAC(ISPECL [c; `W:(int64#num)list`; `s2:armstate`; `s3:armstate`]
                (CONJUNCT1 MAYCHANGE_REGIONS_PRESERVES)) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ORTHOGONAL_COMPONENTS_TAC;
                        DISCH_THEN ACCEPT_TAC]];
      DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
      REWRITE_TAC[GSYM SEQ_ASSOC] THEN ASM_REWRITE_TAC[]] in
  (one S2N_NEGW_KEEP8_X23 `X23` THEN one S2N_NEGW_KEEP8_X24 `X24` THEN
   one S2N_NEGW_KEEP8_X25 `X25` THEN one S2N_NEGW_KEEP8_X26 `X26` THEN
   one S2N_NEGW_KEEP8_X27 `X27` THEN one S2N_NEGW_KEEP8_X28 `X28` THEN
   REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]));;


(* ------------------------------------------------------------------------- *)
(* Frames: the rule of the lifts of the handlers (copied)                    *)
(* (S2N_HSL_FRAME_SPLIT_CONV and S2N_HSL_FRAME_IDEMPOT_RULE).                *)
(* ------------------------------------------------------------------------- *)

(* frames: the rule of the lifts of the handlers (S2N_HSL_FRAME_SPLIT_CONV and
   S2N_HSL_FRAME_IDEMPOT_RULE) copied *)
let S2N_NEGW_SUBSUME_APPLY = prove
 (`!(R:armstate->armstate->bool) R' s s'. R s s' /\ R subsumed R' ==> R' s s'`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

let S2N_NEGW_FRAME_SPLIT_CONV =
  let mem_tm = `memory:(armstate,int64->byte)component` in
  let rec leaves tm =
    match tm with
      Comb(Comb(Const(",,",_),a),b) -> a::leaves b
    | _ -> [tm] in
  let rec spine k tm =
    if k = 1 then REFL tm else
    let l,t = dest_binop seq_armstate tm in
    let th = spine (k - 1) t in
    let r,s = dest_binop seq_armstate (rhs(concl th)) in
    TRANS (AP_TERM (mk_comb(seq_armstate,l)) th)
          (ISPECL [l;r;s] SEQ_ASSOC) in
  let canon = REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] in
  fun tm ->
    let rec split n l =
      match l with
        h::t -> if free_in mem_tm h then n,l else split (n + 1) t
      | [] -> failwith "FRAME_SPLIT_CONV: no memory in the frame" in
    let n,suf = split 0 (leaves tm) in
    if n = 0 then failwith "FRAME_SPLIT_CONV: no registers" else
    let th_split = spine n tm in
    let s = rand(rhs(concl th_split)) in
    let m = match suf with
        [d] -> d
      | [Comb(Const("MAYCHANGE",_),l1);
         Comb(Const("MAYCHANGE",_) as mc,
              Comb(Comb(Const("MAP",_),_) as mf,rl))] ->
          let bs = map (fun c -> rand(rand c)) (dest_list l1) in
          mk_comb(mc,mk_comb(mf,itlist mk_cons bs rl))
      | _ -> failwith "FRAME_SPLIT_CONV: unexpected memory part" in
    let th_m = if m = s then REFL s else TRANS (canon s) (SYM(canon m)) in
    TRANS th_split (AP_TERM (rator(rhs(concl th_split))) th_m);;

let S2N_NEGW_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_NEGW_FRAME_SPLIT_CONV tm in
  let r,m = dest_binop seq_armstate (rhs(concl sth)) in
  let uth = REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] r in
  let r' = rhs(concl uth) in
  let rr' =
    prove(mk_eq(mk_binop seq_armstate r' r',r'),MAYCHANGE_IDEMPOT_TAC) in
  let rr = SUBS[SYM uth] rr' in
  let mm = ISPEC (rand(rand m)) MAYCHANGE_REGIONS_IDEMPOT in
  let sw = SYM(SUBS[SYM uth] (REGIONS_SWAP_RULE r' m)) in
  let th = SUBS[SYM sth]
    (MATCH_MP SEQ_IDEMPOT_SPLIT (CONJ rr (CONJ mm sw))) in
  alloc_frame_idempot_cache := (tm,th)::(!alloc_frame_idempot_cache); th;;
