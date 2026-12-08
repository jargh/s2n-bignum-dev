(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Lemmas for the lifts of the handlers to their contracts (s2n_hsl_defs.ml, *)
(* s2n_contracts_discharged_hsfin.ml): the bytes outside the frame of a      *)
(* handler are kept, the regions of the model of the allocator and the       *)
(* stack, and the GOT slots that the environment of the statement fixes.     *)
(* ========================================================================= *)

needs "common/elf_image.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/relocs.ml";;
needs "arm/proofs/utils/alloc_call.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;

(* ------------------------------------------------------------------------- *)
(* The registers and the regions W of a frame do not touch the bytes apart   *)
(* from W.                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_REGS_KEEP_BYTES = prove
 (`!(a:int64) k (s:armstate) s'.
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18]) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  let seq_tac =
    MATCH_MP_TAC(prove
     (`!(c:(armstate,num)component) R1 R2.
         (!s s'. R1 s s' ==> read c s' = read c s) /\
         (!s s'. R2 s s' ==> read c s' = read c s)
         ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
      REWRITE_TAC[seq] THEN MESON_TAC[])) THEN CONJ_TAC in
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

let S2N_HSL_SEQ_KEEP = prove
 (`!(c:(armstate,num)component) R1 R2.
     (!s s'. R1 s s' ==> read c s' = read c s) /\
     (!s s'. R2 s s' ==> read c s' = read c s)
     ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
  REWRITE_TAC[seq] THEN MESON_TAC[]);;

let S2N_HSL_FRAME_BYTES = prove
 (`!(W:(int64#num)list) (a:int64) k (s:armstate) s'.
     ALL (nonoverlapping (a,k)) W /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC] THEN
  MP_TAC(ISPECL [`memory :> bytes(a:int64,k:num)`;
                 `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                  MAYCHANGE [X18]`;
                 `MAYCHANGE (MAP (\r. memory :> bytes r) (W:(int64#num)list))`]
                S2N_HSL_SEQ_KEEP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MESON_TAC[S2N_HSL_REGS_KEEP_BYTES];
      MAP_EVERY X_GEN_TAC [`s2:armstate`; `s3:armstate`] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`a:int64`; `k:num`; `W:(int64#num)list`;
                    `s2:armstate`; `s3:armstate`]
              (CONJUNCT1(CONJUNCT2 MAYCHANGE_REGIONS_PRESERVES))) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`s:armstate`; `s':armstate`]) THEN
    REWRITE_TAC[GSYM SEQ_ASSOC] THEN ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* The GOT slots of __tls_get_addr and memmove and the flag of the stack     *)
(* traces, from the writable data of the image of the invariant.             *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_ENV_GOT = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
         imp "__tls_get_addr" /\
         read (memory :> bytes64(word(pc + got_memmove))) s = imp "memmove" /\
         read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled)))
              s = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_tls_libs2n_gcc13_O2_relocated]
           ~select:(elf_slots_at [0xffd28; 0xffd30]) th))
    else NO_TAC) THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Regions: containment without wrapping, in the image and at an offset, and *)
(* two different blocks of a list of pairwise disjoint blocks are disjoint.  *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_CONTAINED_NOWRAP = prove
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

let S2N_HSL_CONTAINED_PC = prove
 (`!p a k b n. b <= a /\ a + k <= b + n
               ==> contained (word(p + a):int64,k) (word(p + b),n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  EXISTS_TAC `a - b + i:num` THEN CONJ_TAC THENL
   [ASM_ARITH_TAC;
    REWRITE_TAC[WORD_ADD] THEN
    SUBGOAL_THEN `a = b + (a - b):num` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ADD_SUB2; WORD_ADD] THEN CONV_TAC WORD_RULE]);;

let S2N_HSL_CONTAINED_OFF = prove
 (`!(x:int64) j k n. j + k <= n /\ n < 2 EXP 64
                     ==> contained (word_add x (word j),k) (x,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (x:int64) y) x = y`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `j MOD 2 EXP 64 = j` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_HSL_NONOV_SYM = prove
 (`!(x:int64#num) (y:int64#num). nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_SYM]);;

let S2N_HSL_PAIRWISE_NONOV = prove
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
    ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
    USE_THEN "ALLH" (MP_TAC o SPEC `b1:int64#num`) THEN
    USE_THEN "B1T" (fun th -> REWRITE_TAC[th]);
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    USE_THEN "PW" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "B1T" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "B2T" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "NE" (fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* The bytes of a region apart from W are kept by the registers and W: the   *)
(* reads of 8, 4 and 1 bytes; the stack region of a callee in the window of  *)
(* its caller; a region contained in a block inside the owned regions.       *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_READ_BYTES64 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes64 a) s = word(read (memory :> bytes(a,8)) s)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;
let S2N_HSL_READ_BYTES32 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes32 a) s = word(read (memory :> bytes(a,4)) s)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;
let S2N_HSL_READ_BYTES8 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes8 a) s = word(read (memory :> bytes(a,1)) s)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSL_FRAME_KEEP = prove
 (`(!(W:(int64#num)list) (a:int64) (s:armstate) s'.
      ALL (nonoverlapping (a,8)) W /\
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
       MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
      ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s) /\
   (!(W:(int64#num)list) (a:int64) (s:armstate) s'.
      ALL (nonoverlapping (a,4)) W /\
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
       MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
      ==> read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s) /\
   (!(W:(int64#num)list) (a:int64) (s:armstate) s'.
      ALL (nonoverlapping (a,1)) W /\
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
       MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
      ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_HSL_FRAME_BYTES) THEN
  REWRITE_TAC[S2N_HSL_READ_BYTES64; S2N_HSL_READ_BYTES32;
              S2N_HSL_READ_BYTES8] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;


let S2N_HSL_STACK_SUB = prove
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

let S2N_HSL_EX_CONTAINED_SUB = prove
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

let S2N_HSL_EX_NOWRAP = prove
 (`!(regions:(int64#num)list) (x:int64) k.
     EX (contained (x,k)) regions /\
     ALL (\(a:int64,n:num). val a + n < 2 EXP 64) regions
     ==> val x + k <= 2 EXP 64`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX; ALL] THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `n:num`] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_NOWRAP THEN
    MAP_EVERY EXISTS_TAC [`a:int64`; `n:num`] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The allocator keeps its state if the bytes outside the regions W are kept *)
(* and each region of W is apart from the owned regions or inside a live     *)
(* block: the preservation of heap_repr h by a handler.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_HEAP_KEEP = prove
 (`!(regions:(int64#num)list) align (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) alloc free (h:H) (s:armstate) s'
    (W:(int64#num)list).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\
     ALL (\w. ALL (nonoverlapping w) regions \/ EX (contained w) (live h)) W /\
     (!a. ALL (nonoverlapping (a,1)) W
          ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s)
     ==> heap_repr h s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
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
    DISCH_TAC THEN ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(live:H->(int64#num)list) h` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The rule that lifts a theorem about a handler to its contract: the state  *)
(* before and after are both known when the postcondition and the frame of   *)
(* the contract are shown, and the antecedent of the theorem is a fact about *)
(* the state before (with the ghosts of its precondition).                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_ENSURES_LIFT = prove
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

(* ------------------------------------------------------------------------- *)
(* Tactic helpers of the lifts: finding assumptions by their shape, the      *)
(* facts about the live blocks of the allocator, the disjointness of a block *)
(* from the regions of the environment, and the frame of a contract.         *)
(* ------------------------------------------------------------------------- *)

let hsl_is_app name th = has_const_named name (concl th);;

let hsl_with_asm p f =
  W(fun (asl,_) -> f (snd(find (fun (_,th) -> p th) asl)));;

let hsl_asm_is tm = fun th -> concl th = tm;;

let hsl_is_head_var name th =
  try fst(dest_var(rator(rator(concl th)))) = name with _ -> false;;

let hsl_is_mem_of x th =
  try let c = concl th in
      fst(dest_const(rator(rator c))) = "MEM" &&
      fst(dest_pair(rand(rator c))) = x
  with _ -> false;;

let hsl_is_all_live_blocks th =
  try let c = concl th in
      fst(dest_const(rator(rator c))) = "ALL" &&
      has_const_named "aligned" c
  with _ -> false;;

let hsl_is_pairwise_nov th =
  try let c = concl th in
      fst(dest_const(rator(rator c))) = "PAIRWISE" &&
      fst(dest_const(rand(rator c))) = "nonoverlapping"
  with _ -> false;;

let hsl_is_all_nov_regions th =
  try let c = concl th in
      let l = rand c in
      let p = rand(rator c) in
      fst(dest_const(rator(rator c))) = "ALL" &&
      fst(dest_const(rator p)) = "nonoverlapping" &&
      fst(dest_var l) = "regions"
  with _ -> false;;

let hsl_is_ex_contained x th =
  try let c = concl th in
      fst(dest_const(rator(rator c))) = "EX" &&
      fst(dest_pair(rand(rand(rator c)))) = x
  with _ -> false;;

let hsl_is_all_nov_live th =
  try let c = concl th in
      fst(dest_const(rator(rator c))) = "ALL" &&
      fst(dest_const(rator(rand(rator c)))) = "nonoverlapping" &&
      (try fst(dest_var(rator(rand c))) = "live" with _ -> false)
  with _ -> false;;

(* the fact about a live block x from ALL P (live h) and MEM x (live h)      *)

let hsl_blockfacts allth memth x =
  let th = REWRITE_RULE[GSYM ALL_MEM] allth in
  CONV_RULE(DEPTH_CONV GEN_BETA_CONV) (MP (SPEC x th) memth);;

(* an atom of disjointness: an assumption, its symmetric, or by the tactic  *)

let HSL_NOV_ATOM_TAC =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC);
         NONOVERLAPPING_TAC];;

let HSL_NOVLIST_TAC =
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN HSL_NOV_ATOM_TAC;;

(* val x + k <= 2 EXP 64 for a block x contained in a region               *)

let HSL_NOWRAP_TAC x =
  W(fun (asl,_) ->
    let allr = snd(find (fun (_,th) ->
      try fst(dest_const(rator(rator(concl th)))) = "ALL" &&
          has_const_named "val" (concl th) with _ -> false) asl) in
    let ex = snd(find (fun (_,th) -> hsl_is_ex_contained x th) asl) in
    MATCH_ACCEPT_TAC (MATCH_MP S2N_HSL_EX_NOWRAP (CONJ ex allr)));;

(* the lifting rule applied with an instance of the theorem of a handler    *)

let HSL_LIFT_TAC th (asl,w) =
  let step,pre,post,frame =
    match snd(strip_comb w) with
      [a;b;c;d] -> a,b,c,d | _ -> failwith "HSL_LIFT_TAC: not an ensures" in
  let a = lhand(concl th) and e = rand(concl th) in
  let _,p',q',c' =
    match snd(strip_comb e) with
      [a;b;c;d] -> a,b,c,d | _ -> failwith "HSL_LIFT_TAC: not an ensures" in
  let lth =
    ISPECL [step; pre; p'; a; post; q'; frame; c'] S2N_HSL_ENSURES_LIFT in
  (MATCH_MP_TAC lth THEN CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Frames: R s s' from the frame R0 s s' of the theorem of the handler when  *)
(* R0 is subsumed by R; the idempotence of the frame of a contract (a copy   *)
(* of the rule of s2n_alloc_proof.ml).                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_SUBSUME_APPLY = prove
 (`!(R:armstate->armstate->bool) R' s s'. R s s' /\ R subsumed R' ==> R' s s'`,
  REWRITE_TAC[subsumed] THEN MESON_TAC[]);;

let hsl_subsumed_tm =
  `(subsumed):(armstate->armstate->bool)->(armstate->armstate->bool)->bool`;;

let S2N_HSL_FRAME_SPLIT_CONV =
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

let S2N_HSL_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_HSL_FRAME_SPLIT_CONV tm in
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

