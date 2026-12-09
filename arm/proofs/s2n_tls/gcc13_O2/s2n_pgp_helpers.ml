(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Lemmas and tactics for the proofs of the tails of s2n_process_client_hello*)
(* that carry the whole precondition of the tail (95 memory facts: the heap, *)
(* the pieces of the map of domain names, the policy structures, the         *)
(* extension tables) across a segment of code.  A segment theorem is proved  *)
(* for the few facts that its code reads and writes; the frame invariant     *)
(* theorem ENSURES_FRAME_INVARIANT then keeps each of the others, because    *)
(* its region is apart from the regions of the frame of the segment.  The    *)
(* apartness is derived from the statement: the regions that the function    *)
(* reads through pointers (the read set) lie in the image, the first page,   *)
(* the data segment or in live blocks of the allocator, and a window of the  *)
(* stack is apart from all of those.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_tac.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pgc_common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_keep.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_map_in_frame.ml";;

(* ----------------------------------------------------------------------- *)
(* Facts about the allocator and the foreign regions: a live block of the *)
(* heap, the regions that the code reads through pointers (the read        *)
(* set), and the static objects of the image, are apart from any           *)
(* region that is apart from the image, the first page, the data           *)
(* segment and the regions of the allocator.                               *)
(* ----------------------------------------------------------------------- *)

let S2N_PGP_ALL_LOS = prove(`!P (f:num->A) n. ALL P (list_of_seq f n) <=> (!i.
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
let S2N_PGP_MEM_LOS = prove
 (`!(f:num->A) n i. i < n ==> MEM (f i) (list_of_seq f n)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LT];
    X_GEN_TAC `i:num` THEN REWRITE_TAC[LT; list_of_seq; MEM_APPEND; MEM] THEN
    STRIP_TAC THENL
     [ASM_REWRITE_TAC[];
      DISJ1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;
let S2N_PGP_EX_MEM = prove
 (`!(P:A->bool) l. EX P l <=> (?x. MEM x l /\ P x)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[EX; MEM] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let S2N_PGP_LIVE_APART = prove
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

let S2N_PGP_NOV_SYM = prove
 (`!(x:int64#num) y. nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM; NONOVERLAPPING_SYM]);;

let S2N_PGP_FOREIGN_APART = prove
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
    REWRITE_TAC[S2N_PGP_EX_MEM] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:int64#num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `nonoverlapping (b:int64#num) X` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
        `FST(b:int64#num)`; `SND(b:int64#num)`; `X:int64#num`]
        S2N_PGP_LIVE_APART) THEN
      REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `b:int64#num` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `nonoverlapping (b:int64#num) (X:int64#num)`
      then ACCEPT_TAC(ONCE_REWRITE_RULE[S2N_PGP_NOV_SYM] th)
      else NO_TAC)]);;

let S2N_PGP_FOREIGN_SEC = prove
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

let pgp_has_cond c = can (find_term is_cond) c;;
let pgp_mentions v c = can (find_term (fun u -> u = v)) c;;
let PGP_USE2 vs ex = FIRST_X_ASSUM(fun th -> let c = concl th in
   if pgp_has_cond c && forall (fun v -> pgp_mentions v c) vs && not (exists
     (fun v -> pgp_mentions v c) ex) then MP_TAC th else NO_TAC);;
let PGP_USE vs = PGP_USE2 vs [];;
let PGP_SEL pred = FIRST_X_ASSUM(fun th -> if pred (concl th) then MP_TAC th
  else NO_TAC);;
let S2N_PGP_RS_APART_STMT =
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
let S2N_PGP_RS_APART = prove(S2N_PGP_RS_APART_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\r. nonoverlapping r (X:int64#num)) (S2N_CHV2_READSET
    override cpolicy pol a_prefs a_count a_sarr a_sch a_curve dc a_ch a_hd psk
    ocs mp gp cnt ids)` MP_TAC THENL
   [MATCH_MP_TAC ALL_IMP THEN EXISTS_TAC `S2N_CHV2_FOREIGN pc blocks sec` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `r:int64#num` THEN STRIP_TAC THEN BETA_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  REWRITE_TAC[S2N_CHV2_READSET; ALL_APPEND; ALL; S2N_PGP_ALL_LOS; S2N_CHV2_BLK]
    THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN PGP_USE [`pol:int64`] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN PGP_USE [`psk:int64`] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN CONJ_TAC THENL
     [PGP_USE2 [`gp:int64`] [`ids:int64`] THEN ASM_REWRITE_TAC[];
      PGP_USE [`ids:int64`] THEN ASM_REWRITE_TAC[]];
    STRIP_TAC THEN PGP_USE [`a_prefs:int64`] THEN
    ASM_REWRITE_TAC[ALL; ALL_APPEND; S2N_PGP_ALL_LOS] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN CONJ_TAC THENL
     [PGP_SEL (fun c -> is_forall c && pgp_mentions `a_sch:num->int64` c && not
       (pgp_mentions `a_curve:num->int64` c)) THEN
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[];
      PGP_SEL (fun c -> is_forall c && pgp_mentions `a_curve:num->int64` c)
        THEN
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    PGP_SEL (fun c -> is_forall c && pgp_mentions `dc:num->int64` c && not
      (pgp_mentions `a_ch:num->int64` c)) THEN
    DISCH_THEN(MP_TAC o SPEC `t:num`) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    PGP_SEL (fun c -> is_forall c && pgp_mentions `a_ch:num->int64` c && not
      (pgp_mentions `a_hd:num->int64` c)) THEN
    DISCH_THEN(MP_TAC o SPEC `t:num`) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN
    PGP_SEL (fun c -> is_forall c && pgp_mentions `a_hd:num->int64` c) THEN
    DISCH_THEN(MP_TAC o SPEC `t:num`) THEN ASM_REWRITE_TAC[]]);;

let S2N_PGP_STATIC_APART = prove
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


(* ----------------------------------------------------------------------- *)
(* Arithmetic of the windows below the stack pointer and of the frame.     *)
(* ----------------------------------------------------------------------- *)

let S2N_PGP_VAL_SUB = prove
 (`!sp:int64 k. k <= val sp ==> val(word_sub sp (word k)) = val sp - k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ISPEC `sp:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN ASM_REWRITE_TAC[]);;
let S2N_PGP_CONT_WIN = prove
 (`!k sp:int64. k <= 65760 /\ 65760 <= val sp
      ==> contained (word_sub sp (word k),k) (word_sub sp (word 65760),65760)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[contained; DIMINDEX_64] THEN
  SUBGOAL_THEN `val(word_sub sp (word k):int64) = val sp - k` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGP_VAL_SUB THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `val(word_sub sp (word 65760):int64) = val sp - 65760`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGP_VAL_SUB THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN CONTAINED_TAC);;

(* a region inside the frame (stackpointer,64) is apart from the sub-windows *)
(* below the frame                                                          *)
let S2N_PGP_FRAME_WIN = prove
 (`!(sp:int64) (x:int64) m k.
     contained (x,m) (sp,64) /\ k <= 65760 /\ 65760 <= val sp /\
     val sp + 64 <= 2 EXP 64
     ==> nonoverlapping (x,m) (word_sub sp (word k),k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(sp:int64),64` THEN ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC);;

let S2N_PGP_CONT_FRAME = prove
 (`!(sp:int64) a m. a + m <= 64 /\ 0 < m /\ val sp + 64 <= 2 EXP 64
     ==> contained (word_add sp (word a),m) (sp,64)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[contained; DIMINDEX_64] THEN
  SUBGOAL_THEN `val(word_add sp (word a):int64) = val sp + a` SUBST1_TAC THENL
   [MATCH_MP_TAC S2N_PGT_VAL_ADD_SMALL THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC CONTAINED_MODULO_OFFSET_SIMPLE THEN ASM_ARITH_TAC);;

let S2N_PGP_FRAME_SUB_WIN = prove
 (`!(sp:int64) a m k.
     a + m <= 64 /\ 0 < m /\ k <= 65760 /\ 65760 <= val sp /\
     val sp + 64 <= 2 EXP 64
     ==> nonoverlapping (word_add sp (word a),m) (word_sub sp (word k),k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_PGP_FRAME_WIN THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_PGP_CONT_FRAME THEN
  ASM_REWRITE_TAC[]);;

let S2N_PGP_NZ = prove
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


(* byte zero extensions *)
let S2N_PGP_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_PGP_VAL_ZX8 = prove
 (`!b:byte. val(word_zx b:int32) = val b /\ val(word_zx b:int64) = val b`,
  GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_PGP_ZX8_EQ0 = prove
 (`!b:byte. (word_zx b:int32 = word 0) <=> (b = word 0)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; S2N_PGP_VAL_ZX8]);;

let S2N_PGP_PC_SIMP ths cths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    SIMP_TAC (cths @ ths) THEN DISCH_TAC);;

let S2N_PGP_CONTAINED_REFL = prove
 (`!x:int64#num. contained x x`,
  REWRITE_TAC[FORALL_PAIR_THM; contained; CONTAINED_MODULO_REFL; LE_REFL]);;

(* ----------------------------------------------------------------------- *)
(* The apartness facts of the read set from a region x (a window of the    *)
(* stack, a region of a frame): the statement of the tail has the read     *)
(* set and the foreign predicate, the allocator model and the heap         *)
(* representation as facts.                                                *)
(* ----------------------------------------------------------------------- *)

(* the apartness of the regions that the function reads through pointers   *)
(* (the read set) from a region x (a window of the stack): from the        *)
(* apartness of x from the image, the first page, the data and the regions *)
(* of the allocator                                                        *)

let s2n_pgp_pages = `[word 0,4096; word pc,libs2n_size;
  word(pc + libs2n_data),libs2n_data_size]:(int64#num)list`;;

let s2n_pgp_headname t = try name_of(fst(strip_comb t)) with Failure _ -> "";;

let s2n_pgp_fnd nm p l =
  try find p l with Failure _ -> failwith ("RS_FACTS: no " ^ nm);;

(* The facts for the region x, which is contained in the region big (cont_tac
   proves it), apart from the image: x is apart from the first page, the
   image, the data and the regions of the allocator, from the foreign regions,
   and from each region of the read set. *)
let S2N_PGP_RS_FACTS (x:term) (big:term) (cont_tac:tactic) : tactic =
  fun (asl,w as g) ->
  let facts = map snd asl in
  let find_head nm =
    s2n_pgp_fnd nm (fun th -> s2n_pgp_headname (concl th) = nm) facts in
  let am = find_head "allocator_model" in
  let [regions;align;hr;live;alloc;free] = snd(strip_comb(concl am)) in
  let hrf = s2n_pgp_fnd "heap_repr" (fun th -> match concl th with
      Comb(Comb(f,_),_) -> f = hr | _ -> false) facts in
  let (h,s) = (match concl hrf with Comb(Comb(_,h),s) -> (h,s)
                                  | _ -> failwith "RS_FACTS: heap_repr") in
  let rsf = s2n_pgp_fnd "readset" (fun th ->
      match concl th with
        Comb(Comb(Const("ALL",_),_),l) ->
          can (find_term (fun u -> is_const u && fst(dest_const u) =
            "S2N_CHV2_READSET")) (concl th)
      | _ -> false) facts in
  let (frg,rs) = (match concl rsf with
      Comb(Comb(Const("ALL",_),frg),rs) -> (frg,rs)
    | _ -> failwith "RS_FACTS") in
  let (pc,blocks,sec) = (match frg with
      Comb(Comb(Comb(Const("S2N_CHV2_FOREIGN",_),pc),blocks),sec) ->
        (pc,blocks,sec) | _ -> failwith "RS_FACTS: foreign") in
  let args = snd(strip_comb rs) in
  let nov_c = `nonoverlapping:int64#num->int64#num->bool` in
  let all_c = `ALL:(int64#num->bool)->(int64#num)list->bool` in
  let all_nov_pages = mk_comb(mk_comb(all_c,mk_comb(nov_c,x)),
                              s2n_pgp_pages) in
  let all_nov_regions = mk_comb(mk_comb(all_c,mk_comb(nov_c,x)),regions) in
  let r = mk_var("r",`:int64#num`) in
  let frx = mk_forall(r, mk_imp(list_mk_comb(frg,[r]),
              list_mk_comb(nov_c,[r;x]))) in
  (SUBGOAL_THEN all_nov_pages ASSUME_TAC THENL
    [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
     ALL_TAC] THEN
   SUBGOAL_THEN all_nov_regions ASSUME_TAC THENL
    [MATCH_MP_TAC S2N_PGI_ALL_CONTAINED2 THEN EXISTS_TAC big THEN
     CONJ_TAC THENL
      [cont_tac;
       FIRST_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
   SUBGOAL_THEN frx ASSUME_TAC THENL
    [GEN_TAC THEN DISCH_TAC THEN
     MP_TAC(ISPECL [pc;blocks;sec;r;x;regions;align;hr;live;alloc;free;h;s]
       S2N_PGP_FOREIGN_APART) THEN
     ASM_REWRITE_TAC[]; ALL_TAC] THEN
   MP_TAC(ISPECL ([pc;blocks;sec] @ args @ [x]) S2N_PGP_RS_APART) THEN
   ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))) g;;

(* ----------------------------------------------------------------------- *)
(* Windows and frame regions: the expansion of the lists of pairwise       *)
(* apartness facts, and the containment of a sub-window of the window of   *)
(* the callees or of a sub-region of the frame of the function.            *)
(* ----------------------------------------------------------------------- *)

let S2N_PGP_EXPAND_ALLPAIRS =
  W(fun (asl,_) ->
    let ths = mapfilter (fun (_,th) ->
      if can (find_term (fun u -> is_const u &&
                                  fst(dest_const u) = "ALLPAIRS")) (concl th)
      then REWRITE_RULE[ALLPAIRS] th else failwith "no") asl in
    MAP_EVERY STRIP_ASSUME_TAC ths);;

(* the sub-window k is contained in the window of the callees *)
let s2n_pgp_cont_win k =
  MP_TAC(SPECL [mk_small_numeral k; `stackpointer:int64`]
    S2N_PGP_CONT_WIN) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
                  DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

(* the bound of the stack pointer, as the assumption val sp + 64 <= 2 EXP 64
   or with the numeral for the power (the keeping goals normalise it) *)
let S2N_PGP_SP_BOUND_TAC =
  FIRST_ASSUM ACCEPT_TAC ORELSE
  (CONV_TAC NUM_REDUCE_CONV THEN FIRST_ASSUM ACCEPT_TAC);;

(* a sub-region of the frame (stackpointer,64) *)
let s2n_pgp_cont_frame a m =
  MP_TAC(SPECL [`stackpointer:int64`; mk_small_numeral a; mk_small_numeral m]
    S2N_PGP_CONT_FRAME) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THENL [ARITH_TAC; ARITH_TAC;
                                         S2N_PGP_SP_BOUND_TAC];
                  DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

(* ----------------------------------------------------------------------- *)
(* The thinning of the context of an atom goal (the atoms at s that share  *)
(* a variable with the goal and all the facts that are not about the       *)
(* state), the preparation of the goal, and the tactics that prove         *)
(* the atoms (heap, map of pieces, wire of the message, others).           *)
(* ----------------------------------------------------------------------- *)

let s2n_pgp_globals = ["pc"; "stackpointer"; "tlsb"; "ea"; "el"; "ev"; "tga";
  "returnaddress"; "xa"; "xl"; "ka"; "kl"; "regions"; "blocks"; "conn";
  "mmf"; "msf"; "sec"];;

let s2n_pgp_is_frame_fact s s' th =
  match concl th with
    Comb(Comb(rel,x),y) -> x = s && y = s' && maychange_term rel
  | _ -> false;;

(* the conjuncts of the consequent of a quantified fact *)
let rec s2n_pgp_conseq_conjs c =
  if is_forall c then s2n_pgp_conseq_conjs (snd(dest_forall c))
  else if is_imp c then s2n_pgp_conseq_conjs (rand c)
  else if is_conj c then
    s2n_pgp_conseq_conjs (lhand c) @ s2n_pgp_conseq_conjs (rand c)
  else [c];;

let S2N_PGP_THIN : tactic = fun (asl,w) ->
  let s = `s:armstate` and s' = `s':armstate` in
  let fw = frees w in
  let gv = filter (fun v -> not(mem (fst(dest_var v)) s2n_pgp_globals) &&
                            v <> s && v <> s') fw in
  let target = vsubst [s,s'] w in
  let keep (_,th) =
    let c = concl th in
    let fvs = frees c in
    not(mem s fvs) && not(mem s' fvs) ||
    s2n_pgp_is_frame_fact s s' th ||
    (mem s fvs &&
     (exists (fun v -> mem v gv) fvs || target = c ||
      (is_forall c &&
       exists (fun cj -> can (term_match [] cj) target)
              (s2n_pgp_conseq_conjs c)))) in
  (null_meta, [(filter keep asl,w)], fun _ [th] -> th);;

(* the preparation of the keep goal: the pure facts, the state facts at s,   *)
(* the definitions of the predicates that unfold to atoms                    *)
let S2N_PGP_KEPT_PREP =
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_CHV2_STATICD; S2N_CHV2_MSGAPART]) THEN
  S2N_PGT_EXPAND_COPIES THEN S2N_PGT_UNGUARD THEN S2N_PGP_EXPAND_ALLPAIRS THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_sca_wire_gcc13_O2; s2n_sca_data_gcc13_O2] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_sca_wire_gcc13_O2; s2n_sca_data_gcc13_O2])
  THEN
  CONV_TAC(DEPTH_CONV (S2N_VAL_WORD_NUMERAL_CONV ORELSEC NUM_RED_CONV)) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV (S2N_VAL_WORD_NUMERAL_CONV ORELSEC
    NUM_RED_CONV))) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
  CONV_TAC(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  S2N_PGT_SPLIT_CONJS THEN
  REWRITE_TAC[S2N_PGC_VAL_ZX16_32] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_PGC_VAL_ZX16_32]) THEN
  ASSUME_TAC(ISPEC `word_subword (csz:int32) (1,16):int16`
    S2N_PGC_VAL_BOUND16) THEN
  ASSUME_TAC(ISPEC `ncs:int16` S2N_PGC_VAL_BOUND16) THEN
  ASSUME_TAC S2N_PGC_TABLE_BOUNDS THEN
  SUBGOAL_THEN `~(word_add (conn:int64) (word 2808) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGP_NZ THEN MAP_EVERY EXISTS_TAC [`704`; `4096`] THEN
    REPEAT CONJ_TAC THENL [NONOVERLAPPING_TAC; ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  S2N_PGT_UNGUARD;;

(* the live block of the secure parameters is apart from a region x that is  *)
(* apart from the regions of the allocator                                   *)
let S2N_PGP_SEC_FACT (x:term) : tactic = fun (asl,w as g) ->
  let facts = map snd asl in
  let find_head nm =
    s2n_pgp_fnd nm (fun th -> s2n_pgp_headname (concl th) = nm) facts in
  let am = find_head "allocator_model" in
  let [regions;align;hr;live;alloc;free] = snd(strip_comb(concl am)) in
  let hrf = s2n_pgp_fnd "heap_repr" (fun th -> match concl th with
      Comb(Comb(f,_),_) -> f = hr | _ -> false) facts in
  let (h,s) = (match concl hrf with Comb(Comb(_,h),s) -> (h,s)
                                  | _ -> failwith "SEC_FACT: heap_repr") in
  let memsec = s2n_pgp_fnd "MEM (sec,952)" (fun th ->
    match concl th with
      Comb(Comb(Const("MEM",_),p),_) -> p = `(sec:int64,952)` | _ -> false)
    facts in
  let allx = s2n_pgp_fnd "ALL (nonoverlapping x) regions" (fun th ->
    match concl th with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),y)),r) ->
        y = x && r = regions | _ -> false) facts in
  let nov_c = `nonoverlapping:int64#num->int64#num->bool` in
  let target = mk_comb(mk_comb(nov_c,`(sec:int64,952)`),x) in
  (SUBGOAL_THEN target ASSUME_TAC THENL
    [MP_TAC(ISPECL [regions;align;hr;live;alloc;free;h;s;`sec:int64`;`952`;x]
       S2N_PGP_LIVE_APART) THEN
     ASM_REWRITE_TAC[]; ALL_TAC]) g;;

(* S2N_PGI_FRAME_MEMKEPT_TAC with fresh variable names (the context has a   *)
(* variable n)                                                              *)
let S2N_PGP_FRAME_MEMKEPT_TAC : tactic =
  REWRITE_TAC[S2N_PGI_MEMKEPT] THEN
  X_GEN_TAC `kpa:int64` THEN X_GEN_TAC `kpn:num` THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[ALL_APPEND; ALL] th))) THEN
  W(fun (asl,w) ->
    let s' = rand(lhs w) and s = rand(rhs w) and c = rand(rator(lhs w)) in
    let fh = find (fun th -> match concl th with
        Comb(Comb(rel,x),y) -> x = s && y = s' && maychange_term rel
      | _ -> false) (map snd asl) in
    let rel = rator(rator(concl fh)) in
    let st = mk_var("s",`:armstate`) and st' = mk_var("s'",`:armstate`) in
    let gth = mk_forall(st,mk_forall(st',
      mk_imp(list_mk_comb(rel,[st;st']),
             mk_eq(list_mk_comb(`read:(armstate,num)component->armstate->num`,
                     [rand(rator(lhs w)); st']),
                   list_mk_comb(`read:(armstate,num)component->armstate->num`,
                     [rand(rator(lhs w)); st]))))) in
    (SUBGOAL_THEN gth (fun th -> ACCEPT_TAC(MP (SPECL [s;s'] th) fh)) THEN
     S2N_PGI_KEEP_FRAME_TAC));;

(* the heap atoms: heap_repr h s' and the snapshot of the blocks at s' *)
let S2N_PGP_HEAP_TAC (l:term) : tactic = fun (asl,w as g) ->
  let facts = map snd asl in
  let am = s2n_pgp_fnd "allocator_model" (fun th ->
    s2n_pgp_headname (concl th) = "allocator_model") facts in
  let [regions;align;hr;live;alloc;free] = snd(strip_comb(concl am)) in
  let hrf = s2n_pgp_fnd "heap_repr" (fun th -> match concl th with
      Comb(Comb(f,_),s) -> f = hr && s = `s:armstate` | _ -> false) facts in
  let h = (match concl hrf with Comb(Comb(_,h),_) -> h | _ -> failwith "h") in
  let snap = s2n_pgp_fnd "snapshot" (fun th -> match concl th with
      Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
        Comb(Comb(Const("read",_),_),s)),_))),_) -> s = `s:armstate`
    | _ -> false) facts in
  let (lam,blocks) = (match concl snap with
      Comb(Comb(Const("ALL",_),lam),b) -> (lam,b) | _ -> failwith "snap") in
  let cont = (match lam with
      Abs(_,Comb(Comb(Const("=",_),_),Comb(c,_))) -> c
    | _ -> failwith "cont") in
  let th = ISPECL [regions;align;hr;live;alloc;free;h;blocks;cont;l;
                   `s:armstate`;`s':armstate`] S2N_PGI_HEAP_PLAIN in
  (MP_TAC th THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[ALL]; ALL_TAC] THEN
   DISCH_THEN(fun th -> STRIP_ASSUME_TAC th) THEN FIRST_ASSUM ACCEPT_TAC) g;;

(* the map atom: the pieces keep their contents *)
let S2N_PGP_MAP_TAC (l:term) (regs:term list) : tactic =
  REWRITE_TAC[s2n_map_in_gcc13_O2] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_map_in_gcc13_O2]) THEN
  MATCH_MP_TAC S2N_MIF_ALL_KEEP THEN EXISTS_TAC `s:armstate` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `kpr:int64#num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [l; `kpr:int64#num`; `s:armstate`; `s':armstate`]
      S2N_PGI_MK_KEPT2) THEN
    REWRITE_TAC[S2N_PGI_KEPT] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM(fun th ->
        let c = concl th in
        match c with
          Comb(Comb(Const("ALL",_),
                    Abs(_,Comb(Comb(Const("nonoverlapping",_),_),_))),pl) ->
            (MP_TAC(REWRITE_RULE[GSYM ALL_MEM] th) THEN
             DISCH_THEN(MP_TAC o SPEC `kpr:int64#num`) THEN
             ASM_REWRITE_TAC[] THEN NO_TAC)
        | _ -> failwith "no"))]];;

(* the wire of the message: its atoms are about regions that exist only when *)
(* the pointer is not NULL; the case of a NULL pointer has no suites         *)
let S2N_PGP_WIRE_SPLIT =
  ASM_CASES_TAC `wire:int64 = word 0` THENL
   [SUBST_ALL_TAC(ASSUME `wire:int64 = word 0`) THEN
    TRY(FIRST_X_ASSUM(fun th -> if concl th = `~(word 0:int64 = word 0)`
      then MP_TAC th THEN REWRITE_TAC[] else NO_TAC)) THEN
    SUBGOAL_THEN `word_subword (csz:int32) (1,16):int16 = word 0` ASSUME_TAC
      THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `~(word_subword
       (csz:int32) (1,16):int16 = word 0) ==> ~(word 0:int64 = word 0)`)) THEN
      REWRITE_TAC[]; ALL_TAC] THEN
    RULE_ASSUM_TAC(fun th ->
      let w0 = `word_subword (csz:int32) (1,16):int16 = word 0` in
      if concl th = w0 then th
      else REWRITE_RULE[ASSUME w0; VAL_WORD_0; LT] th) THEN
    ASM_REWRITE_TAC[VAL_WORD_0; LT] THEN S2N_PGT_UNGUARD THEN
      TRY(FIRST_ASSUM(fun th -> if concl th = `F` then CONTR_TAC th
                                else NO_TAC));
    S2N_PGT_UNGUARD];;

let s2n_pgp_is_heap_goal w =
  (match w with
     Comb(Comb(f,_),s') -> s' = `s':armstate` &&
        (match f with Var _ -> true | _ -> false) &&
        s2n_pgp_headname w <> "read"
   | _ -> false) ||
  (match w with
     Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
        Comb(Comb(Const("read",_),_),s')),_))),_) -> s' = `s':armstate`
   | _ -> false);;

let s2n_pgp_is_map_goal w = s2n_pgp_headname w = "s2n_map_in_gcc13_O2";;

let s2n_pgp_mentions_wire w =
  can (find_term (fun u -> u = `wire:int64`)) w;;

(* S2N_PGC_INST_FRESH without the case splits: the instances of the          *)
(* quantified facts (tables of extension types) have disjunctions that the   *)
(* atoms do not need, and splitting them multiplies the goals                *)
let S2N_PGP_INST_FRESH vars0 =
  W(fun (asl,w) ->
    let facts = map (fun (_,th) -> concl th) asl in
    let fvs = itlist (fun (_,th) -> union (frees (concl th))) asl (frees w) in
    let fresh = filter (fun v -> type_of v = `:num` && not (mem v vars0)) fvs
      in
    let qs = filter (fun (_,th) ->
      let c = concl th in
      is_forall c && type_of(fst(dest_forall c)) = `:num` &&
      not(is_iff(snd(dest_forall c)))) asl in
    let add th = MAP_EVERY ASSUME_TAC (CONJUNCTS th) in
    MAP_EVERY (fun (_,th) ->
      MAP_EVERY (fun v ->
        let th' = SPEC v th in
        let c = concl th' in
        if is_imp c &&
           forall (fun x -> mem x facts) (conjuncts (lhand c))
        then add (MP th' (end_itlist CONJ (map (fun x -> snd(find (fun (_,t) ->
                 concl t = x) asl)) (conjuncts (lhand c)))))
        else if is_imp c then ALL_TAC
        else add th') fresh) qs);;

(* the tactic for an atom read c s' = v: the read at s' is the read at s, by *)
(* the keep lemma for the kind of the read (as S2N_PGC_ATOM_TAC)             *)
let S2N_PGP_ATOM_TAC keeps vars0 frame =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
  (S2N_PGT_UNGUARD THEN S2N_PGP_INST_FRESH vars0 THEN
  S2N_PGT_EXPAND_COPIES THEN S2N_PGT_UNGUARD THEN
  S2N_PGC_ABBREV_APPS THEN S2N_PGC_CONTAINED_DRIVERS THEN
  S2N_PGC_STATIC_FACTS frame THEN
  W(fun (asl,w) ->
    let l = lhand w in
    let s' = rand l in
    let c = rand(rator l) in
    let bc = rand c in
    let (kind, e, nopt) =
      match bc with
        Comb(Const(k,_), a) when mem k ["bytes64";"bytes32";"bytes16";"bytes8"]
          -> (k, a, None)
      | Comb(Const("bytes",_), p) -> let (a,n) = dest_pair p in ("bytes", a,
        Some n)
      | Comb(Const("bytelist",_), p) -> let (a,n) = dest_pair p in ("bytelist",
        a, Some n)
      | _ -> failwith "S2N_PGP_ATOM_TAC: kind" in
    let lem = assoc kind keeps in
    let th0 = match nopt with None -> SPEC e lem | Some n -> SPEC e (SPEC n
      lem) in
    let fh = find (fun th -> match concl th with
        Comb(Comb(f,_),t) -> f = frame && t = s' | _ -> false) (map snd asl) in
    let s = rand(rator(concl fh)) in
    MP_TAC th0 THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN NONOVERLAPPING_TAC;
      ALL_TAC] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(MP (SPECL [s;s'] th) fh)) THEN
    S2N_PGT_UNGUARD THEN S2N_PGP_INST_FRESH vars0 THEN S2N_PGT_UNGUARD THEN
    ASM_REWRITE_TAC[]))];;

(* the tactic for one atom: dispatch on its shape *)
let S2N_PGP_ATOM_ONE keeps vars0 frame (l:term) (regs:term list) : tactic =
  fun (asl,w as g) ->
    if s2n_pgp_is_heap_goal w then S2N_PGP_HEAP_TAC l g
    else if s2n_pgp_is_map_goal w then S2N_PGP_MAP_TAC l regs g
    else if s2n_pgp_mentions_wire w then
      (S2N_PGP_WIRE_SPLIT THEN S2N_PGP_THIN THEN
       S2N_PGP_ATOM_TAC keeps vars0 frame) g
    else (S2N_PGP_THIN THEN S2N_PGP_ATOM_TAC keeps vars0 frame) g;;

(* ----------------------------------------------------------------------- *)
(* The keeping of the atoms across a segment: for each region of the       *)
(* frame of the segment the facts of apartness, the memory facts kept,     *)
(* then the tactic for every atom (dispatching on its shape).  rs lists    *)
(* the regions of the frame with a region that contains each one (big)     *)
(* and a tactic that proves the containment; keeps are the lemmas of       *)
(* s2n_pgc_mk_keep_lemmas for the frame, vars the variables of the         *)
(* statement.                                                              *)
(* ----------------------------------------------------------------------- *)

(* the regions of the frame, as a list term *)
let s2n_pgp_regions_term (rs:(term*term*tactic) list) =
  mk_list(map (fun (x,_,_) -> x) rs,`:int64#num`);;

(* the setup of the goal !s s'. J s /\ C s s' ==> J s': the facts of apartness
   for each region of the frame, then the extra facts (a tactic), then the
   facts that the frame leaves the regions kept *)
let S2N_PGP_KEEP_SETUP (rs:(term*term*tactic) list) (extra:tactic) =
  let regs = map (fun (x,_,_) -> x) rs in
  let l = s2n_pgp_regions_term rs in
  let memkept = mk_comb(mk_comb(mk_comb(rator(rator(rator
    `S2N_PGI_MEMKEPT [(tlsb:int64,36)] s s'`)),l),`s:armstate`),
    `s':armstate`) in
  S2N_PGP_KEPT_PREP THEN
  EVERY (map (fun (x,big,ct) -> S2N_PGP_RS_FACTS x big ct) rs) THEN
  EVERY (map S2N_PGP_SEC_FACT regs) THEN
  extra THEN
  SUBGOAL_THEN memkept ASSUME_TAC THENL
   [S2N_PGP_FRAME_MEMKEPT_TAC; ALL_TAC];;

let S2N_PGP_KEEP_TAC keeps vars frame (rs:(term*term*tactic) list) extra =
  S2N_PGP_KEEP_SETUP rs extra THEN
  REPEAT STRIP_TAC THEN
  S2N_PGP_ATOM_ONE keeps vars frame (s2n_pgp_regions_term rs)
    (map (fun (x,_,_) -> x) rs);;
