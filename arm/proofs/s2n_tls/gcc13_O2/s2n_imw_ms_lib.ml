(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE MESSAGE SEND OF THE WRITE ITERATION OF s2n_negotiate_impl: the        *)
(* library of the lift S2N_IMW_MESSAGE_SEND of                               *)
(* s2n_negotiate_impl_write_spec.ml (statements and definitions in           *)
(* s2n_imw_ms_spec.ml, the proof in s2n_imw_ms_proof.ml): the lemmas about   *)
(* the ghost state, the records and the items of a message in flight (the    *)
(* change_cipher_spec record, a message cut into records, plain and          *)
(* protected), the lemmas on the frame of the callees (a field of the        *)
(* connection that the call keeps), the tables of the suites of TLS 1.3, and *)
(* the tactics that read the invariant (the projection of its parts, the     *)
(* derivation of facts by name, the plan of the instantiation of a callee    *)
(* statement by a lift).                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_msg.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finsend.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_abs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_carve.ml";;

(* ---- generic helpers for the message-send lifts (prefix S2N_IMS_) ----- *)
let ims_has (name:string) (th:thm) : bool =
  try let h,_ = strip_comb(concl th) in fst(dest_const h) = name
  with Failure _ -> false;;

let ims_ghost_eqs asl =
  map snd (filter (fun (_,th) ->
    let c = concl th in
    is_eq c &&
    (match lhand c with
       Comb(Comb(Const("read",_),
                 Comb(Comb(Const(":>",_),Const("memory",_)),_)),
            Var("s",_)) -> is_var (rand c)
     | _ -> false)) asl);;

let ims_norm =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
  REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD];;

(* unfold the invariant of the drivers into its conjuncts (all kept as     *)
(* assumptions, the folded invariant stays)                                 *)
let S2N_IMS_UNFOLD_TAC =
  W(fun (asl,_) ->
    let inv = snd(find (fun (_,th) -> ims_has "s2n_drv_inv" th &&
                                      rand(concl th) = `s:armstate`) asl) in
    let th = REWRITE_RULE[s2n_drv_inv; s2n_drv_core; s2n_drv_mem;
                          s2n_drv_int_core] inv in
    MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

(* project an assumption with head predicate pname by unfolding the defs,   *)
(* normalising the addresses and naming the reads with the ghosts           *)
let S2N_IMS_PROJ_TAC (pname:string) (defs:thm list) =
  W(fun (asl,_) ->
    let gh = ims_ghost_eqs asl in
    let th = snd(find (fun (_,th) -> ims_has pname th) asl) in
    let th' = REWRITE_RULE gh (ims_norm
       (REWRITE_RULE (defs @ [LET_DEF; LET_END_DEF]) th)) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS th'));;

(* the pairwise disjointness of the blocks that the connection owns, the   *)
(* liveness of those and the disjointness of the configuration from them,  *)
(* as facts about the ghost values: the owned list rewritten with the      *)
(* ghost reads and the case facts of the pointers (~(p = word 0), bit 0    *)
(* of the flags bytes). Facts that keep a conditional (blocks about which  *)
(* nothing is known) are dropped.                                           *)
let ims_has_if (th:thm) =
  can (find_term (fun t -> is_cond t)) (concl th);;

let S2N_IMS_OWNED_TAC (cf:goal->thm list) =
  W(fun (asl,w) ->
    let casefacts = cf (asl,w) in
    let gh = ims_ghost_eqs asl in
    let ih = snd(find (fun (_,th) -> ims_has "s2n_int_heap" th) asl) in
    let unf = REWRITE_RULE[s2n_int_heap; s2n_owned; s2n_fp_blk; LET_DEF;
                           LET_END_DEF] ih in
    let facts = CONJUNCTS unf in
    let is_list_of nm th =
      ims_has nm th &&
      (try let l = rand(concl th) in
           true
       with Failure _ -> false) in
    let cand = filter (fun th -> ims_has "PAIRWISE" th || ims_has "ALL" th)
                 facts in
    (* those about the explicit list of the owned blocks *)
    let owned_ones = filter (fun th ->
      let l = rand(concl th) in
      try (let (hd1,_) = dest_cons l in fst(dest_pair hd1) = `conn:int64`)
      with Failure _ -> false) cand in
    let prep th = REWRITE_RULE [SND; ARITH_EQ] (REWRITE_RULE casefacts
                    (REWRITE_RULE gh (ims_norm th))) in
    let expand th =
      CONJUNCTS (prep (REWRITE_RULE[PAIRWISE; ALL] th)) in
    let all_facts = List.concat (map expand owned_ones) in
    let good = filter (fun th -> not (ims_has_if th)) all_facts in
    (* the configuration is live *)
    let cfgmem = filter (fun th -> ims_has "MEM" th) facts in
    MAP_EVERY ASSUME_TAC (good @ map (fun th -> REWRITE_RULE gh th) cfgmem));;

(* finding assumptions by their exact conclusion, deriving facts *)
let ims_find (tm:term) ((asl,_):goal) : thm =
  try snd(find (fun (_,th) -> concl th = tm) asl)
  with Failure _ -> failwith ("ims_find: " ^ string_of_term tm);;

let ims_derive (f:goal -> thm) : tactic = fun g -> ASSUME_TAC (f g) g;;

(* the implication p ==> q (found) applied to p (found) *)
let ims_mp (imp:term) (ant:term) (g:goal) : thm =
  MP (ims_find imp g) (ims_find ant g);;

let ims_conjs (th:thm) = CONJUNCTS th;;

let ims_split_tac (f:goal -> thm) : tactic = fun g ->
  MAP_EVERY ASSUME_TAC (CONJUNCTS (f g)) g;;

let S2N_IMS_BIT0_W3 = prove
 (`!ofl:byte. ofl = word 3 ==> bit 0 ofl /\ bit 1 ofl`,
  GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC(DEPTH_CONV BIT_WORD_CONV)
    THEN
  REWRITE_TAC[]);;

(* word((pc + a) + b) = word(pc + c): the shape of image addresses *)
let ims_pcnorm =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV) o
  REWRITE_RULE[GSYM WORD_ADD; GSYM ADD_ASSOC];;

let S2N_IMS_MX0 = prove
 (`!mfl htype. s2n_record_writev_payload_gcc13_O2 mfl (word 0) htype =
               MIN (val mfl) 16384`,
  REWRITE_TAC[s2n_record_writev_payload_gcc13_O2;
              s2n_record_max_write_payload_gcc13_O2]);;

(* EX (contained b) regions and the no-wrap fact of a live block b *)
let ims_ex_region (b:term) (g:goal) : thm =
  let am = ims_find `allocator_model (regions:(int64#num)list) align
            (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
            (alloc:H->num->int64#H) (free:H->int64->H)` g in
  let hr = ims_find `(heap_repr:H->armstate->bool) (h:H) s` g in
  let mem = ims_find
    (mk_comb(mk_comb(`MEM:(int64#num)->(int64#num)list->bool`,b),
                              `(live:H->(int64#num)list) (h:H)`)) g in
  MATCH_MP S2N_IMW_LIVE_REGION (CONJ am (CONJ hr mem));;

let ims_nowrap (b:term) (g:goal) : thm =
  let ex = ims_ex_region b g in
  let allr = ims_find `ALL (\(a:int64,n:num). val a + n < 2 EXP 64)
                        (regions:(int64#num)list)` g in
  MATCH_MP S2N_HSL_EX_NOWRAP (CONJ ex allr);;

(* ---- a prover of disjointness atoms from the assumptions --------------- *)
(* nonoverlapping A B from: an assumption (either order); A inside a region *)
(* of the allocator and B apart from all of them; A (or B) contained in Z   *)
(* with the atom for Z; the arithmetic of NONOVERLAPPING_TAC                *)

let ims_nov_sym (th:thm) : thm =
  let c = concl th in
  let a = rand(rator c) and b = rand c in
  EQ_MP (SPECL [a;b] S2N_HSL_NONOV_SYM) th;;

let ims_dest_nov (c:term) =
  try
    let h,args = strip_comb c in
    if fst(dest_const h) = "nonoverlapping" && length args = 2
    then Some(el 0 args, el 1 args) else None
  with Failure _ -> None;;

let ims_dest_cont (c:term) =
  try
    let h,args = strip_comb c in
    if fst(dest_const h) = "contained" && length args = 2
    then Some(el 0 args, el 1 args) else None
  with Failure _ -> None;;

(* ALL (nonoverlapping R) regions  ->  R *)
let ims_dest_all_regions (c:term) =
  try
    let h,args = strip_comb c in
    if fst(dest_const h) = "ALL" && length args = 2 &&
       rand c = `regions:(int64#num)list`
    then let p = el 0 args in
         let hp,pargs = strip_comb p in
         if fst(dest_const hp) = "nonoverlapping" && length pargs = 1
         then Some(el 0 pargs) else None
    else None
  with Failure _ -> None;;

let ims_dest_ex_regions (c:term) =
  try
    let h,args = strip_comb c in
    if fst(dest_const h) = "EX" && length args = 2 &&
       rand c = `regions:(int64#num)list`
    then let p = el 0 args in
         let hp,pargs = strip_comb p in
         if fst(dest_const hp) = "contained" && length pargs = 1
         then Some(el 0 pargs) else None
    else None
  with Failure _ -> None;;

let rec ims_nov_prove (asl:(string*thm) list) (depth:int) (a:term) (b:term)
    : thm =
  let ths = map snd asl in
  let tm = mk_comb(mk_comb(`nonoverlapping:(int64#num)->(int64#num)->bool`,
                           a),b) in
  (* 1. direct *)
  try find (fun th -> concl th = tm) ths with Failure _ ->
  try ims_nov_sym (find (fun th ->
        concl th =
          mk_comb(mk_comb(`nonoverlapping:(int64#num)->(int64#num)->bool`,
                                 b),a)) ths)
  with Failure _ ->
  (* 2. inside a region of the allocator, the other apart from all *)
  let allr x = exists (fun th -> ims_dest_all_regions (concl th) = Some x) ths
    in
  let exr x = try Some(find (fun th -> ims_dest_ex_regions (concl th) = Some x)
    ths)
              with Failure _ -> None in
  let allth x = find (fun th -> ims_dest_all_regions (concl th) = Some x) ths
    in
  (match exr a with
     Some e when allr b ->
       MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ e (allth b))
   | _ ->
  (match exr b with
     Some e when allr a ->
       ims_nov_sym (MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ e (allth a)))
   | _ ->
  if depth <= 0 then failwith "ims_nov_prove: depth" else
  (* 3. containment *)
  let conts = filter_map (fun th ->
    match ims_dest_cont (concl th) with
      Some(x,z) -> Some(x,z,th) | None -> None) ths in
  let try_cont () =
    tryfind (fun (x,z,cth) ->
      if x = a && z <> a then
        let nz = ims_nov_prove asl (depth-1) b z in
        MATCH_MP CONTAINED_NONOVERLAPPING (CONJ cth nz)
      else failwith "no") conts in
  let try_cont' () =
    tryfind (fun (x,z,cth) ->
      if x = b && z <> b then
        let nz = ims_nov_prove asl (depth-1) a z in
        ims_nov_sym (MATCH_MP CONTAINED_NONOVERLAPPING (CONJ cth nz))
      else failwith "no") conts in
  (try try_cont () with Failure _ -> try_cont' ())))
and filter_map f l = match l with
    [] -> []
  | x::xs -> (match (try Some(f x) with Failure _ -> None) with
                Some(Some y) -> y :: filter_map f xs
              | _ -> filter_map f xs);;

let IMS_NOV_ATOM_TAC : tactic = fun (asl,w) ->
  match ims_dest_nov w with
    Some(a,b) ->
      (try ACCEPT_TAC (ims_nov_prove asl 3 a b) (asl,w)
       with Failure _ ->
         (* the static objects named by variables: rewrite with their
            addresses *)
         let eqs = filter (fun th -> let c = concl th in
           is_eq c && (let l = lhand c in l = `cs:int64` || l = `ra:int64` || l
             = `c:int64`))
           (map snd asl) in
         (REWRITE_TAC eqs THEN NONOVERLAPPING_TAC) (asl,w))
  | None -> failwith "IMS_NOV_ATOM_TAC: not a nonoverlapping atom";;

let S2N_IMS_ALL_NOV_CONTAINED = prove
 (`!(x:int64#num) (y:int64#num) (l:(int64#num)list).
     contained x y /\ ALL (nonoverlapping y) l ==> ALL (nonoverlapping x) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `y:int64#num` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_IMS_NOV_NE = prove
 (`!(a:int64) (b:int64) m n.
     0 < m /\ 0 < n /\ nonoverlapping (a,m) (b,n) ==> ~(a = b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING] THEN STRIP_TAC THEN
  ASM_CASES_TAC `a:int64 = b` THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `0`] o REWRITE_RULE[NOT_EXISTS_THM] o
                check (fun th -> is_neg(concl th))) THEN
  ASM_REWRITE_TAC[]);;

(* ~(a = b) for the pointers of two blocks from their disjointness *)
let IMS_NE_TAC : tactic = fun (asl,w) ->
  let a,b = dest_eq(dest_neg w) in
  let ths = map snd asl in
  let cand = ref None in
  List.iter (fun th ->
    match ims_dest_nov (concl th) with
      Some(p,q) ->
        (try
          let (pa,pm) = dest_pair p and (qa,qm) = dest_pair q in
          if pa = a && qa = b then cand := Some(th,pm,qm,false)
          else if pa = b && qa = a then cand := Some(th,pm,qm,true)
         with Failure _ -> ())
    | None -> ()) ths;
  match !cand with
    None -> failwith "IMS_NE_TAC: no fact"
  | Some(th,pm,qm,sw) ->
      let th' = if sw then ims_nov_sym th else th in
      let (m,n) = if sw then (qm,pm) else (pm,qm) in
      (MATCH_MP_TAC S2N_IMS_NOV_NE THEN MAP_EVERY EXISTS_TAC [m;n] THEN
       CONJ_TAC THENL
        [FIRST[ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
         CONJ_TAC THENL
          [FIRST[ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]; ACCEPT_TAC th']])
      (asl,w);;

(* ALL (nonoverlapping x) (s2n_hsee_carves bl regions) for the regions x of *)
(* the statement: a block of bl, a region apart from the regions of the     *)
(* allocator, or a region contained in one of these                          *)
let rec ims_all_carved (asl:(string*thm) list) (bl:term) (depth:int)
    (x:term) : thm =
  let ths = map snd asl in
  let n0 = find (fun th -> concl th =
    `ALL (nonoverlapping (word 0:int64,1)) (regions:(int64#num)list)`) ths in
  let ok = find (fun th -> concl th = mk_comb(`s2n_hsee_carves_ok`,bl)) ths in
  let goal_tm =
    mk_comb(mk_comb(`ALL:((int64#num)->bool)->(int64#num)list->bool`,
     mk_comb(`nonoverlapping:(int64#num)->(int64#num)->bool`,x)),
     list_mk_icomb "s2n_hsee_carves" [bl;`regions:(int64#num)list`]) in
  try find (fun th -> concl th = goal_tm) ths with Failure _ ->
  let bls = dest_list bl in
  if mem x bls then
    let mem_th =
      prove(mk_comb(mk_comb(`MEM:(int64#num)->(int64#num)list->bool`,x),bl),
                       REWRITE_TAC[MEM; PAIR_EQ] THEN CONV_TAC TAUT) in
    MATCH_MP S2N_HSEE_CARVES_BLOCK (CONJ n0 (CONJ ok mem_th))
  else
  (try
    let allr = find (fun th -> ims_dest_all_regions (concl th) = Some x) ths in
    MATCH_MP S2N_HSEE_CARVES_APART (CONJ n0 (CONJ ok allr))
  with Failure _ ->
    if depth <= 0 then failwith "ims_all_carved" else
    tryfind (fun th ->
      match ims_dest_cont (concl th) with
        Some(a,y) when a = x && y <> x ->
          MATCH_MP S2N_IMS_ALL_NOV_CONTAINED
            (CONJ th (ims_all_carved asl bl (depth-1) y))
      | _ -> failwith "no") ths);;

let IMS_ATOM_TAC (bl:term) : tactic = fun (asl,w) ->
  match ims_dest_nov w with
    Some(a,b) ->
      (try ACCEPT_TAC (ims_nov_prove asl 3 a b) (asl,w)
       with Failure _ ->
         (* the static objects named by variables: rewrite with their
            addresses *)
         let eqs = filter (fun th -> let c = concl th in
           is_eq c && (let l = lhand c in l = `cs:int64` || l = `ra:int64` || l
             = `c:int64`))
           (map snd asl) in
         (REWRITE_TAC eqs THEN NONOVERLAPPING_TAC) (asl,w))
  | None ->
      (try
        let h,args = strip_comb w in
        if fst(dest_const h) = "ALL" && length args = 2 then
          let p = el 0 args in
          let hp,pargs = strip_comb p in
          if fst(dest_const hp) = "nonoverlapping" && length pargs = 1 then
            ACCEPT_TAC (ims_all_carved asl bl 3 (el 0 pargs)) (asl,w)
          else failwith "IMS_ATOM_TAC: shape"
        else failwith "IMS_ATOM_TAC: shape"
      with Failure m -> failwith ("IMS_ATOM_TAC: " ^ m));;

let IMS_ALLLIST_TAC (bl:term) : tactic =
  REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE] THEN REPEAT CONJ_TAC THEN
  IMS_ATOM_TAC bl;;

let S2N_IMS_WORD_NE0 = prove
 (`!pc k. 0 < pc + k /\ pc + k < 2 EXP 64 ==> ~(word(pc + k):int64 = word 0)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `word(pc + k):int64 = word 0` THENL [ALL_TAC;
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; VAL_WORD_0; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT] THEN ASM_ARITH_TAC);;

(* the local above the stack pointer is apart from a window below it *)
let S2N_IMS_WORD_LEMMA = prove
 (`!(sp:int64) w k i j.
     word_add (word_sub sp (word w)) (word i) =
     word_add (word_add sp (word k)) (word j)
     ==> (word i:int64) = word (w + k + j)`,
  CONV_TAC WORD_RULE);;

let S2N_IMS_STACK_LOCAL = prove
 (`!(sp:int64) w k. w + k + 4 <= 2 EXP 64
    ==> nonoverlapping (word_sub sp (word w),w) (word_add sp (word k),4)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_IMS_WORD_LEMMA) THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `i MOD 2 EXP 64 = i` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(w + k + j) MOD 2 EXP 64 = w + k + j` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_IMS_STK_ABOVE = prove
 (`!(sp:int64) w.
     0 < w /\ w <= val sp /\
     nonoverlapping (word_sub sp (word w),w) (word 0:int64,4096)
     ==> w + 4096 <= val sp`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `w + 4096 <= val(sp:int64)` THENL [ASM_REWRITE_TAC[]; ALL_TAC]
    THEN
  UNDISCH_TAC `nonoverlapping (word_sub sp (word w),w) (word 0:int64,4096)`
    THEN
  REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`0`; `val(sp:int64) - w`]) THEN
  SUBGOAL_THEN `word_sub (sp:int64) (word w) = word(val sp - w)` ASSUME_TAC
    THENL
   [MP_TAC(ISPECL [`val(sp:int64)`; `w:num`]
            (INST_TYPE [`:64`,`:N`] WORD_SUB)) THEN
    ASM_REWRITE_TAC[WORD_VAL] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[WORD_ADD_0; WORD_ADD_ASSOC] THEN
  ASM_ARITH_TAC);;

(* ---- bits of the flags word of the connection --------------------------- *)
let S2N_IMS_ODD_MOD256 = prove
 (`!q. ODD(q DIV 2) <=> ODD((q MOD 256) DIV 2)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`q:num`; `256`] DIVISION) THEN ANTS_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `a = q DIV 256` THEN ABBREV_TAC `b = q MOD 256` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `q DIV 2 = 128 * a + b DIV 2` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ODD_ADD; ODD_MULT] THEN CONV_TAC(DEPTH_CONV NUM_ODD_CONV) THEN
  REWRITE_TAC[]);;

let S2N_IMS_BIT_NUM = prove
 (`!x. ODD(x DIV 131072) <=> ODD(((x DIV 65536) MOD 256) DIV 2)`,
  GEN_TAC THEN
  SUBGOAL_THEN `x DIV 131072 = (x DIV 65536) DIV 2` SUBST1_TAC THENL
   [REWRITE_TAC[DIV_DIV] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MATCH_ACCEPT_TAC S2N_IMS_ODD_MOD256);;

let S2N_IMS_BIT17 = prove
 (`!(a:int64) (s:armstate).
    bit 17 (read (memory :> bytes32 a) s) <=>
    bit 1 (read (memory :> bytes8 (word_add a (word 2))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_HSL_READ_BYTES32; S2N_HSL_READ_BYTES8;
              READ_COMPONENT_COMPOSE; BIT_VAL; VAL_WORD;
              DIMINDEX_32; DIMINDEX_8] THEN
  SPEC_TAC(`read memory (s:armstate)`,`m:int64->byte`) THEN GEN_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `4`; `2`; `m:int64->byte`] READ_BYTES_DIV) THEN
  MP_TAC(ISPECL [`word_add a (word 2):int64`; `2`; `1`; `m:int64->byte`]
         READ_BYTES_MOD) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `read (bytes(a:int64,4)) (m:int64->byte)` S2N_IMS_BIT_NUM) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `read (bytes(a:int64,4)) (m:int64->byte) MOD 4294967296 =
                read (bytes(a,4)) m` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPECL [`a:int64`; `4`; `m:int64->byte`] READ_BYTES_BOUND) THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `read (bytes(word_add a (word 2):int64,1)) (m:int64->byte)
                MOD 256 = read (bytes(word_add a (word 2),1)) m` SUBST1_TAC
   THENL
   [MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPECL [`word_add a (word 2):int64`; `1`; `m:int64->byte`]
           READ_BYTES_BOUND) THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[]);;

let S2N_IMS_ODD_MOD256_4 = prove
 (`!q. ODD(q DIV 4) <=> ODD((q MOD 256) DIV 4)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`q:num`; `256`] DIVISION) THEN ANTS_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `a = q DIV 256` THEN ABBREV_TAC `b = q MOD 256` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `q DIV 4 = 64 * a + b DIV 4` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ODD_ADD; ODD_MULT] THEN CONV_TAC(DEPTH_CONV NUM_ODD_CONV) THEN
  REWRITE_TAC[]);;

let S2N_IMS_BIT2 = prove
 (`!(a:int64) (s:armstate).
    bit 2 (read (memory :> bytes32 a) s) <=>
    bit 2 (read (memory :> bytes8 a) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_HSL_READ_BYTES32; S2N_HSL_READ_BYTES8;
              READ_COMPONENT_COMPOSE; BIT_VAL; VAL_WORD;
              DIMINDEX_32; DIMINDEX_8] THEN
  SPEC_TAC(`read memory (s:armstate)`,`m:int64->byte`) THEN GEN_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `4`; `1`; `m:int64->byte`] READ_BYTES_MOD) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `read (bytes(a:int64,4)) (m:int64->byte) MOD 4294967296 =
                read (bytes(a,4)) m` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPECL [`a:int64`; `4`; `m:int64->byte`] READ_BYTES_BOUND) THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[MOD_MOD_REFL] THEN MATCH_ACCEPT_TAC S2N_IMS_ODD_MOD256_4);;

let S2N_IMS_VAL_SUB32 = prove
 (`!x y:int32. val y <= val x ==> val(word_sub x y) = val x - val y`,
  SIMP_TAC[VAL_WORD_SUB_CASES]);;

let S2N_IMS_CFG_FACTS = prove
 (`!pc (conn:int64) (s:armstate).
     s2n_cfg_ok pc conn s
     ==> read (memory :> bytes32
           (word_add (read (memory :> bytes64 (word_add conn (word 8))) s)
                     (word 500))) s = word 0 /\
         ~bit 1 (read (memory :> bytes8
           (read (memory :> bytes64 (word_add conn (word 8))) s)) s) /\
         ~bit 2 (read (memory :> bytes8 conn) s) /\
         ~bit 1 (read (memory :> bytes8 (word_add conn (word 2))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  ASM_REWRITE_TAC[WORD_ADD_0]);;

(* slot facts of the environment for the message-send callees *)
let ims_env_slots_stmt =
 `!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + 1046728))) s =
         imp "EVP_AEAD_CTX_seal" /\
         read (memory :> bytes64(word(pc + 1047304))) s = imp "malloc" /\
         read (memory :> bytes64(word(pc + 1047736))) s = imp "free" /\
         read (memory :> bytes64(word(pc + 1048016))) s = imp "memset" /\
         read (memory :> bytes64(word(pc + 1047848))) s = imp "memmove" /\
         read (memory :> bytes64(word(pc + 1048336))) s =
         word(pc + 1017784) /\
         read (memory :> bytes64(word(pc + 1048344))) s =
         word(pc + 1221748) /\
         read (memory :> bytes64(word(pc + 1017800))) s =
         word(pc + 230320) /\
         read (memory :> bytes64(word(pc + 1029728))) s =
         word(pc + 1017784)`;;

let S2N_IMS_ENV_SLOTS = prove(ims_env_slots_stmt,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MP_TAC(end_itlist CONJ
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [1046728; 1047304; 1047736; 1048016;
                                  1047848; 1048336; 1048344; 1017800;
                                  1029728]) th))
    else NO_TAC) THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[]);;

let ims_env_static_stmt =
 `!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64(word(pc + 1147128))) s =
         word(pc + 615568) /\
         read (memory :> bytes64(word(pc + 1147136))) s =
         word(pc + 614768) /\
         read (memory :> bytes8(word(pc + 1221906))) s = word 1 /\
         read (memory :> bytes64(word(pc + 1067256))) s =
         word(pc + 1029728) /\
         read (memory :> bytes32(word(pc + 1029736))) s = word 0 /\
         read (memory :> bytes32(word(pc + 1029740))) s = word 0`;;

let S2N_IMS_ENV_STATIC = prove(ims_env_static_stmt,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_env; s2n_lib_static; s2n_lib_init] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  ASM_REWRITE_TAC[]);;

(* the items of a trace followed by the change_cipher_spec record of the     *)
(* server: the items of the trace, with the open run closed, and the record *)
let S2N_IMS_ITEMS_CCS = prove
 (`!(tr:tls_ev list) b d.
     tls_items b d (APPEND tr [EvCcs F]) =
     APPEND (tls_items b d tr) [ItCcs]`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[APPEND; tls_items; tls_flush] THEN REPEAT GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[APPEND; APPEND_NIL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:bool`; `d:byte list`] THEN
  STRUCT_CASES_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THENL
   [ALL_TAC; ALL_TAC] THEN
  REWRITE_TAC[APPEND; tls_items] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]));;

(* the records of the items of a trace, then the change_cipher_spec record   *)
let S2N_IMS_RO_CCS = prove
 (`!(ro:tls_rec list) (its:tls_item list) part.
     tls_ro_ok F its ro
     ==> tls_ro_ok part (APPEND its [ItCcs])
           (APPEND ro [TlsRec (word 20) [word 1] F])`,
  LIST_INDUCT_TAC THENL
   [X_GEN_TAC `its:tls_item list` THEN
    STRUCT_CASES_TAC(ISPEC `its:tls_item list` list_CASES) THENL
     [REWRITE_TAC[APPEND; tls_ro_ok] THEN REPEAT STRIP_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `part:bool` THEN
    STRUCT_CASES_TAC(SPEC `h:tls_item` (cases "tls_item")) THEN
    REWRITE_TAC[tls_ro_ok];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`its:tls_item list`; `part:bool`] THEN
  STRUCT_CASES_TAC(ISPEC `its:tls_item list` list_CASES) THENL
   [REWRITE_TAC[tls_ro_ok]; ALL_TAC] THEN
  STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
  STRUCT_CASES_TAC(SPEC `h':tls_item` (cases "tls_item")) THEN
  REWRITE_TAC[APPEND; tls_ro_ok] THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_item list`; `part:bool`]) THEN
    ASM_REWRITE_TAC[] THEN TRY(ASM_MESON_TAC[]);
    SPEC_TAC(`tls_strip a1 a1'`,`ob:(byte list)option`) THEN
    GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `ob:(byte list)option` (cases "option")) THEN
    REWRITE_TAC[tls_opt_all] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(if a = [] then t' else CONS (ItRun a0' a)
      t'):tls_item list`; `part:bool`]) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
      (try fst(dest_const(fst(strip_comb(concl th)))) = "tls_ro_ok" with
        Failure _ -> false) &&
      can (find_term is_cond) (concl th))) THEN
    ASM_CASES_TAC `a:byte list = []` THEN ASM_REWRITE_TAC[APPEND] THEN
    TRY(CONV_TAC TAUT)]);;

(* the bytes of a list of records, from a given number of protected ones    *)
let S2N_IMS_WIRE_APPEND = prove
 (`!P c ss msh (ro:tls_rec list) rs sn.
     tls_wire_out P c ss msh sn (APPEND ro rs) =
     APPEND (tls_wire_out P c ss msh sn ro)
            (tls_wire_out P c ss msh (sn + LENGTH(FILTER tls_rec_prot ro))
              rs)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[APPEND; tls_wire_out; FILTER; LENGTH; ADD_CLAUSES];
    ALL_TAC] THEN
  GEN_TAC THEN X_GEN_TAC `sn:num` THEN
  STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[APPEND; tls_wire_out; FILTER; tls_rec_prot] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[APPEND_ASSOC; LENGTH; ADD1; GSYM ADD_ASSOC] THEN
  REWRITE_TAC[ADD_AC]);;

let S2N_IMS_WITH_FIELDS = prove
 (`!g ro' S'.
     tls_g_ss (s2n_ims_with g ro' S') = tls_g_ss g /\
     tls_g_tr (s2n_ims_with g ro' S') = tls_g_tr g /\
     tls_g_fl (s2n_ims_with g ro' S') = tls_g_fl g /\
     tls_g_ri (s2n_ims_with g ro' S') = tls_g_ri g /\
     tls_g_ro (s2n_ims_with g ro' S') = ro' /\
     tls_g_R (s2n_ims_with g ro' S') = tls_g_R g /\
     tls_g_rest (s2n_ims_with g ro' S') = tls_g_rest g /\
     tls_g_S (s2n_ims_with g ro' S') = S' /\
     tls_g_inp (s2n_ims_with g ro' S') = tls_g_inp g`,
  REWRITE_TAC[s2n_ims_with; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri;
              tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp]);;

let S2N_IMS_WIRE_WITH = prove
 (`!P g ro' S'. tls_g_wire P (s2n_ims_with g ro' S') =
                tls_srv_wire P (APPEND (tls_g_tr g) (tls_g_fl g))
                  (tls_g_ss g) ro'`,
  REWRITE_TAC[tls_g_wire; S2N_IMS_WITH_FIELDS]);;

let S2N_IMS_HB_WITH = prove
 (`!g ro' S'. tls_g_hb (s2n_ims_with g ro' S') = tls_g_hb g`,
  REWRITE_TAC[tls_g_hb; S2N_IMS_WITH_FIELDS]);;

let S2N_IMS_INV_WITH = prove
 (`!P cfg g ro' S'.
     tls_inv_abs P cfg g /\
     tls_ro_ok (~(tls_g_fl g = [])) (tls_items T [] (APPEND (tls_g_tr g)
                                                      (tls_g_fl g))) ro' /\
     tls_is_prefix S' (tls_srv_wire P (APPEND (tls_g_tr g) (tls_g_fl g))
                         (tls_g_ss g) ro')
     ==> tls_inv_abs P cfg (s2n_ims_with g ro' S')`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_srv_view; S2N_IMS_WITH_FIELDS] THEN
  STRIP_TAC THEN EXISTS_TAC `st:tls_server_state` THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`R0:byte list`; `hb:byte list`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_IMS_READS_WITH = prove
 (`!P cfg g ro' S'. tls_srv_reads P cfg (s2n_ims_with g ro' S') <=>
                    tls_srv_reads P cfg g`,
  REWRITE_TAC[tls_srv_reads; tls_in_wait; S2N_IMS_WITH_FIELDS]);;

let S2N_IMS_HEAD_WITH = prove
 (`!P cfg g ro' S'.
     tls_head_ok P cfg g /\ tls_is_prefix (tls_g_S g) S'
     ==> tls_head_ok P cfg (s2n_ims_with g ro' S')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `tls_head_ok P cfg g` THEN
  REWRITE_TAC[tls_head_ok; S2N_IMS_WITH_FIELDS; S2N_IMS_READS_WITH] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISJ2_TAC THEN MATCH_MP_TAC TLS_SRV_EXIT_MONO_PREFIX THEN
    MAP_EVERY EXISTS_TAC [`tls_g_R g`; `tls_g_S g`] THEN
    ASM_REWRITE_TAC[TLS_IS_PREFIX_REFL]]);;

let S2N_IMS_ADV_WITH = prove
 (`!g ro' S'.
     tls_is_prefix (tls_g_S g) S' /\ tls_is_prefix (tls_g_ro g) ro'
     ==> tls_adv g (s2n_ims_with g ro' S')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_adv; S2N_IMS_WITH_FIELDS; TLS_IS_PREFIX_REFL] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `0` THEN
  REWRITE_TAC[LE_0; SUB_LIST_CLAUSES; APPEND_NIL; SUB_0; SUB_LIST_LENGTH]);;

let S2N_IMS_STEP_FAILED = prove
 (`!P cfg fr fw g ro' S'.
     tls_inv_abs P cfg g /\ tls_inv_abs P cfg (s2n_ims_with g ro' S') /\
     tls_is_prefix (tls_g_S g) S' /\ tls_is_prefix (tls_g_ro g) ro'
     ==> tls_step P cfg fr fw g (s2n_ims_with g ro' S') OcFailed`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[TLS_STEP_ADV] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IMS_ADV_WITH THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC TLS_FAILED_OF_INV THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_IMS_STEP_BLOCKED = prove
 (`!P cfg fr fw g ro' S'.
     ~fw /\ tls_inv_abs P cfg g /\ tls_inv_abs P cfg (s2n_ims_with g ro' S') /\
     tls_is_prefix (tls_g_S g) S' /\ tls_is_prefix (tls_g_ro g) ro' /\
     ~(S' = tls_srv_wire P (APPEND (tls_g_tr g) (tls_g_fl g)) (tls_g_ss g) ro')
     ==> tls_step P cfg fr fw g (s2n_ims_with g ro' S') OcBlockedWrite`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[TLS_STEP_ADV; tls_oc_post]
    THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IMS_ADV_WITH THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[S2N_IMS_WITH_FIELDS; S2N_IMS_WIRE_WITH]]);;

let S2N_IMS_MID = prove
 (`!g ro' S' e.
     tls_g_fl g = [e] /\ ((?m. e = EvMsg F m) \/ e = EvCcs F) /\
     tls_is_prefix (tls_g_S g) S' /\ tls_is_prefix (tls_g_ro g) ro'
     ==> s2n_imw_mid g (s2n_ims_with g ro' S')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_imw_mid; S2N_IMS_WITH_FIELDS] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `e:tls_ev` THEN ASM_REWRITE_TAC[] THEN
  TRY(MESON_TAC[]));;

(* the bytes of the records after the change_cipher_spec record *)
let S2N_IMS_CCS_NEW = prove
 (`!P (cfg:tls_cfg) g S'.
     tls_g_fl g = [EvCcs F] /\
     tls_ro_ok F (tls_items T [] (tls_g_tr g)) (tls_g_ro g)
     ==> tls_ro_ok (~(tls_g_fl g = []))
           (tls_items T [] (APPEND (tls_g_tr g) (tls_g_fl g)))
           (APPEND (tls_g_ro g) [TlsRec (word 20) [word 1] F]) /\
         tls_g_wire P (s2n_ims_with g
           (APPEND (tls_g_ro g) [TlsRec (word 20) [word 1] F]) S') =
         APPEND (tls_g_wire P g) (tls_plain (word 20) [word 1])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[NOT_CONS_NIL; S2N_IMS_ITEMS_CCS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IMS_RO_CCS THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[S2N_IMS_WIRE_WITH; tls_g_wire; tls_srv_wire;
                S2N_IMS_WIRE_APPEND] THEN
    REWRITE_TAC[tls_wire_out; APPEND_NIL]]);;

let S2N_IMS_MISC_SPLIT = prove
 (`!(conn:int64) (g:tls_ghost) (s:armstate).
     s2n_int_misc conn g s <=> s2n_ims_misc conn g s /\ s2n_ims_wbo conn g s`,
  REWRITE_TAC[s2n_int_misc; s2n_ims_misc; s2n_ims_wbo; LET_DEF; LET_END_DEF]
    THEN CONV_TAC TAUT);;

let S2N_IMS_BUFS_SPLIT = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate).
     s2n_int_bufs conn live h s <=>
     s2n_ims_bufs conn live h s /\
     s2n_int_stuffer (word_add conn (word s2n_connection__out)) live h s /\
     s2n_int_stuffer (word_add conn (word s2n_connection__handshake__io))
       live h s`,
  REWRITE_TAC[s2n_int_bufs; s2n_ims_bufs; ALL] THEN CONV_TAC TAUT);;

let S2N_IMS_OUT_SPLIT = prove
 (`!pc conn (live:H->(int64#num)list) (h:H) g s.
     s2n_int_out pc conn live h g s <=>
     s2n_ims_outk conn live h g s /\ s2n_ims_outi pc conn s`,
  REWRITE_TAC[s2n_int_out; s2n_ims_outk; s2n_ims_outi; LET_DEF;
              LET_END_DEF] THEN CONV_TAC TAUT);;

let S2N_IMS_INV_SPLIT = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s <=>
     tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\
     (tls_g_fl g = [] ==> tls_g_S g = tls_g_wire P g) /\
     s2n_ims_rest pc imp hs12 sm12 pkv ka kl mds mdr kv P cfg
       conn recvf sendf rctx sctx live h g s /\
     s2n_ims_keep pc P conn io iol inpf outpf ka kl blkv aeadv cipv
       live h g s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_inv; s2n_drv_core; s2n_drv_int_core; s2n_ims_rest;
              s2n_ims_keep; S2N_IMS_MISC_SPLIT; S2N_IMS_BUFS_SPLIT;
              S2N_IMS_OUT_SPLIT] THEN
  CONV_TAC TAUT);;

(* the plan of a lift of a message_send statement: from the conjuncts of the *)
(* precondition of the callee statement `read C s = v` (v a variable of the  *)
(* statement, not in the explicit table) the ghost introductions in the      *)
(* order of the conjuncts, and the instantiation of the variables (the       *)
(* terms of the table are in the names of the lift; one simultaneous         *)
(* substitution)                                                             *)

let ims_plan (stmt:term) (explicit:(string*term) list)
             (rename:(string*string) list) =
  let vs, body = strip_forall stmt in
  let _, conc = dest_imp body in
  let _, args = strip_comb conc in
  let pre = el 1 args in
  let sv, pb = dest_abs pre in
  let conjs = conjuncts pb in
  let var_named n = find (fun v -> fst(dest_var v) = n) vs in
  let sigma = ref (map (fun (n,t) -> (t, var_named n)) explicit) in
  let steps = ref [] in
  let rec proc c =
    if is_imp c then List.iter proc (conjuncts (rand c))
    else if is_eq c then begin
      let l,r = dest_eq c in
      if is_var r && mem r vs &&
         not (can (assoc (fst(dest_var r))) explicit) &&
         (try fst(dest_const(rator(rator l))) = "read" with _ -> false) &&
         rand l = sv then begin
        let n = fst(dest_var r) in
        let gname = try assoc n rename with Failure _ -> n in
        let gv = mk_var(gname, type_of r) in
        let rd = vsubst !sigma (rator l) in
        steps := !steps @ [gv, rd];
        sigma := (gv, r) :: !sigma
      end
    end in
  List.iter proc conjs;
  let inst = map (fun v -> vsubst !sigma v) vs in
  vs, !steps, inst;;

(* word((pc + a) + b) = word(pc + c) for numerals a, b (the form of the     *)
(* addresses of the image after pc-relative loads)                           *)
let ims_pc_conv : conv = fun tm ->
  match tm with
    Comb(wd, Comb(Comb(pl, Comb(Comb(pl',pcv),a)),b))
      when pcv = `pc:num` && is_numeral a && is_numeral b &&
           (try fst(dest_const wd) = "word" with Failure _ -> false) ->
        let c = mk_numeral(Num.add_num (dest_numeral a) (dest_numeral b)) in
        let eq = ARITH_RULE
          (mk_eq(mk_comb(mk_comb(pl,mk_comb(mk_comb(pl',pcv),a)),b),
                 mk_comb(mk_comb(pl,pcv),c))) in
        AP_TERM wd eq
  | _ -> failwith "ims_pc_conv";;

let ims_norm_thm th =
  CONV_RULE(DEPTH_CONV ims_pc_conv)
   (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
     (REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] th));;

let ims_norm_tm tm =
  try rhs(concl((REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
                 DEPTH_CONV NUM_ADD_CONV THENC DEPTH_CONV ims_pc_conv) tm))
  with Failure _ -> tm;;

(* ---- small lemmas copied or adapted for the message send lifts --------- *)
let S2N_IMS_SUB_LIST_APR = prove
 (`!(S0:A list) out m k.
     SUB_LIST(LENGTH S0 + m,k) (APPEND S0 out) = SUB_LIST(m,k) out`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; LENGTH; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_IMS_SUB_LIST_AP0 = prove
 (`!(S0:A list) out k.
     SUB_LIST(LENGTH S0,k) (APPEND S0 out) = SUB_LIST(0,k) out`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`S0:A list`; `out:A list`; `0`; `k:num`]
               S2N_IMS_SUB_LIST_APR) THEN
  REWRITE_TAC[ADD_CLAUSES]);;

let S2N_IMS_WIRE_SPLIT = prove
 (`!P cfg g. tls_inv_abs P cfg g
             ==> APPEND (tls_g_S g) (tls_g_out P g) = tls_g_wire P g`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_IMW_S_PREFIX_WIRE) THEN
  REWRITE_TAC[tls_is_prefix; tls_g_out] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:byte list` (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[LENGTH_APPEND; ADD_SUB2; S2N_IMS_SUB_LIST_AP0;
    SUB_LIST_LENGTH]);;

let S2N_IMS_OUT_FULL = prove
 (`!P g. tls_g_S g = tls_g_wire P g ==> tls_g_out P g = []`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> REWRITE_TAC[tls_g_out; SYM th]) THEN
  REWRITE_TAC[SUB_REFL; SUB_LIST_CLAUSES]);;

let S2N_IMS_SUB_PREFIX = prove
 (`!(l:A list) m. tls_is_prefix (SUB_LIST(0,m) l) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_is_prefix] THEN
  MP_TAC(ISPECL [`l:A list`; `m:num`] SUB_LIST_TOPSPLIT) THEN
  DISCH_TAC THEN EXISTS_TAC `SUB_LIST(m,LENGTH(l:A list) - m) l` THEN
  FIRST_ASSUM ACCEPT_TAC);;

let S2N_IMS_PREFIX_APPEND = prove
 (`!(a:A list) b. tls_is_prefix a (APPEND a b)`,
  REWRITE_TAC[tls_is_prefix] THEN MESON_TAC[]);;

let S2N_IMS_BYTELIST_0 = prove
 (`!(a:int64) (s:armstate). read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses]);;

let S2N_IMS_VAL_ADD2 = prove
 (`!(a:int64) k S0. val a = S0 MOD 2 EXP 64
                    ==> val(word_add a (word k)) = (S0 + k) MOD 2 EXP 64`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MOD_ADD_MOD] THEN REWRITE_TAC[ADD_SYM] THEN
  REWRITE_TAC[MOD_ADD_MOD]);;

let S2N_IMS_BYTELIST_READ = prove
 (`!(a:int64) n (m:int64->byte).
     read (bytelist(a,n)) m = bytelist_of_num n (read (bytes(a,n)) m)`,
  REWRITE_TAC[bytelist; READ_COMPONENT_COMPOSE; read; through; FST]);;

let S2N_IMS_BYTELIST_KEEP = prove
 (`!(a:int64) n (s:armstate) s'.
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
     ==> read (memory :> bytelist(a,n)) s' = read (memory :> bytelist(a,n)) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; S2N_IMS_BYTELIST_READ] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let S2N_IMS_CONTAINED_READ = prove
 (`!(x:int64) k (a:int64) n (s:armstate) (s':armstate).
     contained (x,k) (a,n) /\
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
     ==> read (memory :> bytes(x,k)) s' = read (memory :> bytes(x,k)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[READ_BYTES_EQ; CONTAINED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "C") (LABEL_TAC "E")) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?j. j < n /\ word_add (x:int64) (word i) =
                           word_add (a:int64) (word j)` MP_TAC THENL
   [USE_THEN "C" (MP_TAC o SPEC `i:num`) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "E" (MP_TAC o SPEC `j:num`) THEN ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);;

let S2N_IMS_PLAIN_LENGTH = prove
 (`!t (b:byte). LENGTH (tls_plain t [b]) = 6`,
  REWRITE_TAC[tls_plain; tls_record; LENGTH; LENGTH_APPEND; LENGTH_TLS_U16;
              LENGTH_TLS_VECTOR] THEN ARITH_TAC);;

let S2N_IMS_FILTER_CCS = prove
 (`!ro t (d:byte list). LENGTH (FILTER tls_rec_prot (APPEND ro [TlsRec t d F]))
   =
                        LENGTH (FILTER tls_rec_prot ro)`,
  REWRITE_TAC[FILTER_APPEND; FILTER; tls_rec_prot; LENGTH_APPEND; LENGTH] THEN
  REWRITE_TAC[ADD_CLAUSES]);;

let S2N_IMS_EV_NE = prove
 (`~(EvCcs F = EvMsg F (m:byte list)) /\ ~([EvCcs F] = [])`,
  REWRITE_TAC[distinctness "tls_ev"; NOT_CONS_NIL]);;

let S2N_IMS_BIT0_OR4 = prove
 (`!x:byte. bit 0 (word_or x (word 4)) <=> bit 0 x`,
  GEN_TAC THEN REWRITE_TAC[BIT_WORD_OR; DIMINDEX_8] THEN
  CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let S2N_IMS_BIT1_OR4 = prove
 (`!x:byte. bit 1 (word_or x (word 4)) <=> bit 1 x`,
  GEN_TAC THEN REWRITE_TAC[BIT_WORD_OR; DIMINDEX_8] THEN
  CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

(* ---- frames: bytes outside the regions of a frame are kept ------------- *)
let S2N_IMS_MAYCHANGE_MAP_APPEND = prove
 (`!(L1:(int64#num)list) (L2:(int64#num)list).
     MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND L1 L2)) =
     MAYCHANGE (MAP (\r. memory :> bytes r) L1) ,,
     MAYCHANGE (MAP (\r. memory :> bytes r) L2)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; MAP; MAYCHANGE; SEQ_ID] THEN
  ASM_REWRITE_TAC[SEQ_ASSOC]);;

let S2N_IMS_FRAME_BYTES2 = prove
 (`!(W:(int64#num)list) (R:(int64#num)list) (a:int64) k (s:armstate) s'.
     ALL (nonoverlapping (a,k)) W /\ ALL (nonoverlapping (a,k)) R /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W) ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) R)) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`APPEND (W:(int64#num)list) R`; `a:int64`; `k:num`;
                 `s:armstate`; `s':armstate`] S2N_HSL_FRAME_BYTES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ALL_APPEND] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[S2N_IMS_MAYCHANGE_MAP_APPEND] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> has_const_named "seq" (concl th)
        || has_const_named "MAYCHANGE" (concl th))) THEN
      REWRITE_TAC[GSYM SEQ_ASSOC]];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_IMS_NOV_OFFS = prove
 (`!(x:int64) a k b l.
     a + k <= b /\ b + l <= 2 EXP 64
     ==> nonoverlapping (word_add x (word a),k) (word_add x (word b),l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\z:int64. word_sub z x` o
                check (fun th -> is_eq(concl th))) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (word_add (x:int64) (word a))
                                     (word i)) x = word (a + i)`;
              WORD_RULE `word_sub (word_add (word_add (x:int64) (word b))
                                     (word j)) x = word (b + j)`] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(a + i) MOD 2 EXP 64 = a + i` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(b + j) MOD 2 EXP 64 = b + j` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_IMS_NOV_OFFS0 = prove
 (`!(x:int64) l b m.
     l <= b /\ b + m <= 2 EXP 64
     ==> nonoverlapping (x,l) (word_add x (word b),m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:int64`; `0`; `l:num`; `b:num`; `m:num`] S2N_IMS_NOV_OFFS)
    THEN
  REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let ims_off_atom (d:thm) : tactic =
  DISJ_CASES_THEN2
    (fun a -> ASSUME_TAC a THEN MATCH_MP_TAC S2N_IMS_NOV_OFFS THEN
      ASM_ARITH_TAC)
    (fun a -> ASSUME_TAC a THEN ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
              MATCH_MP_TAC S2N_IMS_NOV_OFFS THEN ASM_ARITH_TAC) d;;

let S2N_IMS_CONN_UNCH = prove
 (`!(conn:int64) (Wa:(int64#num)list) (Wb:(int64#num)list)
    (R:(int64#num)list) off k (s:armstate) s'.
     s2n_ims_cfree off k /\
     ALL (nonoverlapping (conn,4280)) Wa /\
     ALL (nonoverlapping (conn,4280)) Wb /\
     ALL (nonoverlapping (conn,4280)) R /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r)
        (APPEND Wa (APPEND [conn,4; word_add conn (word 576),16;
                            word_add conn (word 1776),12;
                            word_add conn (word 1858),1;
                            word_add conn (word 1896),4;
                            word_add conn (word 1908),1;
                            word_add conn (word 2104),8] Wb))) ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) R)) s s'
     ==> read (memory :> bytes(word_add conn (word off),k)) s' =
         read (memory :> bytes(word_add conn (word off),k)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ims_cfree] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))
    MP_TAC) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`APPEND (Wa:(int64#num)list) (APPEND [conn:int64,4; word_add
    conn (word 576),16;
                            word_add conn (word 1776),12;
                            word_add conn (word 1858),1;
                            word_add conn (word 1896),4;
                            word_add conn (word 1908),1;
                            word_add conn (word 2104),8]
                              (Wb:(int64#num)list))`;
                 `R:(int64#num)list`; `word_add (conn:int64) (word off)`;
                 `k:num`; `s:armstate`; `s':armstate`] S2N_IMS_FRAME_BYTES2)
                   THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  SUBGOAL_THEN `contained (word_add (conn:int64) (word off),k) (conn,4280)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ALL_APPEND; ALL] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC S2N_IMS_ALL_NOV_CONTAINED THEN
      EXISTS_TAC `(conn:int64,4280)` THEN ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
      MATCH_MP_TAC S2N_IMS_NOV_OFFS0 THEN ASM_ARITH_TAC;
      FIRST_ASSUM(fun th -> if is_disj(concl th) && can (find_term (fun t -> t
        = `576`)) (concl th) then ims_off_atom th else NO_TAC);
      FIRST_ASSUM(fun th -> if is_disj(concl th) && can (find_term (fun t -> t
        = `1776`)) (concl th) then ims_off_atom th else NO_TAC);
      FIRST_ASSUM(fun th -> if is_disj(concl th) && can (find_term (fun t -> t
        = `1858`)) (concl th) then ims_off_atom th else NO_TAC);
      FIRST_ASSUM(fun th -> if is_disj(concl th) && can (find_term (fun t -> t
        = `1896`)) (concl th) then ims_off_atom th else NO_TAC);
      FIRST_ASSUM(fun th -> if is_disj(concl th) && can (find_term (fun t -> t
        = `1908`)) (concl th) then ims_off_atom th else NO_TAC);
      FIRST_ASSUM(fun th -> if is_disj(concl th) && can (find_term (fun t -> t
        = `2104`)) (concl th) then ims_off_atom th else NO_TAC);
      MATCH_MP_TAC S2N_IMS_ALL_NOV_CONTAINED THEN
      EXISTS_TAC `(conn:int64,4280)` THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC S2N_IMS_ALL_NOV_CONTAINED THEN
    EXISTS_TAC `(conn:int64,4280)` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;

(* a field of a block that the callee writes only in the piece P *)
let S2N_IMS_BLK_UNCH = prove
 (`!(b:int64) n (P:int64#num) (Wa:(int64#num)list) (Wb:(int64#num)list)
    (R:(int64#num)list) (a:int64) k (s:armstate) s'.
     contained (a,k) (b,n) /\ nonoverlapping (a,k) P /\
     ALL (nonoverlapping (b,n)) Wa /\ ALL (nonoverlapping (b,n)) Wb /\
     ALL (nonoverlapping (b,n)) R /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND Wa (CONS P Wb))) ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) R)) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`APPEND (Wa:(int64#num)list) (CONS (P:int64#num) Wb)`;
                 `R:(int64#num)list`; `a:int64`; `k:num`; `s:armstate`;
                 `s':armstate`] S2N_IMS_FRAME_BYTES2) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ALL_APPEND; ALL] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC S2N_IMS_ALL_NOV_CONTAINED THEN
      EXISTS_TAC `(b:int64,n:num)` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_IMS_ALL_NOV_CONTAINED THEN
      EXISTS_TAC `(b:int64,n:num)` THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC S2N_IMS_ALL_NOV_CONTAINED THEN
    EXISTS_TAC `(b:int64,n:num)` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;

(* a block apart from all the regions of the frame *)
let S2N_IMS_BLK_UNCH0 = prove
 (`!(b:int64) n (W:(int64#num)list) (R:(int64#num)list) (a:int64) k
    (s:armstate) s'.
     contained (a,k) (b,n) /\
     ALL (nonoverlapping (b,n)) W /\ ALL (nonoverlapping (b,n)) R /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) W) ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) R)) s s'
     ==> read (memory :> bytes(a,k)) s' = read (memory :> bytes(a,k)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`W:(int64#num)list`; `R:(int64#num)list`; `a:int64`;
                 `k:num`; `s:armstate`; `s':armstate`] S2N_IMS_FRAME_BYTES2)
                   THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IMS_ALL_NOV_CONTAINED THEN
    EXISTS_TAC `(b:int64,n:num)` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_IMS_ALL_NOV_CONTAINED THEN
    EXISTS_TAC `(b:int64,n:num)` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;

let S2N_IMS_AEAD_KEEP = prove
 (`!(aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko:num->K) m m' (actx:int64).
     aead_frame aeadv blkv cipv ko m {actx} {} {} m' /\
     aeadv m' actx = aeadv m actx
     ==> aeadv m' = aeadv m /\ blkv m' = blkv m /\ cipv m' = cipv m /\
         ko m' = ko m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[aead_frame; IN_SING; NOT_IN_EMPTY] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `p:int64` THEN ASM_CASES_TAC `p:int64 = actx` THENL
   [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]]);;

let S2N_IMS_ALL_EX_NOV = prove
 (`!(Wb:(int64#num)list) (Wc:(int64#num)list) (a:int64) k.
     ALL (\x. EX (contained x) Wb) Wc /\ ALL (nonoverlapping (a,k)) Wb
     ==> ALL (nonoverlapping (a,k)) Wc`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `Wb:(int64#num)list` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:int64`; `k:num`]) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_IMS_AGREE_GEN = prove
 (`!(Wc:(int64#num)list) (Wb:(int64#num)list) (R:(int64#num)list)
    (s:armstate) s'.
     ALL (\x. EX (contained x) Wb) Wc /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) Wc) ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) R)) s s'
     ==> !a:int64. ALL (nonoverlapping (a,1)) (APPEND Wb R)
                   ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a)
                     s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HSL_READ_BYTES8] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`Wc:(int64#num)list`; `R:(int64#num)list`; `a:int64`; `1`;
                 `s:armstate`; `s':armstate`] S2N_IMS_FRAME_BYTES2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC S2N_IMS_ALL_EX_NOV THEN EXISTS_TAC `Wb:(int64#num)list` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        FIRST_X_ASSUM(MP_TAC o check (fun th -> has_const_named "APPEND" (concl
          th))) THEN
        REWRITE_TAC[ALL_APPEND] THEN SIMP_TAC[]];
      FIRST_X_ASSUM(MP_TAC o check (fun th -> has_const_named "APPEND" (concl
        th))) THEN
      REWRITE_TAC[ALL_APPEND] THEN SIMP_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_IMS_ALL_BLK_EQ = prove
 (`!(L:(int64#num)list) (s:armstate) (s':armstate) (m:int64->byte).
     ALL (\blk. read (memory :> bytes blk) s = read (bytes blk) m) L /\
     ALL (\blk. read (memory :> bytes blk) s' = read (bytes blk) m) L
     ==> ALL (\blk. read (memory :> bytes blk) s' =
                    read (memory :> bytes blk) s) L`,
  GEN_TAC THEN REPEAT GEN_TAC THEN
  SPEC_TAC(`L:(int64#num)list`,`L:(int64#num)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ---- the ghost side of the change_cipher_spec record ----------------- *)
let ims_ro' = `APPEND (tls_g_ro g) [TlsRec (word 20) [word 1:byte] F]`;;

let ims_S' = `APPEND (tls_g_S g) (tls_plain (word 20) [word 1:byte])`;;

let ims_ghost_stmt = `!P cfg g.
     tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\
     tls_g_fl g = [EvCcs F] /\
     tls_ro_ok F (tls_items T [] (tls_g_tr g)) (tls_g_ro g) /\
     tls_g_out P g = []
     ==> tls_inv_abs P cfg
           (s2n_ims_with g (APPEND (tls_g_ro g) [TlsRec (word 20) [word 1] F])
              (APPEND (tls_g_S g) (tls_plain (word 20) [word 1]))) /\
         tls_head_ok P cfg
           (s2n_ims_with g (APPEND (tls_g_ro g) [TlsRec (word 20) [word 1] F])
              (APPEND (tls_g_S g) (tls_plain (word 20) [word 1]))) /\
         s2n_imw_mid g
           (s2n_ims_with g (APPEND (tls_g_ro g) [TlsRec (word 20) [word 1] F])
              (APPEND (tls_g_S g) (tls_plain (word 20) [word 1]))) /\
         tls_g_S (s2n_ims_with g
           (APPEND (tls_g_ro g) [TlsRec (word 20) [word 1] F])
           (APPEND (tls_g_S g) (tls_plain (word 20) [word 1]))) =
         tls_g_wire P (s2n_ims_with g
           (APPEND (tls_g_ro g) [TlsRec (word 20) [word 1] F])
           (APPEND (tls_g_S g) (tls_plain (word 20) [word 1])))`;;

let ims_ghost_tac3 =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tls_g_S g = tls_g_wire P g` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP S2N_IMS_WIRE_SPLIT) THEN
    ASM_REWRITE_TAC[APPEND_NIL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                 ims_S'] S2N_IMS_CCS_NEW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ro") (LABEL_TAC "wr")) THEN
  SUBGOAL_THEN
   (subst [ims_ro',`ro':tls_rec list`; ims_S',`S':byte list`]
    `tls_srv_wire P (APPEND (tls_g_tr g) (tls_g_fl g)) (tls_g_ss g) ro' =
     APPEND (tls_g_wire P g) (tls_plain (word 20) [word 1])`)
   (LABEL_TAC "wr2") THENL
   [USE_THEN "wr" MP_TAC THEN REWRITE_TAC[S2N_IMS_WIRE_WITH]; ALL_TAC] THEN
  SUBGOAL_THEN
   (subst [ims_ro',`ro':tls_rec list`; ims_S',`S':byte list`]
    `tls_g_S (s2n_ims_with g ro' S') = tls_g_wire P (s2n_ims_with g ro' S')`)
   (LABEL_TAC "sw") THENL
   [REWRITE_TAC[S2N_IMS_WITH_FIELDS; S2N_IMS_WIRE_WITH] THEN
    USE_THEN "wr2" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (subst [ims_ro',`ro':tls_rec list`; ims_S',`S':byte list`]
    `tls_is_prefix (tls_g_S g) S'`) (LABEL_TAC "p1") THENL
   [MATCH_ACCEPT_TAC S2N_IMS_PREFIX_APPEND; ALL_TAC] THEN
  SUBGOAL_THEN
   (subst [ims_ro',`ro':tls_rec list`; ims_S',`S':byte list`]
    `tls_is_prefix (tls_g_ro g) ro'`) (LABEL_TAC "p2") THENL
   [MATCH_ACCEPT_TAC S2N_IMS_PREFIX_APPEND; ALL_TAC] THEN
  SUBGOAL_THEN
   (subst [ims_ro',`ro':tls_rec list`; ims_S',`S':byte list`]
    `tls_inv_abs P cfg (s2n_ims_with g ro' S')`) (LABEL_TAC "inv") THENL
   [MATCH_MP_TAC S2N_IMS_INV_WITH THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
     [USE_THEN "ro" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "wr2" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[TLS_IS_PREFIX_REFL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "inv" ACCEPT_TAC;
    MATCH_MP_TAC S2N_IMS_HEAD_WITH THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; USE_THEN "p1" ACCEPT_TAC];
    MATCH_MP_TAC S2N_IMS_MID THEN EXISTS_TAC `EvCcs F` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [USE_THEN "p1" ACCEPT_TAC; USE_THEN "p2" ACCEPT_TAC];
    USE_THEN "sw" ACCEPT_TAC];;

let S2N_IMS_CCS_GHOST = prove(ims_ghost_stmt, ims_ghost_tac3);;

let S2N_IMS_PREFIX_APPEND_SUB = prove
 (`!(a:A list) l m. tls_is_prefix (APPEND a (SUB_LIST(0,m) l)) (APPEND a l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_is_prefix] THEN
  MP_TAC(ISPECL [`l:A list`; `m:num`] SUB_LIST_TOPSPLIT) THEN DISCH_TAC THEN
  EXISTS_TAC `SUB_LIST(m,LENGTH(l:A list) - m) l` THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th])
    THEN
  REWRITE_TAC[APPEND_ASSOC]);;

let S2N_IMS_CCS_TIE = prove
 (`!(tr:tls_ev list) ro.
     tls_ro_ok F (tls_items T [] tr) ro
     ==> tls_ro_ok F (tls_items T [] (APPEND tr [EvCcs F]))
           (APPEND ro [TlsRec (word 20) [word 1] F])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_IMS_ITEMS_CCS] THEN
  MATCH_MP_TAC S2N_IMS_RO_CCS THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_IMS_CCS_FAILED = prove
 (`!P cfg fr fw (g:tls_ghost) m.
     tls_inv_abs P cfg g /\ tls_g_fl g = [EvCcs F] /\
     tls_ro_ok F (tls_items T [] (tls_g_tr g)) (tls_g_ro g) /\
     tls_g_out P g = []
     ==> tls_step P cfg fr fw g
           (s2n_ims_with g (APPEND (tls_g_ro g) [TlsRec (word 20) [word 1] F])
              (APPEND (tls_g_S g)
                 (SUB_LIST(0,m) (tls_plain (word 20) [word 1])))) OcFailed`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tls_g_S g = tls_g_wire P g` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP S2N_IMS_WIRE_SPLIT) THEN
    ASM_REWRITE_TAC[APPEND_NIL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
     `APPEND (tls_g_S g) (SUB_LIST(0,m) (tls_plain (word 20) [word 1:byte]))`]
     S2N_IMS_CCS_NEW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ro") (LABEL_TAC "wr")) THEN
  SUBGOAL_THEN
   `tls_srv_wire P (APPEND (tls_g_tr g) (tls_g_fl g)) (tls_g_ss g)
      (APPEND (tls_g_ro g) [TlsRec (word 20) [word 1:byte] F]) =
    APPEND (tls_g_wire P g) (tls_plain (word 20) [word 1])`
   (LABEL_TAC "wr2") THENL
   [USE_THEN "wr" MP_TAC THEN REWRITE_TAC[S2N_IMS_WIRE_WITH]; ALL_TAC] THEN
  MATCH_MP_TAC S2N_IMS_STEP_FAILED THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_IMS_INV_WITH THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
     [USE_THEN "ro" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "wr2" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[S2N_IMS_PREFIX_APPEND_SUB];
    REWRITE_TAC[S2N_IMS_WITH_FIELDS; S2N_IMS_PREFIX_APPEND];
    REWRITE_TAC[S2N_IMS_WITH_FIELDS; S2N_IMS_PREFIX_APPEND]]);;

(* ---- frames: the regions of a list inside another list ----------------- *)
let S2N_IMS_ID_SUB = prove
 (`!(L:(int64#num)list).
     (=) subsumed MAYCHANGE (MAP (\r. memory :> bytes r) L)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; MAYCHANGE; SUBSUMED_REFL] THEN
  MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`] THEN
  MATCH_MP_TAC SUBSUMED_ID_EXTENSIONALLY_VALID_COMPONENT THEN
  CONV_TAC EXTENSIONALLY_VALID_COMPONENT_CONV);;

let S2N_IMS_MAYCHANGE_SUB = prove
 (`!(L2:(int64#num)list) (L1:(int64#num)list).
     ALL (\r. EX (contained r) L2) L1
     ==> MAYCHANGE (MAP (\r. memory :> bytes r) L1) subsumed
         MAYCHANGE (MAP (\r. memory :> bytes r) L2)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; MAP; MAYCHANGE] THENL
   [MATCH_ACCEPT_TAC S2N_IMS_ID_SUB; ALL_TAC] THEN
  SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `k:num`] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV
   [GSYM(SPEC `L2:(int64#num)list` MAYCHANGE_REGIONS_IDEMPOT)] THEN
  MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
   [MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_IMS_FRAME_LIFT = prove
 (`!(L1:(int64#num)list) (L2:(int64#num)list) (s:armstate) s'.
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) L1)) s s' /\
     ALL (\r. EX (contained r) L2) L1
     ==> (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
          MAYCHANGE (MAP (\r. memory :> bytes r) L2)) s s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_HSL_SUBSUME_APPLY THEN
  EXISTS_TAC `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
              MAYCHANGE (MAP (\r. memory :> bytes r) (L1:(int64#num)list))`
                THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
   [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
  MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
   [MATCH_ACCEPT_TAC SUBSUMED_REFL; ALL_TAC] THEN
  MATCH_MP_TAC S2N_IMS_MAYCHANGE_SUB THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_IMS_REST_WITH = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr kv P cfg conn recvf sendf rctx sctx
    (live:H->(int64#num)list) (h:H) g ro' S' (s:armstate).
     s2n_ims_rest pc imp hs12 sm12 pkv ka kl mds mdr kv P cfg conn recvf sendf
       rctx sctx live h (s2n_ims_with g ro' S') s <=>
     s2n_ims_rest pc imp hs12 sm12 pkv ka kl mds mdr kv P cfg conn recvf sendf
       rctx sctx live h g s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ims_rest; s2n_ims_misc; s2n_int_noprot;
    S2N_IMS_WITH_FIELDS]);;

let S2N_IMS_EX_APPEND = prove
 (`!(P:A->bool) l1 l2. EX P (APPEND l1 l2) <=> EX P l1 \/ EX P l2`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; EX] THEN
  ASM_REWRITE_TAC[DISJ_ASSOC] THEN CONV_TAC TAUT);;

(* the agreement outside a footprint, for a callee whose frame is a list   *)
let S2N_IMS_AGREE_GEN0 = prove
 (`!(Wc:(int64#num)list) (Wb:(int64#num)list) (s:armstate) s'.
     ALL (\x. EX (contained x) Wb) Wc /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) Wc)) s s'
     ==> !a:int64. ALL (nonoverlapping (a,1)) Wb
                   ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a)
                     s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_HSL_READ_BYTES8] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`Wc:(int64#num)list`; `a:int64`; `1`;
                 `s:armstate`; `s':armstate`] S2N_HSL_FRAME_BYTES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC S2N_IMS_ALL_EX_NOV THEN EXISTS_TAC `Wb:(int64#num)list` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC]);;

(* ---- the records of a message: pure lemmas (prefix S2N_IMS_) ----------- *)
let S2N_IMS_STRIP_APPEND = prove
 (`!(c:byte list) r. tls_strip c (APPEND c r) = SOME r`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_strip] THEN
  ASM_REWRITE_TAC[]);;

let S2N_IMS_CHUNKS_OK = prove
 (`s2n_ims_chunks_ok [] /\
   (!c (chs:(byte list)list).
     s2n_ims_chunks_ok (CONS c chs) <=>
     (1 <= LENGTH c /\ LENGTH c <= 2 EXP 14) /\ s2n_ims_chunks_ok chs)`,
  REWRITE_TAC[s2n_ims_chunks_ok; ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[]);;

let S2N_IMS_RECS_CLAUSES = prove
 (`s2n_ims_recs t p [] = [] /\
   s2n_ims_recs t p (CONS c chs) = CONS (TlsRec t c p) (s2n_ims_recs t p chs)`,
  REWRITE_TAC[s2n_ims_recs; MAP]);;

let S2N_IMS_RECS_APPEND = prove
 (`!t p (c1:(byte list)list) c2.
     s2n_ims_recs t p (APPEND c1 c2) =
     APPEND (s2n_ims_recs t p c1) (s2n_ims_recs t p c2)`,
  REWRITE_TAC[s2n_ims_recs; MAP_APPEND]);;

(* R0: the records of the chunks of a run carry the run *)
let S2N_IMS_R0 = prove
 (`!(chs:(byte list)list) p part.
     s2n_ims_chunks_ok chs /\ ~(s2n_ims_cat chs = [])
     ==> tls_ro_ok part [ItRun p (s2n_ims_cat chs)] (s2n_ims_recs (word 22) p
       chs)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  SPEC_TAC(`chs:(byte list)list`,`chs:(byte list)list`) THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[S2N_IMS_CHUNKS_OK; S2N_IMS_RECS_CLAUSES; s2n_ims_cat] THEN
  STRIP_TAC THEN
  REWRITE_TAC[tls_ro_ok; S2N_IMS_STRIP_APPEND; tls_opt_all] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `s2n_ims_cat (t:(byte list)list) = []` THENL
   [ASM_REWRITE_TAC[tls_ro_ok] THEN
    SUBGOAL_THEN `t:(byte list)list = []` SUBST1_TAC THENL
     [UNDISCH_TAC `s2n_ims_cat (t:(byte list)list) = []` THEN
      UNDISCH_TAC `s2n_ims_chunks_ok (t:(byte list)list)` THEN
      SPEC_TAC(`t:(byte list)list`,`t:(byte list)list`) THEN
      LIST_INDUCT_TAC THEN REWRITE_TAC[S2N_IMS_CHUNKS_OK; s2n_ims_cat;
        APPEND_EQ_NIL] THEN
      STRIP_TAC THEN STRIP_TAC THEN
      UNDISCH_TAC `1 <= LENGTH (h':byte list)` THEN
      ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      REWRITE_TAC[S2N_IMS_RECS_CLAUSES; tls_ro_ok]];
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]);;

let S2N_IMS_OPT_ALL_EX = prove
 (`!(q:byte list->bool) (ob:(byte list)option).
     tls_opt_all q ob <=> ?d'. ob = SOME d' /\ q d'`,
  GEN_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `ob:(byte list)option` (cases "option")) THEN
  REWRITE_TAC[tls_opt_all; (distinctness "option"); (injectivity "option")]
    THEN
  MESON_TAC[]);;

let S2N_IMS_STRIP_SOME = prove
 (`!(y:byte list) x d'. tls_strip y x = SOME d' ==> x = APPEND y d'`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[tls_strip; APPEND; (injectivity "option")]
    THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:byte list` list_CASES) THEN
  REWRITE_TAC[tls_strip; (distinctness "option"); CONS_11] THEN
  GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[(distinctness "option")] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t':byte list`; `d':byte list`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);;

let S2N_IMS_RO_NIL = prove
 (`!(its:tls_item list). tls_ro_ok F its [] <=> its = []`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `its:tls_item list` list_CASES) THEN
  REWRITE_TAC[tls_ro_ok; NOT_CONS_NIL] THEN
  STRUCT_CASES_TAC(SPEC `h:tls_item` (cases "tls_item")) THEN
  REWRITE_TAC[tls_ro_ok]);;

(* the clause of an item that is a run, in the form with the remainder d' *)
let S2N_IMS_RO_RUN = prove
 (`!part b d its t x p (rs:tls_rec list).
     tls_ro_ok part (CONS (ItRun b d) its) (CONS (TlsRec t x p) rs) <=>
     t = word 22 /\ p = b /\ 1 <= LENGTH x /\ LENGTH x <= 2 EXP 14 /\
     ?d'. tls_strip x d = SOME d' /\
          tls_ro_ok part (if d' = [] then its else CONS (ItRun b d') its) rs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_ro_ok; S2N_IMS_OPT_ALL_EX] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[]);;

let S2N_IMS_RO_CCS_CLAUSE = prove
 (`!part its t x p (rs:tls_rec list).
     tls_ro_ok part (CONS ItCcs its) (CONS (TlsRec t x p) rs) <=>
     t = word 20 /\ x = [word 1] /\ ~p /\ tls_ro_ok part its rs`,
  REWRITE_TAC[tls_ro_ok]);;

(* R3: new records for a new item at the end *)
let S2N_IMS_R3 = prove
 (`!(ro:tls_rec list) (its:tls_item list) (chs:(byte list)list) p part.
     s2n_ims_chunks_ok chs /\ ~(s2n_ims_cat chs = []) /\ tls_ro_ok F its ro
     ==> tls_ro_ok part (APPEND its [ItRun p (s2n_ims_cat chs)])
           (APPEND ro (s2n_ims_recs (word 22) p chs))`,

  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[S2N_IMS_RO_NIL; APPEND] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[APPEND] THEN MATCH_MP_TAC S2N_IMS_R0 THEN
      ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
  MAP_EVERY X_GEN_TAC [`its:tls_item list`; `chs:(byte list)list`; `p:bool`;
    `part:bool`] THEN
  STRUCT_CASES_TAC(ISPEC `its:tls_item list` list_CASES) THENL
   [REWRITE_TAC[tls_ro_ok]; ALL_TAC] THEN
  STRUCT_CASES_TAC(SPEC `h:tls_item` (cases "tls_item")) THEN
  REWRITE_TAC[S2N_IMS_RO_RUN; S2N_IMS_RO_CCS_CLAUSE; APPEND;
    S2N_IMS_RECS_CLAUSES] THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_item list`; `chs:(byte list)list`;
      `p:bool`; `part:bool`]) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `d':byte list` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `d':byte list = []` THENL
     [FIRST_X_ASSUM(fun th -> if ims_has "tls_ro_ok" th && can (find_term
       is_cond) (concl th) then ASSUME_TAC(REWRITE_RULE[ASSUME `d':byte list =
       []`; COND_CLAUSES] th) else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_item list`; `chs:(byte list)list`;
        `p:bool`; `part:bool`]) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(fun th -> if ims_has "tls_ro_ok" th && can (find_term
        is_cond) (concl th) then ASSUME_TAC(REWRITE_RULE[ASSUME `~(d':byte list
        = [])`; COND_CLAUSES] th) else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`CONS (ItRun a0' d') t':tls_item list`;
        `chs:(byte list)list`; `p:bool`; `part:bool`]) THEN
      ASM_REWRITE_TAC[APPEND]]]);;

let S2N_IMS_RO_NIL2 = prove
 (`!part (ro:tls_rec list). tls_ro_ok part [] ro <=> ro = []`,
  GEN_TAC THEN GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ro:tls_rec list`
    list_CASES) THEN
  REWRITE_TAC[tls_ro_ok; NOT_CONS_NIL]);;

(* R1: new records for the data appended to the last item *)
let S2N_IMS_R1 = prove
 (`!(ro:tls_rec list) (its0:tls_item list) p (x:byte list) (chs:(byte
   list)list) part.
     s2n_ims_chunks_ok chs /\ ~(s2n_ims_cat chs = []) /\ ~(x = []) /\
     tls_ro_ok F (APPEND its0 [ItRun p x]) ro
     ==> tls_ro_ok part (APPEND its0 [ItRun p (APPEND x (s2n_ims_cat chs))])
           (APPEND ro (s2n_ims_recs (word 22) p chs))`,

  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[S2N_IMS_RO_NIL; APPEND_EQ_NIL; NOT_CONS_NIL] THEN MESON_TAC[];
     ALL_TAC] THEN
  STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
  MAP_EVERY X_GEN_TAC [`its0:tls_item list`; `p:bool`; `x:byte list`;
    `chs:(byte list)list`; `part:bool`] THEN
  STRUCT_CASES_TAC(ISPEC `its0:tls_item list` list_CASES) THENL
   [(* the run is the first item *)
    REWRITE_TAC[APPEND; S2N_IMS_RO_RUN; S2N_IMS_RECS_CLAUSES] THEN STRIP_TAC
      THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `APPEND (d':byte list) (s2n_ims_cat chs)` THEN
    FIRST_ASSUM(fun th -> if (try lhand(concl th) = `tls_strip a1 x` with _ ->
      false) then
       MP_TAC(MATCH_MP S2N_IMS_STRIP_SOME th) else NO_TAC) THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM APPEND_ASSOC; S2N_IMS_STRIP_APPEND; APPEND_EQ_NIL] THEN
    ASM_CASES_TAC `d':byte list = []` THENL
     [FIRST_X_ASSUM(fun th -> if ims_has "tls_ro_ok" th && can (find_term
       is_cond) (concl th) then ASSUME_TAC(REWRITE_RULE[ASSUME `d':byte list =
       []`; COND_CLAUSES] th) else NO_TAC) THEN
      FIRST_X_ASSUM(fun th -> if ims_has "tls_ro_ok" th && (try
        rand(rator(concl th)) = `[]:tls_item list` with _ -> false) then
        ASSUME_TAC(REWRITE_RULE[S2N_IMS_RO_NIL2] th) else NO_TAC) THEN
      ASM_REWRITE_TAC[APPEND_NIL; APPEND; APPEND_EQ_NIL] THEN
      MATCH_MP_TAC S2N_IMS_R0 THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(fun th -> if ims_has "tls_ro_ok" th && can (find_term
        is_cond) (concl th) then ASSUME_TAC(REWRITE_RULE[ASSUME `~(d':byte list
        = [])`; COND_CLAUSES] th) else NO_TAC) THEN
      ASM_REWRITE_TAC[APPEND_EQ_NIL] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`[]:tls_item list`; `p:bool`; `d':byte
        list`; `chs:(byte list)list`; `part:bool`]) THEN
      ASM_REWRITE_TAC[APPEND]];
    ALL_TAC] THEN
  STRUCT_CASES_TAC(SPEC `h:tls_item` (cases "tls_item")) THEN
  REWRITE_TAC[APPEND; S2N_IMS_RO_RUN; S2N_IMS_RO_CCS_CLAUSE;
    S2N_IMS_RECS_CLAUSES] THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_item list`; `p:bool`; `x:byte list`;
      `chs:(byte list)list`; `part:bool`]) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `d':byte list` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `d':byte list = []` THENL
     [FIRST_X_ASSUM(fun th -> if ims_has "tls_ro_ok" th && can (find_term
       is_cond) (concl th) then ASSUME_TAC(REWRITE_RULE[ASSUME `d':byte list =
       []`; COND_CLAUSES] th) else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_item list`; `p:bool`; `x:byte
        list`; `chs:(byte list)list`; `part:bool`]) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(fun th -> if ims_has "tls_ro_ok" th && can (find_term
        is_cond) (concl th) then ASSUME_TAC(REWRITE_RULE[ASSUME `~(d':byte list
        = [])`; COND_CLAUSES] th) else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`CONS (ItRun a0' d') t':tls_item list`;
        `p:bool`; `x:byte list`; `chs:(byte list)list`; `part:bool`]) THEN
      ASM_REWRITE_TAC[APPEND]]]);;

(* P: more data for the last item and no more records: only a part *)
let S2N_IMS_RO_EXTRA = prove
 (`!(ro:tls_rec list) (its0:tls_item list) p (w:byte list) (z:byte list).
     ~(w = []) /\ tls_ro_ok F (APPEND its0 [ItRun p w]) ro
     ==> tls_ro_ok T (APPEND its0 [ItRun p (APPEND w z)]) ro`,

  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[S2N_IMS_RO_NIL; APPEND_EQ_NIL; NOT_CONS_NIL] THEN MESON_TAC[];
     ALL_TAC] THEN
  STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
  MAP_EVERY X_GEN_TAC [`its0:tls_item list`; `p:bool`; `w:byte list`; `z:byte
    list`] THEN
  STRUCT_CASES_TAC(ISPEC `its0:tls_item list` list_CASES) THENL
   [REWRITE_TAC[APPEND; S2N_IMS_RO_RUN] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `APPEND (d':byte list) z` THEN
    FIRST_ASSUM(fun th -> if (try lhand(concl th) = `tls_strip a1 w` with _ ->
      false) then
       MP_TAC(MATCH_MP S2N_IMS_STRIP_SOME th) else NO_TAC) THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM APPEND_ASSOC; S2N_IMS_STRIP_APPEND; APPEND_EQ_NIL] THEN
    ASM_CASES_TAC `d':byte list = []` THENL
     [FIRST_X_ASSUM(fun th -> if ims_has "tls_ro_ok" th && can (find_term
       is_cond) (concl th) then ASSUME_TAC(REWRITE_RULE[ASSUME `d':byte list =
       []`; COND_CLAUSES; S2N_IMS_RO_NIL2] th) else NO_TAC) THEN
      ASM_REWRITE_TAC[APPEND; tls_ro_ok] THEN
      ASM_CASES_TAC `z:byte list = []` THEN ASM_REWRITE_TAC[tls_ro_ok];
      FIRST_X_ASSUM(fun th -> if ims_has "tls_ro_ok" th && can (find_term
        is_cond) (concl th) then ASSUME_TAC(REWRITE_RULE[ASSUME `~(d':byte list
        = [])`; COND_CLAUSES] th) else NO_TAC) THEN
      ASM_REWRITE_TAC[APPEND_EQ_NIL] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`[]:tls_item list`; `p:bool`; `d':byte
        list`; `z:byte list`]) THEN
      ASM_REWRITE_TAC[APPEND]];
    ALL_TAC] THEN
  STRUCT_CASES_TAC(SPEC `h:tls_item` (cases "tls_item")) THEN
  REWRITE_TAC[APPEND; S2N_IMS_RO_RUN; S2N_IMS_RO_CCS_CLAUSE] THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_item list`; `p:bool`; `w:byte list`;
      `z:byte list`]) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `d':byte list` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `d':byte list = []` THENL
     [FIRST_X_ASSUM(fun th -> if ims_has "tls_ro_ok" th && can (find_term
       is_cond) (concl th) then ASSUME_TAC(REWRITE_RULE[ASSUME `d':byte list =
       []`; COND_CLAUSES] th) else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_item list`; `p:bool`; `w:byte
        list`; `z:byte list`]) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(fun th -> if ims_has "tls_ro_ok" th && can (find_term
        is_cond) (concl th) then ASSUME_TAC(REWRITE_RULE[ASSUME `~(d':byte list
        = [])`; COND_CLAUSES] th) else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`CONS (ItRun a0' d') t':tls_item list`;
        `p:bool`; `w:byte list`; `z:byte list`]) THEN
      ASM_REWRITE_TAC[APPEND]]]);;

let S2N_IMS_MP_APPEND = prove
 (`!(x:byte list) y. ~(x = []) ==> tls_msg_prot (APPEND x y) = tls_msg_prot x`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_msg_prot; HD]);;

let ims_it_base =
  MAP_EVERY X_GEN_TAC [`b:bool`; `d:byte list`; `x:byte list`; `y:byte list`]
    THEN DISCH_TAC THEN
  REWRITE_TAC[APPEND; tls_items; tls_flush] THEN
  ASM_REWRITE_TAC[S2N_IMS_MP_APPEND; APPEND_EQ_NIL] THEN
  ASM_CASES_TAC `d:byte list = []` THENL
   [ASM_REWRITE_TAC[APPEND_EQ_NIL] THEN
    MAP_EVERY EXISTS_TAC [`[]:tls_item list`; `tls_msg_prot (x:byte list)`;
      `x:byte list`] THEN
    ASM_REWRITE_TAC[APPEND] THEN ASM_SIMP_TAC[S2N_IMS_MP_APPEND];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `tls_msg_prot (x:byte list) <=> b` THENL
   [ASM_SIMP_TAC[S2N_IMS_MP_APPEND; APPEND_EQ_NIL] THEN
    MAP_EVERY EXISTS_TAC [`[]:tls_item list`; `b:bool`; `APPEND (d:byte list)
      x`] THEN
    ASM_REWRITE_TAC[APPEND; APPEND_EQ_NIL; APPEND_ASSOC];
    ASM_SIMP_TAC[S2N_IMS_MP_APPEND; APPEND_EQ_NIL] THEN
    MAP_EVERY EXISTS_TAC [`[ItRun b d]:tls_item list`; `tls_msg_prot (x:byte
      list)`; `x:byte list`] THEN
    ASM_REWRITE_TAC[APPEND]];;

let ims_it_step =
  MAP_EVERY X_GEN_TAC [`b:bool`; `d:byte list`; `x:byte list`; `y:byte list`]
    THEN DISCH_TAC THEN
  STRUCT_CASES_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
  REWRITE_TAC[APPEND; tls_items] THENL
   [(* a message *)
    ASM_CASES_TAC `a0:bool` THEN ASM_REWRITE_TAC[] THENL
     [(* received *)
      FIRST_X_ASSUM(MP_TAC o SPECL [`b:bool`; `[]:byte list`; `x:byte list`;
        `y:byte list`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `its0:tls_item list` (X_CHOOSE_THEN `p:bool`
        (X_CHOOSE_THEN `w:byte list` STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC [`APPEND (tls_flush b d) (its0:tls_item list)`;
        `p:bool`; `w:byte list`] THEN
      ASM_REWRITE_TAC[APPEND_ASSOC];
      ASM_CASES_TAC `d:byte list = []` THEN ASM_REWRITE_TAC[] THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL [`tls_msg_prot (a1:byte list)`; `a1:byte
         list`; `x:byte list`; `y:byte list`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `its0:tls_item list` (X_CHOOSE_THEN `p:bool`
          (X_CHOOSE_THEN `w:byte list` STRIP_ASSUME_TAC))) THEN
        MAP_EVERY EXISTS_TAC [`its0:tls_item list`; `p:bool`; `w:byte list`]
          THEN
        ASM_REWRITE_TAC[];
        ASM_CASES_TAC `tls_msg_prot (a1:byte list) <=> b` THEN
          ASM_REWRITE_TAC[] THENL
         [FIRST_X_ASSUM(MP_TAC o SPECL [`b:bool`; `APPEND (d:byte list) a1`;
           `x:byte list`; `y:byte list`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          DISCH_THEN(X_CHOOSE_THEN `its0:tls_item list` (X_CHOOSE_THEN `p:bool`
            (X_CHOOSE_THEN `w:byte list` STRIP_ASSUME_TAC))) THEN
          MAP_EVERY EXISTS_TAC [`its0:tls_item list`; `p:bool`; `w:byte list`]
            THEN
          ASM_REWRITE_TAC[];
          FIRST_X_ASSUM(MP_TAC o SPECL [`tls_msg_prot (a1:byte list)`; `a1:byte
            list`; `x:byte list`; `y:byte list`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          DISCH_THEN(X_CHOOSE_THEN `its0:tls_item list` (X_CHOOSE_THEN `p:bool`
            (X_CHOOSE_THEN `w:byte list` STRIP_ASSUME_TAC))) THEN
          MAP_EVERY EXISTS_TAC [`APPEND (tls_flush b d) (its0:tls_item list)`;
            `p:bool`; `w:byte list`] THEN
          ASM_REWRITE_TAC[APPEND_ASSOC]]]];
    (* a change_cipher_spec record *)
    ASM_CASES_TAC `a:bool` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`b:bool`; `[]:byte list`; `x:byte list`;
      `y:byte list`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `its0:tls_item list` (X_CHOOSE_THEN `p:bool`
      (X_CHOOSE_THEN `w:byte list` STRIP_ASSUME_TAC))) THENL
     [MAP_EVERY EXISTS_TAC [`APPEND (tls_flush b d) (its0:tls_item list)`;
       `p:bool`; `w:byte list`] THEN
      ASM_REWRITE_TAC[APPEND_ASSOC];
      MAP_EVERY EXISTS_TAC [`APPEND (tls_flush b d) (CONS ItCcs (its0:tls_item
        list))`; `p:bool`; `w:byte list`] THEN
      ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]]];;

(* the items of a trace with a longer last message *)
let S2N_IMS_ITEMS_EXT = prove
 (`!(tr:tls_ev list) b d (x:byte list) (y:byte list).
     ~(x = [])
     ==> ?its0 p w. ~(w = []) /\ p = tls_msg_prot x /\
           tls_items b d (APPEND tr [EvMsg F x]) = APPEND its0 [ItRun p w] /\
           tls_items b d (APPEND tr [EvMsg F (APPEND x y)]) =
           APPEND its0 [ItRun p (APPEND w y)]`,
  LIST_INDUCT_TAC THENL [ims_it_base; ims_it_step]);;

(* an empty message adds no item *)
let ims_nil_stmt = `!(tr:tls_ev list) b d. tls_items b d (APPEND tr [EvMsg F
  []]) = tls_items b d tr`;;

let ims_nil_tac =
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[APPEND; tls_items; tls_flush] THEN REPEAT GEN_TAC THEN
    ASM_CASES_TAC `d:byte list = []` THEN ASM_REWRITE_TAC[APPEND_NIL; APPEND]
      THEN
    COND_CASES_TAC THEN REWRITE_TAC[APPEND];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:bool`; `d:byte list`] THEN
  STRUCT_CASES_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
  REWRITE_TAC[APPEND; tls_items] THEN ASM_REWRITE_TAC[];;

let S2N_IMS_ITEMS_NIL = prove(ims_nil_stmt, ims_nil_tac);;

(* the items of a trace with a new message *)
let ims_new_stmt = `!(tr:tls_ev list) b d (y:byte list).
     ~(y = [])
     ==> (?its0 p w. ~(w = []) /\ (p <=> tls_msg_prot y) /\
            tls_items b d tr = APPEND its0 [ItRun p w] /\
            tls_items b d (APPEND tr [EvMsg F y]) =
            APPEND its0 [ItRun p (APPEND w y)]) \/
         tls_items b d (APPEND tr [EvMsg F y]) =
         APPEND (tls_items b d tr) [ItRun (tls_msg_prot y) y]`;;

let ims_new_base =
  MAP_EVERY X_GEN_TAC [`b:bool`; `d:byte list`; `y:byte list`] THEN DISCH_TAC
    THEN
  REWRITE_TAC[APPEND; tls_items; tls_flush] THEN
  ASM_CASES_TAC `d:byte list = []` THEN ASM_REWRITE_TAC[APPEND_EQ_NIL; APPEND]
    THEN
  ASM_CASES_TAC `tls_msg_prot (y:byte list) <=> b` THEN ASM_REWRITE_TAC[] THEN
  TRY(DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`[]:tls_item list`; `b:bool`;
    `d:byte list`] THEN
      ASM_REWRITE_TAC[APPEND; APPEND_EQ_NIL]);;

(* the closing of a branch from the instance of the induction hypothesis *)
let ims_new_branch_with (rw:thm list) (b':term) (d':term) (pre:term) =
  FIRST_X_ASSUM(MP_TAC o SPECL [b'; d'; `y:byte list`]) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `its0:tls_item list` (X_CHOOSE_THEN `p:bool` (X_CHOOSE_THEN
      `w:byte list` STRIP_ASSUME_TAC)))
    ASSUME_TAC) THENL
   [DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [subst [`its0:tls_item
     list`,`ITS:tls_item list`] pre; `p:bool`; `w:byte list`] THEN
    ASM_REWRITE_TAC(rw @ [APPEND]);
    DISJ2_TAC THEN ASM_REWRITE_TAC(rw @ [APPEND])];;

let ims_new_branch = ims_new_branch_with [APPEND_ASSOC];;

let ims_new_step =
  MAP_EVERY X_GEN_TAC [`b:bool`; `d:byte list`; `y:byte list`] THEN DISCH_TAC
    THEN
  STRUCT_CASES_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
  REWRITE_TAC[APPEND; tls_items] THENL
   [ASM_CASES_TAC `a0:bool` THEN ASM_REWRITE_TAC[] THENL
     [ims_new_branch `b:bool` `[]:byte list` `APPEND (tls_flush b d)
       (ITS:tls_item list)`;
      ASM_CASES_TAC `d:byte list = []` THEN ASM_REWRITE_TAC[] THENL
       [ims_new_branch `tls_msg_prot (a1:byte list)` `a1:byte list`
         `ITS:tls_item list`;
        ASM_CASES_TAC `tls_msg_prot (a1:byte list) <=> b` THEN
          ASM_REWRITE_TAC[] THENL
         [ims_new_branch `b:bool` `APPEND (d:byte list) a1` `ITS:tls_item
           list`;
          ims_new_branch `tls_msg_prot (a1:byte list)` `a1:byte list` `APPEND
            (tls_flush b d) (ITS:tls_item list)`]]];
    ASM_CASES_TAC `a:bool` THEN ASM_REWRITE_TAC[] THENL
     [ims_new_branch `b:bool` `[]:byte list` `APPEND (tls_flush b d)
       (ITS:tls_item list)`;
      ims_new_branch_with [GSYM APPEND_ASSOC] `b:bool` `[]:byte list` `APPEND
        (tls_flush b d) (CONS ItCcs (ITS:tls_item list))`]];;

let S2N_IMS_ITEMS_NEW = prove(ims_new_stmt, LIST_INDUCT_TAC THENL
  [ims_new_base; ims_new_step]);;

(* ---- the chunks of a message ---------------------------------------- *)
let S2N_IMS_CHUNKS_CAT = prove
 (`!mx f (x:byte list) wr.
     1 <= mx /\ LENGTH x <= wr + f
     ==> s2n_ims_cat (s2n_handshake_chunks_gcc13_O2 mx x f wr) =
         SUB_LIST(wr,LENGTH x - wr) x /\
         ALL (\c. 1 <= LENGTH c /\ LENGTH c <= mx)
             (s2n_handshake_chunks_gcc13_O2 mx x f wr)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:byte list`; `wr:num`] THEN STRIP_TAC THEN
    REWRITE_TAC[s2n_handshake_chunks_gcc13_O2; s2n_ims_cat; ALL] THEN
    SUBGOAL_THEN `LENGTH (x:byte list) - wr = 0` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[SUB_LIST_CLAUSES]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:byte list`; `wr:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_handshake_chunks_gcc13_O2] THEN
  ASM_CASES_TAC `LENGTH (x:byte list) <= wr` THEN
  ASM_REWRITE_TAC[s2n_ims_cat; ALL] THENL
   [SUBGOAL_THEN `LENGTH (x:byte list) - wr = 0` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[SUB_LIST_CLAUSES]];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= MIN (LENGTH (x:byte list) - wr) mx /\
                MIN (LENGTH x - wr) mx <= LENGTH x - wr /\
                MIN (LENGTH x - wr) mx <= mx` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:byte list`;
     `wr + MIN (LENGTH (x:byte list) - wr) mx`]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[s2n_ims_cat; ALL] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`x:byte list`; `MIN (LENGTH (x:byte list) - wr) mx`;
       `LENGTH (x:byte list) - (wr + MIN (LENGTH x - wr) mx)`; `wr:num`]
         SUB_LIST_SPLIT) THEN
    SUBGOAL_THEN `MIN (LENGTH (x:byte list) - wr) mx +
                  (LENGTH x - (wr + MIN (LENGTH x - wr) mx)) = LENGTH x - wr`
      SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC]);;

(* ---- the records of the chunks of a message (null cipher) ------------ *)
let S2N_IMS_FRAG = prove
 (`!(ct:byte) (chs:(byte list)list).
     s2n_handshake_fragments_gcc13_O2 ct F (word 0) chs =
     MAP (\d. ct,d) chs`,
  GEN_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `chs:(byte list)list` list_CASES) THEN
  REWRITE_TAC[s2n_handshake_fragments_gcc13_O2; s2n_flush_alerts_gcc13_O2;
              MAP; APPEND] THEN
  REWRITE_TAC[]);;

let S2N_IMS_MSG_REC = prove
 (`!(SEAL:num->byte list->byte list->byte list->byte list->byte list)
    (ivb:byte list) (spv:byte) (nxt:num->byte->byte list->num)
    (chs:(byte list)list) (sv:num).
     ~(spv = word 0)
     ==> s2n_records_gcc13_O2
           (\x y d. s2n_record_writev_record_gcc13_O2 T SEAL 0 [] ivb
                      (bytelist_of_num 8 x) spv y d)
           nxt sv
           (s2n_handshake_fragments_gcc13_O2 (word 22) F (word 0) chs) =
         s2n_ims_cat (MAP (tls_plain (word 22)) chs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_IMS_FRAG] THEN
  SPEC_TAC(`sv:num`,`sv:num`) THEN
  SPEC_TAC(`chs:(byte list)list`,`chs:(byte list)list`) THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; s2n_records_gcc13_O2; s2n_ims_cat] THEN
  X_GEN_TAC `sv:num` THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[s2n_record_writev_record_gcc13_O2;
                  s2n_record_writev_version_gcc13_O2; tls_plain]);;

let ims_new_stmt2 = `!(tr:tls_ev list) b d (y:byte list).
     ~(y = [])
     ==> (?its0 p w. ~(w = []) /\ (p <=> tls_msg_prot y) /\
            tls_items b d tr = APPEND its0 [ItRun p w] /\
            tls_items b d (APPEND tr [EvMsg F y]) =
            APPEND its0 [ItRun p (APPEND w y)]) \/
         tls_items b d (APPEND tr [EvMsg F y]) =
         APPEND (tls_items b d tr) [ItRun (tls_msg_prot y) y]`;;

let S2N_IMS_ITEMS_NEW = prove(ims_new_stmt2, LIST_INDUCT_TAC THENL
  [ims_new_base; ims_new_step]);;

(* the bytes of records that are not protected *)
let S2N_IMS_WIRE_PLAIN = prove
 (`!P c ss msh sn (chs:(byte list)list) t.
     tls_wire_out P c ss msh sn (s2n_ims_recs t F chs) =
     s2n_ims_cat (MAP (tls_plain t) chs)`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`sn:num`,`sn:num`) THEN
  SPEC_TAC(`chs:(byte list)list`,`chs:(byte list)list`) THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[S2N_IMS_RECS_CLAUSES; tls_wire_out; MAP; s2n_ims_cat] THEN
  ASM_REWRITE_TAC[]);;

(* the records of a message: the whole message is carried *)
let ims_msg_ro_full_stmt =
 `!(tr:tls_ev list) ro (x:byte list) (chs:(byte list)list) b part.
     ~(s2n_ims_cat chs = []) /\ s2n_ims_chunks_ok chs /\
     (b <=> tls_msg_prot (APPEND x (s2n_ims_cat chs))) /\
     tls_ro_ok F (tls_items T [] (APPEND tr [EvMsg F x])) ro
     ==> tls_ro_ok part
           (tls_items T [] (APPEND tr [EvMsg F (APPEND x (s2n_ims_cat chs))]))
           (APPEND ro (s2n_ims_recs (word 22) b chs))`;;

let ims_msg_ro_full_tac =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:byte list = []` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if can (find_term (fun t -> t = `EvMsg F []`)) (concl th)
      then MP_TAC(REWRITE_RULE[S2N_IMS_ITEMS_NIL] th) else NO_TAC) THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`tr:tls_ev list`; `T`; `[]:byte list`;
                  `s2n_ims_cat (chs:(byte list)list)`] S2N_IMS_ITEMS_NEW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[APPEND] THEN
    FIRST_X_ASSUM(fun th ->
      if can (find_term (fun t -> t = `tls_msg_prot`)) (concl th) &&
         is_eq(concl th) then MP_TAC(REWRITE_RULE[APPEND] th) else NO_TAC) THEN
    DISCH_TAC THEN
    DISCH_THEN(DISJ_CASES_THEN2
      (X_CHOOSE_THEN `its0:tls_item list` (X_CHOOSE_THEN `p:bool`
         (X_CHOOSE_THEN `w:byte list` STRIP_ASSUME_TAC)))
      ASSUME_TAC) THENL
     [SUBGOAL_THEN `p:bool = b` SUBST_ALL_TAC THENL
       [POP_ASSUM_LIST(fun ths ->
          let a1 = find (fun th -> concl th = `(p:bool) <=> tls_msg_prot
            (s2n_ims_cat (chs:(byte list)list))`) ths in
          let a2 = find (fun th -> concl th = `(b:bool) <=> tls_msg_prot
            (s2n_ims_cat (chs:(byte list)list))`) ths in
          MP_TAC(CONJ a1 a2)) THEN CONV_TAC TAUT;
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun th ->
        if concl th = `tls_ro_ok F (tls_items T [] tr) ro` then MP_TAC th else
          NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`ro:tls_rec list`; `its0:tls_item list`; `b:bool`;
                    `w:byte list`; `chs:(byte list)list`; `part:bool`]
                      S2N_IMS_R1) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(fun th ->
        if concl th = `(b:bool) <=> tls_msg_prot (s2n_ims_cat (chs:(byte
          list)list))` then SUBST_ALL_TAC th else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`ro:tls_rec list`; `tls_items T [] tr`; `chs:(byte
        list)list`;
                    `tls_msg_prot (s2n_ims_cat (chs:(byte list)list))`;
                      `part:bool`] S2N_IMS_R3) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `T`; `[]:byte list`; `x:byte list`;
                `s2n_ims_cat (chs:(byte list)list)`] S2N_IMS_ITEMS_EXT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `its0:tls_item list` (X_CHOOSE_THEN `p:bool`
    (X_CHOOSE_THEN `w:byte list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `p:bool = b` SUBST_ALL_TAC THENL
   [MP_TAC(SPECL [`x:byte list`; `s2n_ims_cat (chs:(byte list)list)`]
     S2N_IMS_MP_APPEND) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(b:bool) <=> tls_msg_prot (APPEND x (s2n_ims_cat chs))` THEN
    UNDISCH_TAC `(p:bool) <=> tls_msg_prot x` THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `tls_ro_ok F (tls_items T [] (APPEND tr [EvMsg F x])) ro`
      then MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`ro:tls_rec list`; `its0:tls_item list`; `b:bool`;
                `w:byte list`; `chs:(byte list)list`; `part:bool`] S2N_IMS_R1)
                  THEN
  ASM_REWRITE_TAC[];;

let S2N_IMS_MSG_RO_FULL = prove(ims_msg_ro_full_stmt, ims_msg_ro_full_tac);;

(* ... and the case where only the first chunks are carried, the message   *)
(* going on with the bytes z                                               *)
let S2N_IMS_MSG_RO_PART = prove
 (`!(tr:tls_ev list) ro (x:byte list) (chs:(byte list)list) (z:byte list) b.
     ~(s2n_ims_cat chs = []) /\ s2n_ims_chunks_ok chs /\ ~(z = []) /\
     (b <=> tls_msg_prot (APPEND (APPEND x (s2n_ims_cat chs)) z)) /\
     tls_ro_ok F (tls_items T [] (APPEND tr [EvMsg F x])) ro
     ==> tls_ro_ok T
           (tls_items T []
             (APPEND tr [EvMsg F (APPEND (APPEND x (s2n_ims_cat chs)) z)]))
           (APPEND ro (s2n_ims_recs (word 22) b chs))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `~(APPEND (x:byte list) (s2n_ims_cat chs) = [])` ASSUME_TAC
    THENL
   [ASM_REWRITE_TAC[APPEND_EQ_NIL]; ALL_TAC] THEN
  MP_TAC(SPECL [`APPEND (x:byte list) (s2n_ims_cat chs)`; `z:byte list`]
           S2N_IMS_MP_APPEND) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(b:bool) <=> tls_msg_prot (APPEND x (s2n_ims_cat chs))`
    ASSUME_TAC THENL
   [UNDISCH_TAC `(b:bool) <=> tls_msg_prot (APPEND (APPEND x (s2n_ims_cat chs))
     z)` THEN
    UNDISCH_TAC `tls_msg_prot (APPEND (APPEND x (s2n_ims_cat chs)) z) <=>
                 tls_msg_prot (APPEND x (s2n_ims_cat chs))` THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `ro:tls_rec list`; `x:byte list`;
                `chs:(byte list)list`; `b:bool`; `F`] S2N_IMS_MSG_RO_FULL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "full") THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `T`; `[]:byte list`;
                `APPEND (x:byte list) (s2n_ims_cat chs)`; `z:byte list`]
           S2N_IMS_ITEMS_EXT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `its0:tls_item list` (X_CHOOSE_THEN `p:bool`
    (X_CHOOSE_THEN `w:byte list`
      (CONJUNCTS_THEN2 (LABEL_TAC "wne")
        (CONJUNCTS_THEN2 (LABEL_TAC "pb")
          (CONJUNCTS_THEN2 (LABEL_TAC "eq1") (LABEL_TAC "eq2"))))))) THEN
  SUBGOAL_THEN `p:bool = b` SUBST_ALL_TAC THENL
   [USE_THEN "pb" MP_TAC THEN
    UNDISCH_TAC `(b:bool) <=> tls_msg_prot (APPEND x (s2n_ims_cat chs))` THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  USE_THEN "full" (fun th -> USE_THEN "eq1" (fun e ->
    LABEL_TAC "full2" (REWRITE_RULE[e] th))) THEN
  USE_THEN "eq2" (fun e -> REWRITE_TAC[e]) THEN
  MP_TAC(SPECL [`APPEND ro (s2n_ims_recs (word 22) b chs)`; `its0:tls_item
    list`;
                `b:bool`; `w:byte list`; `z:byte list`] S2N_IMS_RO_EXTRA) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "wne" ACCEPT_TAC; USE_THEN "full2" ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC]);;

(* ---- the ghost state after some records of a message ------------------ *)
let ims_msg_ext_stmt =
 `!P cfg (g:tls_ghost) ro1 (W:byte list) k.
   tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\ tls_g_out P g = [] /\
   (?m. tls_g_fl g = [EvMsg F m]) /\
   tls_ro_ok T (tls_items T [] (APPEND (tls_g_tr g) (tls_g_fl g))) ro1 /\
   tls_is_prefix (tls_g_ro g) ro1 /\
   tls_srv_wire P (APPEND (tls_g_tr g) (tls_g_fl g)) (tls_g_ss g) ro1 =
   APPEND (tls_g_wire P g) W
   ==> tls_inv_abs P cfg
         (s2n_ims_with g ro1 (APPEND (tls_g_S g) (SUB_LIST(0,k) W))) /\
       tls_head_ok P cfg
         (s2n_ims_with g ro1 (APPEND (tls_g_S g) (SUB_LIST(0,k) W))) /\
       s2n_imw_mid g
         (s2n_ims_with g ro1 (APPEND (tls_g_S g) (SUB_LIST(0,k) W))) /\
       tls_g_wire P
         (s2n_ims_with g ro1 (APPEND (tls_g_S g) (SUB_LIST(0,k) W))) =
       APPEND (tls_g_S g) W /\
       (!fr fw. tls_step P cfg fr fw g
          (s2n_ims_with g ro1 (APPEND (tls_g_S g) (SUB_LIST(0,k) W)))
          OcFailed) /\
       (LENGTH(SUB_LIST(0,k) W) < LENGTH W
        ==> !fr fw. ~fw
              ==> tls_step P cfg fr fw g
                    (s2n_ims_with g ro1
                       (APPEND (tls_g_S g) (SUB_LIST(0,k) W)))
                         OcBlockedWrite)`;;

let ims_msg_ext_tac =
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:byte list` (fun e1 ->
    RULE_ASSUM_TAC(REWRITE_RULE[e1]) THEN ASSUME_TAC e1) o
    check (fun th -> is_exists(concl th))) THEN
  SUBGOAL_THEN `tls_g_S g = tls_g_wire P g` (fun ws ->
    REWRITE_TAC[ws] THEN
    SUBGOAL_THEN `tls_inv_abs P cfg
      (s2n_ims_with g ro1 (APPEND (tls_g_wire P g) (SUB_LIST(0,k) W)))`
      ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_IMS_INV_WITH THEN
      REWRITE_TAC[S2N_IMS_WITH_FIELDS] THEN
      ASM_REWRITE_TAC[NOT_CONS_NIL; ws] THEN
      MATCH_ACCEPT_TAC S2N_IMS_PREFIX_APPEND_SUB;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC S2N_IMS_HEAD_WITH THEN ASM_REWRITE_TAC[ws] THEN
      MATCH_ACCEPT_TAC S2N_IMS_PREFIX_APPEND;
      MATCH_MP_TAC S2N_IMS_MID THEN
      EXISTS_TAC `EvMsg F m` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ws; S2N_IMS_PREFIX_APPEND] THEN
      ASM_REWRITE_TAC[S2N_IMS_PREFIX_APPEND];
      REWRITE_TAC[S2N_IMS_WIRE_WITH] THEN
      ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN MATCH_MP_TAC S2N_IMS_STEP_FAILED THEN
      REWRITE_TAC[S2N_IMS_WITH_FIELDS; ws; S2N_IMS_PREFIX_APPEND] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_IMS_STEP_BLOCKED THEN
    REWRITE_TAC[S2N_IMS_WITH_FIELDS; ws; S2N_IMS_PREFIX_APPEND] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `LENGTH:byte list->num`) THEN
    REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC) THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP S2N_IMS_WIRE_SPLIT o
       check (fun th -> concl th = `tls_inv_abs P cfg g`)) THEN
    ASM_REWRITE_TAC[APPEND_NIL]];;

let S2N_IMS_MSG_EXT = prove(ims_msg_ext_stmt, ims_msg_ext_tac);;

let S2N_IMS_NEXT_AFTER_SH_A = prove
 (`!tr r e0 st'.
     tls_srv_order (APPEND tr [e0]) st' /\ tls_ev_event e0 = SOME r /\
     tls_srv_after_sh r
     ==> ?rs1 n hs2. MAP tls_ev_event tr = MAP SOME rs1 /\
           tls_server_handshake_events rs1 =
             APPEND (tls_server_retries n)
                    (CONS RecvClientHello (CONS SendServerHello hs2)) /\
           tls_nonhello_events hs2`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[tls_srv_order] o
                check (fun th -> has_const_named "tls_srv_order" (concl th)))
                  THEN
  DISCH_THEN(X_CHOOSE_THEN `rs:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && has_const_named "MAP" (lhand(concl th)) &&
    has_const_named "APPEND" (lhand(concl th)))) THEN
  REWRITE_TAC[MAP_APPEND; MAP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`tls_ev_event`; `tr:tls_ev list`; `e0:tls_ev`;
                 `rs:tls_server_record_event list`;
                 `r:tls_server_record_event`] TLS_MAP_SNOC) THEN
  REWRITE_TAC[MAP_APPEND; MAP] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `rs:tls_server_record_event list`))
      THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TLS_AFTER_SH_EVENT) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:tls_server_event` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `r:tls_server_record_event`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    has_const_named "tls_server_run" (concl th))) THEN
  REWRITE_TAC[TLS_HEVS_APPEND; TLS_HEVS_CONS_L; tls_server_record_handshake;
              APPEND; TLS_SERVER_RUN_APPEND; TLS_SERVER_RUN_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:tls_server_state` (CONJUNCTS_THEN2
    ASSUME_TAC (X_CHOOSE_THEN `s2:tls_server_state` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `tls_flight1_state s1` ASSUME_TAC THENL
   [MATCH_MP_TAC TLS_STEP_AFTER_SH THEN
    MAP_EVERY EXISTS_TAC [`e:tls_server_event`; `s2:tls_server_state`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`tls_server_handshake_events rs1`; `s1:tls_server_state`]
               TLS_RUN_START_F1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `hs2:tls_server_event list`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`rs1:tls_server_record_event list`; `n:num`;
                        `hs2:tls_server_event list`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_IMS_EE_EVENT = prove
 (`!ob:tls_exts option y. tls_server_ee_event ob = SOME y
                         ==> ?b. y = SendEncryptedExtensions b`,
  GEN_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `ob:tls_exts option` (cases "option")) THEN
  REWRITE_TAC[tls_server_ee_event; (distinctness "option");
              (injectivity "option")] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC (rand(lhand(concl th))) THEN
                          ASM_REWRITE_TAC[]));;

let S2N_IMS_EVENT_CASES = prove
 (`!(m:byte list) y. tls_server_event_of F m = SOME y
     ==> HD m = tls_msg_server_hello \/ tls_srv_after_sh (HandshakeEvent y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_server_event_of] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:byte#byte list` ASSUME_TAC)
    (ISPEC `tls_decode tls_get_handshake m` (cases "option")) THENL
   [ASM_REWRITE_TAC[tls_server_handshake_event; (distinctness "option")];
    MP_TAC(ISPEC `a:byte#byte list` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:byte` (X_CHOOSE_THEN `body:byte list`
      ASSUME_TAC)) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `a:byte#byte list`
      then SUBST_ALL_TAC th else NO_TAC) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP TLS_DEC_HD) THEN
    REWRITE_TAC[tls_handshake] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC(REWRITE_RULE[] th)) (K
      ALL_TAC)) THEN
    ASM_REWRITE_TAC[tls_server_handshake_event; HD] THEN
    ASM_CASES_TAC `u = tls_msg_server_hello` THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT COND_CASES_TAC THEN
    REWRITE_TAC[(injectivity "option"); (distinctness "option")] THEN
    TRY(DISCH_THEN(fun th -> MP_TAC(MATCH_MP S2N_IMS_EE_EVENT th)) THEN
        DISCH_THEN(X_CHOOSE_THEN `b:bool` SUBST_ALL_TAC)) THEN
    TRY(DISCH_THEN(SUBST_ALL_TAC o SYM)) THEN
    REWRITE_TAC[tls_srv_after_sh; TLS_SERVER_RECORD_EVENT_INJECTIVE] THEN
    MESON_TAC[]]);;

let S2N_IMS_EV_OF = prove
 (`!(m:byte list) r. tls_ev_event (EvMsg F m) = SOME r
     ==> ?a. r = HandshakeEvent a /\ tls_server_event_of F m = SOME a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_ev_event] THEN
  STRUCT_CASES_TAC(ISPEC `tls_server_event_of F m` (cases "option")) THEN
  REWRITE_TAC[tls_opt_map; (distinctness "option"); (injectivity "option")]
    THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  EXISTS_TAC `a:tls_server_event` THEN REWRITE_TAC[]);;

(* the first message the server sends, before any ServerHello, is a hello *)
let S2N_IMS_FIRST_SH = prove
 (`!P cfg (g:tls_ghost) m.
     tls_inv_abs P cfg g /\ tls_g_fl g = [EvMsg F m] /\
     ~tls_sent_sh (tls_ev_msgs (tls_g_tr g))
     ==> ~tls_msg_prot m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_msg_prot] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `tls_inv_abs P cfg g`))
    THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_srv_view] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `R0:byte list` (X_CHOOSE_THEN `hb:byte list` MP_TAC))
    (K ALL_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[TLS_SRV_TRACE_ORDER] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_TAC THEN
  SUBGOAL_THEN `?r. tls_ev_event (EvMsg F m) = SOME r` MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[tls_srv_order]) THEN
    DISCH_THEN(X_CHOOSE_THEN `rs:tls_server_record_event list`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`APPEND (tls_g_tr g) [EvMsg F m]`;
      `rs:tls_server_record_event list`; `EvMsg F m`] TLS_EVENT_IN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[MEM_APPEND; MEM]; ALL_TAC] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:tls_server_record_event` ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_IMS_EV_OF) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:tls_server_event` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`m:byte list`; `a:tls_server_event`] S2N_IMS_EVENT_CASES) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC ASSUME_TAC) THEN
  MP_TAC(SPECL [`tls_g_tr g`; `r:tls_server_record_event`; `EvMsg F m`;
                `st:tls_server_state`] S2N_IMS_NEXT_AFTER_SH_A) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `hs2:tls_server_event list`
      STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`tls_g_tr g`; `rs1:tls_server_record_event list`; `n:num`;
                `hs2:tls_server_event list`] TLS_NEXT_AFTER_SH_B) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[]);;

(* the message in handshake.io, the bytes sent and the bytes to send *)
let S2N_IMS_MSG_SPLIT = prove
 (`!(iodata:int64) (m:byte list) (xl:byte list) rc (s:armstate).
     rc <= LENGTH m /\
     read (memory :> bytelist(iodata,LENGTH m)) s = m /\
     read (memory :> bytelist(word_add iodata (word rc),LENGTH m - rc)) s = xl
     ==> APPEND (SUB_LIST(0,rc) m) xl = m /\ LENGTH xl = LENGTH m - rc /\
         LENGTH(SUB_LIST(0,rc) m) = rc`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hx"))) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(0,rc) (m:byte list)) = rc` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(rc,LENGTH (m:byte list) - rc) m) = LENGTH m -
    rc`
    ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `APPEND (SUB_LIST(0,rc) (m:byte list)) (SUB_LIST(rc,LENGTH m -
    rc) m) = m`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:byte list`; `rc:num`] SUB_LIST_TOPSPLIT) THEN
    REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`iodata:int64`; `SUB_LIST(0,rc) (m:byte list)`;
                 `SUB_LIST(rc,LENGTH (m:byte list) - rc) m`; `s:armstate`]
                S2N_HSL_BYTELIST_APPEND) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `rc + (LENGTH (m:byte list) - rc) = LENGTH m` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) SUBST_ALL_TAC) THEN
  ASM_REWRITE_TAC[]);;

let S2N_IMS_CHUNKS_STD = prove
 (`!mx (xl:byte list).
     1 <= mx /\ mx <= 2 EXP 14
     ==> s2n_ims_cat (s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH xl) 0) = xl
       /\
         s2n_ims_chunks_ok (s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH xl)
           0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mx:num`; `LENGTH (xl:byte list)`; `xl:byte list`; `0`]
          S2N_IMS_CHUNKS_CAT) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUB_0; SUB_LIST_LENGTH; ADD_CLAUSES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[s2n_ims_chunks_ok] THEN
  UNDISCH_TAC `ALL (\c. 1 <= LENGTH c /\ LENGTH c <= mx)
                 (s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH (xl:byte list))
                   0)` THEN
  SPEC_TAC(`s2n_handshake_chunks_gcc13_O2 mx xl (LENGTH (xl:byte list)) 0`,
           `chs:(byte list)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* the wire after plain records *)
let S2N_IMS_WIRE_RECS = prove
 (`!P (tr:tls_ev list) ss ro (chs:(byte list)list) t.
     tls_srv_wire P tr ss (APPEND ro (s2n_ims_recs t F chs)) =
     APPEND (tls_srv_wire P tr ss ro) (s2n_ims_cat (MAP (tls_plain t) chs))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_wire; S2N_IMS_WIRE_APPEND;
                                  S2N_IMS_WIRE_PLAIN]);;

(* a message sent in full: the records of the chunks of the unsent bytes *)
let S2N_IMS_MSG_OK = prove
 (`!P cfg (g:tls_ghost) m x xl chs.
     tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\ tls_g_out P g = [] /\
     tls_g_fl g = [EvMsg F m] /\ ~tls_msg_prot m /\
     APPEND x xl = m /\ s2n_ims_cat chs = xl /\ ~(xl = []) /\
     s2n_ims_chunks_ok chs /\
     tls_ro_ok F (tls_items T [] (APPEND (tls_g_tr g) [EvMsg F x]))
       (tls_g_ro g)
     ==> tls_ro_ok F
           (tls_items T [] (APPEND (tls_g_tr g) [EvMsg F m]))
           (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs)) /\
         tls_inv_abs P cfg
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs))
              (APPEND (tls_g_S g) (s2n_ims_cat (MAP (tls_plain (word 22))
                chs)))) /\
         tls_head_ok P cfg
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs))
              (APPEND (tls_g_S g) (s2n_ims_cat (MAP (tls_plain (word 22))
                chs)))) /\
         s2n_imw_mid g
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs))
              (APPEND (tls_g_S g) (s2n_ims_cat (MAP (tls_plain (word 22))
                chs)))) /\
         tls_g_S
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs))
              (APPEND (tls_g_S g) (s2n_ims_cat (MAP (tls_plain (word 22))
                chs)))) =
         tls_g_wire P
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs))
              (APPEND (tls_g_S g) (s2n_ims_cat (MAP (tls_plain (word 22))
                chs))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `s2n_ims_cat (chs:(byte list)list) = xl` ASSUME_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(s2n_ims_cat (chs:(byte list)list) = [])` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~tls_msg_prot (APPEND (x:byte list) (s2n_ims_cat chs))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the records carry the whole message, for the part flag T and F *)
  SUBGOAL_THEN
   `!part. tls_ro_ok part
      (tls_items T [] (APPEND (tls_g_tr g) [EvMsg F m]))
      (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs))` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`tls_g_tr g`; `tls_g_ro g`; `x:byte list`;
                  `chs:(byte list)list`; `F`; `part:bool`] S2N_IMS_MSG_RO_FULL)
                    THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) && can (find_term (fun t -> t =
    `part:bool`)) (concl th) then MP_TAC(SPEC `F` th) else NO_TAC) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
     `APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F (chs:(byte list)list))`;
     `s2n_ims_cat (MAP (tls_plain (word 22)) (chs:(byte list)list))`;
     `LENGTH (s2n_ims_cat (MAP (tls_plain (word 22)) (chs:(byte list)list)))`]
     S2N_IMS_MSG_EXT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `m:byte list` THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th -> if is_forall(concl th) && can (find_term (fun t ->
        t = `part:bool`)) (concl th) then MP_TAC(SPEC `T` th) else NO_TAC) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[S2N_IMS_PREFIX_APPEND];
      REWRITE_TAC[S2N_IMS_WIRE_RECS; tls_g_wire]];
    ALL_TAC] THEN
  REWRITE_TAC[SUB_LIST_LENGTH] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[S2N_IMS_WITH_FIELDS]);;

(* some of the records of a message, the message going on with z: the new   *)
(* ghost state, the cut tie and the abstract steps (failed, blocked)         *)
let ims_msg_part_stmt =
 `!P cfg (g:tls_ghost) m x (chs1:(byte list)list) z k.
     tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\ tls_g_out P g = [] /\
     tls_g_fl g = [EvMsg F m] /\ ~tls_msg_prot m /\
     APPEND (APPEND x (s2n_ims_cat chs1)) z = m /\
     ~(s2n_ims_cat chs1 = []) /\ s2n_ims_chunks_ok chs1 /\
     tls_ro_ok F (tls_items T [] (APPEND (tls_g_tr g) [EvMsg F x]))
       (tls_g_ro g)
     ==> tls_ro_ok F
           (tls_items T [] (APPEND (tls_g_tr g)
              [EvMsg F (APPEND x (s2n_ims_cat chs1))]))
           (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs1)) /\
         tls_inv_abs P cfg
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs1))
              (APPEND (tls_g_S g)
                 (SUB_LIST(0,k) (s2n_ims_cat (MAP (tls_plain (word 22))
                   chs1))))) /\
         tls_head_ok P cfg
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs1))
              (APPEND (tls_g_S g)
                 (SUB_LIST(0,k) (s2n_ims_cat (MAP (tls_plain (word 22))
                   chs1))))) /\
         s2n_imw_mid g
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs1))
              (APPEND (tls_g_S g)
                 (SUB_LIST(0,k) (s2n_ims_cat (MAP (tls_plain (word 22))
                   chs1))))) /\
         tls_g_wire P
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs1))
              (APPEND (tls_g_S g)
                 (SUB_LIST(0,k) (s2n_ims_cat (MAP (tls_plain (word 22))
                   chs1))))) =
         APPEND (tls_g_S g) (s2n_ims_cat (MAP (tls_plain (word 22)) chs1)) /\
         (!fr fw. tls_step P cfg fr fw g
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs1))
              (APPEND (tls_g_S g)
                 (SUB_LIST(0,k) (s2n_ims_cat (MAP (tls_plain (word 22))
                   chs1)))))
           OcFailed) /\
         (LENGTH(SUB_LIST(0,k) (s2n_ims_cat (MAP (tls_plain (word 22)) chs1)))
           <
          LENGTH(s2n_ims_cat (MAP (tls_plain (word 22)) chs1))
          ==> !fr fw. ~fw
                ==> tls_step P cfg fr fw g
                      (s2n_ims_with g
                         (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs1))
                         (APPEND (tls_g_S g)
                            (SUB_LIST(0,k)
                               (s2n_ims_cat (MAP (tls_plain (word 22))
                                 chs1)))))
                      OcBlockedWrite)`;;

let ims_msg_part_tac =
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `~(APPEND (x:byte list) (s2n_ims_cat chs1) = [])` ASSUME_TAC
    THENL
   [ASM_REWRITE_TAC[APPEND_EQ_NIL]; ALL_TAC] THEN
  MP_TAC(SPECL [`APPEND (x:byte list) (s2n_ims_cat chs1)`; `z:byte list`]
           S2N_IMS_MP_APPEND) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "mpa") THEN
  SUBGOAL_THEN `~tls_msg_prot (APPEND (x:byte list) (s2n_ims_cat chs1))`
    ASSUME_TAC THENL
   [USE_THEN "mpa" MP_TAC THEN
    UNDISCH_TAC `~tls_msg_prot (m:byte list)` THEN
    UNDISCH_TAC `APPEND (APPEND (x:byte list) (s2n_ims_cat chs1)) z = m` THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  (* the records carry the message as far as they go *)
  MP_TAC(SPECL [`tls_g_tr g`; `tls_g_ro g`; `x:byte list`;
                `chs1:(byte list)list`; `F`; `F`] S2N_IMS_MSG_RO_FULL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tie") THEN
  SUBGOAL_THEN
   `tls_ro_ok T (tls_items T [] (APPEND (tls_g_tr g) [EvMsg F m]))
      (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F chs1))` ASSUME_TAC THENL
   [ASM_CASES_TAC `z:byte list = []` THENL
     [MP_TAC(SPECL [`tls_g_tr g`; `tls_g_ro g`; `x:byte list`;
                    `chs1:(byte list)list`; `F`; `T`] S2N_IMS_MSG_RO_FULL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> if concl th = `APPEND (APPEND (x:byte list)
        (s2n_ims_cat chs1)) z = m` then
        MP_TAC(REWRITE_RULE[ASSUME `z:byte list = []`; APPEND_NIL] th) else
          NO_TAC) THEN
      DISCH_THEN(fun e -> DISCH_THEN(fun th -> ACCEPT_TAC(REWRITE_RULE[e]
        th)));
      MP_TAC(SPECL [`tls_g_tr g`; `tls_g_ro g`; `x:byte list`;
                    `chs1:(byte list)list`; `z:byte list`; `F`]
                      S2N_IMS_MSG_RO_PART) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> if concl th = `APPEND (APPEND (x:byte list)
        (s2n_ims_cat chs1)) z = m` then
        DISCH_THEN(fun th2 -> ACCEPT_TAC(REWRITE_RULE[th] th2)) else NO_TAC)];
    ALL_TAC] THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
     `APPEND (tls_g_ro g) (s2n_ims_recs (word 22) F (chs1:(byte list)list))`;
     `s2n_ims_cat (MAP (tls_plain (word 22)) (chs1:(byte list)list))`;
     `k:num`] S2N_IMS_MSG_EXT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `m:byte list` THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[];
      REWRITE_TAC[S2N_IMS_PREFIX_APPEND];
      REWRITE_TAC[S2N_IMS_WIRE_RECS; tls_g_wire]];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "tie" ACCEPT_TAC;;

let S2N_IMS_MSG_PART = prove(ims_msg_part_stmt, ims_msg_part_tac);;

(* the record of a chunk of a handshake message, no cipher *)
let S2N_IMS_REC1 = prove
 (`!(SEAL:num->byte list->byte list->byte list->byte list->byte list)
    (ivb:byte list) (seq:byte list) (spv:byte).
     ~(spv = word 0)
     ==> !(c:byte list).
           s2n_record_writev_record_gcc13_O2 T SEAL 0 [] ivb seq spv (word 22)
             c =
           tls_plain (word 22) c`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_record_writev_record_gcc13_O2;
              s2n_record_writev_version_gcc13_O2; tls_plain] THEN
  ASM_REWRITE_TAC[]);;

(* the first chunk and the rest of the bytes of a message *)
let S2N_IMS_FIRST_CHUNK = prove
 (`!(xl:byte list) mx.
     ~(xl = []) /\ 1 <= mx /\ mx <= 2 EXP 14
     ==> APPEND (SUB_LIST(0,MIN (LENGTH xl) mx) xl)
                (SUB_LIST(MIN (LENGTH xl) mx,LENGTH xl - MIN (LENGTH xl) mx)
                  xl) = xl /\
         LENGTH(SUB_LIST(0,MIN (LENGTH xl) mx) xl) = MIN (LENGTH xl) mx /\
         1 <= MIN (LENGTH xl) mx /\ MIN (LENGTH xl) mx <= 2 EXP 14 /\
         ~(SUB_LIST(0,MIN (LENGTH xl) mx) xl = [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= LENGTH (xl:byte list)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(xl:byte list = [])` THEN
    STRUCT_CASES_TAC(ISPEC `xl:byte list` list_CASES) THEN
    REWRITE_TAC[LENGTH; NOT_CONS_NIL] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(0,MIN (LENGTH (xl:byte list)) mx) xl) =
                MIN (LENGTH xl) mx` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`xl:byte list`; `MIN (LENGTH (xl:byte list)) mx`]
     SUB_LIST_TOPSPLIT) THEN
    REWRITE_TAC[];
    ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    DISCH_THEN(MP_TAC o AP_TERM `LENGTH:byte list->num`) THEN
    ASM_REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC]);;

let S2N_IMS_OUT_PARTIAL = prove
 (`!P (g:tls_ghost) ro1 (Wd:byte list) cut.
     tls_g_wire P (s2n_ims_with g ro1
        (APPEND (tls_g_S g) (SUB_LIST(0,cut) Wd))) =
       APPEND (tls_g_S g) Wd /\ cut <= LENGTH Wd
     ==> tls_g_out P (s2n_ims_with g ro1
           (APPEND (tls_g_S g) (SUB_LIST(0,cut) Wd))) =
         SUB_LIST(cut,LENGTH Wd - cut) Wd`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_g_out; S2N_IMS_WITH_FIELDS] THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST; SUB_0] THEN
  SUBGOAL_THEN `MIN cut (LENGTH (Wd:byte list)) = cut` SUBST1_TAC THENL
   [REWRITE_TAC[MIN] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUB_ADD_LCANCEL; S2N_IMS_SUB_LIST_APR]);;

(* the bytes of an out buffer from a cut on *)
let S2N_IMS_BYTELIST_TAIL = prove
 (`!(a:int64) (R:byte list) k (s:armstate).
     k <= LENGTH R /\ read (memory :> bytelist(a,LENGTH R)) s = R
     ==> read (memory :> bytelist(word_add a (word k),LENGTH R - k)) s =
         SUB_LIST(k,LENGTH R - k) R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(0,k) (R:byte list)) = k` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(k,LENGTH (R:byte list) - k) R) = LENGTH R - k`
    ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `APPEND (SUB_LIST(0,k) (R:byte list)) (SUB_LIST(k,LENGTH R - k)
    R) = R`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:byte list`; `k:num`] SUB_LIST_TOPSPLIT) THEN
    REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:int64`; `SUB_LIST(0,k) (R:byte list)`;
                 `SUB_LIST(k,LENGTH (R:byte list) - k) R`; `s:armstate`]
                S2N_HSL_BYTELIST_APPEND) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `k + (LENGTH (R:byte list) - k) = LENGTH R` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the memory parts that a blocked write needs, from rest and keep *)
let S2N_IMS_BLOCKED_OF = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
    (cipv:num->int64->C option) kv P cfg conn recvf sendf rctx sctx io iol
    inpf outpf (live:H->(int64#num)list) (h:H) g (s:armstate).
     ~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2) /\
     s2n_ims_rest pc imp hs12 sm12 pkv ka kl mds mdr kv P cfg
       conn recvf sendf rctx sctx live h g s /\
     s2n_ims_keep pc P conn io iol inpf outpf ka kl blkv aeadv cipv
       live h g s
     ==> s2n_drv_mem pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx
           cfg (tls_g_tr g) (tls_g_rest g) s /\
         s2n_srv_int2 pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h
           g s /\
         s2n_srv_heap conn live h s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if ims_has "s2n_ims_rest" th then MP_TAC th else
    NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if ims_has "s2n_ims_keep" th then MP_TAC th else
    NO_TAC) THEN
  REWRITE_TAC[s2n_ims_rest; s2n_ims_keep; s2n_srv_int2; s2n_srv_int_core;
              S2N_IMS_MISC_SPLIT; S2N_IMS_BUFS_SPLIT; S2N_IMS_OUT_SPLIT;
              s2n_drv_secrets] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

let S2N_IMS_RCH_LE = prove
 (`!rc wc k lx lm.
     lx = lm - rc /\ wc = lm /\ rc <= wc /\ k <= lx ==> rc + k <= wc`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_ARITH_TAC);;

let S2N_IMS_SUBLEN = prove
 (`!(l:byte list) k. k < LENGTH l ==> LENGTH (SUB_LIST(0,k) l) < LENGTH l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LENGTH_SUB_LIST; SUB_0; MIN] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let ccs_bl = `[conn:int64,4280; odata:int64,val(osize:int32);
               ip:int64,s2n_crypto_parameters_size;
               iodata:int64,val(ihsz:int32); cfgp:int64,s2n_config_size]`;;

let ccs_explicit = [
 "conn", `conn:int64`;
 "blocked", `word_add stackpointer (word 120):int64`;
 "returnaddress", `returnaddress:int64`; "stackpointer", `stackpointer:int64`;
 "sendf", `sendf:int64`; "ctx", `sctx:int64`;
 "mx", `s2n_record_writev_payload_gcc13_O2 mfl ovr htype`;
 "rcd", `\x:num. \y:byte. \d:byte list. s2n_record_writev_record_gcc13_O2 T
   SEAL 0 [] ivb (bytelist_of_num 8 x) spv y d`;
 "nxt", `\x:num. \y:byte. \d:byte list. num_of_bytelist(tls_uint 8
   (tls_num(bytelist_of_num 8 x) + 1))`;
 "sa", `s2n_record_writev_own_gcc13_O2 mode ip
   (s2n_crypto_parameters__client_sequence_number:num)
   (s2n_crypto_parameters__server_sequence_number:num)`;
 "sl", `8`;
 "ivp", `s2n_record_writev_own_gcc13_O2 mode ip
   (s2n_crypto_parameters__client_implicit_iv:num)
   (s2n_crypto_parameters__server_implicit_iv:num)`;
 "keyp", `s2n_record_writev_own_gcc13_O2 mode ip
   (s2n_crypto_parameters__client_key:num)
   (s2n_crypto_parameters__server_key:num)`;
 "a", `0`; "k", `[]:byte list`;
 "io", `io:int64`; "iol", `iol:num`; "outp", `outpf:num->byte list`;
 "intr", `intr:num->num`; "h", `h:H`;
 "ka", `ka:int64`; "kl", `kl:num`;
 "aeadv", `aeadv:num->int64->(num#byte list)option`;
 "blkv", `blkv:num->int64->num option`;
 "cipv", `cipv:num->int64->C option`; "ko", `ao:num->L`;
 "SEAL", `SEAL:tls_sealf`;
 "pc", `pc:num`;
 "regions", list_mk_comb(`s2n_hsee_carves`,[ccs_bl;`regions:(int64#num)list`]);
 "align", `align:num`;
 "heap_repr", list_mk_icomb "s2n_hsee_carves_repr"
   [`heap_repr:H->armstate->bool`;`live:H->(int64#num)list`;ccs_bl];
 "live", list_mk_icomb "s2n_hsee_carves_live"
   [`live:H->(int64#num)list`;ccs_bl];
 "alloc", `alloc:H->num->int64#H`; "free", `free:H->int64->H`;
 "fm", `imp "malloc":int64`; "ff", `imp "free":int64`; "sk", `sk:num`;
 "tga", `imp "__tls_get_addr":int64`; "errf", `imp "__errno_location":int64`;
 "eloc", `eloc:int64`; "mmf", `imp "memmove":int64`; "msf", `imp
   "memset":int64`;
 "slf", `imp "EVP_AEAD_CTX_seal":int64`;
 "tlsb", `tlsb:int64`; "ea", `ea:int64`; "el", `el:num`; "ev", `ev:num`;
 "inp", `inpf:num->byte list`; "fair", `fair_w:bool`; "n", `cbw:num`;
 "cont", `\b:int64#num. read (bytes b) mem0`];;

(* ====== the AFTER part of the ccs case, in tactics ====== *)
let ims_ne_conn = ASSUME `~((conn:int64) = word 0)`;;

let ims_ne_iw = ASSUME `~((iwc:int32) = irc)`;;

(* the conditionals of the post and of the frame of the callee *)
let ims_resolve_tac =
  FIRST_X_ASSUM(fun th ->
    if is_cond(concl th) && has_const_named "X0" (concl th) then
      MP_TAC(REWRITE_RULE[ims_ne_conn; ims_ne_iw; COND_CLAUSES] th)
    else NO_TAC) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "MAYCHANGE" (concl th) && has_const_named "COND" (concl
      th) then
      ASSUME_TAC(REWRITE_RULE[ims_ne_conn; COND_CLAUSES] th)
    else NO_TAC);;

(* the prefix of a message up to a cut inside the bytes still to send *)
let S2N_IMS_SUB_LIST_CUT = prove
 (`!(m:byte list) (xl:byte list) i k.
     APPEND (SUB_LIST(0,i) m) xl = m /\ LENGTH(SUB_LIST(0,i) m) = i
     ==> SUB_LIST(0,i + k) m = APPEND (SUB_LIST(0,i) m) (SUB_LIST(0,k) xl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:byte list`; `i:num`; `k:num`; `0`] SUB_LIST_SPLIT) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`SUB_LIST(0,i) (m:byte list)`; `xl:byte list`; `0`; `k:num`]
           S2N_IMS_SUB_LIST_APR) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES]);;

let S2N_IMS_CONN_UNCH4 = prove
 (`!(conn:int64) (Wa:(int64#num)list) (Wb:(int64#num)list)
    (R:(int64#num)list) off k (s:armstate) s'.
     s2n_ims_cfree4 off k /\
     ALL (nonoverlapping (conn,4280)) Wa /\
     ALL (nonoverlapping (conn,4280)) Wb /\
     ALL (nonoverlapping (conn,4280)) R /\
     (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
      MAYCHANGE (MAP (\r. memory :> bytes r)
        (APPEND Wa (APPEND [conn,4; word_add conn (word 576),16;
                            word_add conn (word 1752),40;
                            word_add conn (word 1858),1;
                            word_add conn (word 1896),4;
                            word_add conn (word 1908),1;
                            word_add conn (word 2104),8] Wb))) ,,
      MAYCHANGE (MAP (\r. memory :> bytes r) R)) s s'
     ==> read (memory :> bytes(word_add conn (word off),k)) s' =
         read (memory :> bytes(word_add conn (word off),k)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_ims_cfree4] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))
    MP_TAC) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`APPEND (Wa:(int64#num)list) (APPEND [conn:int64,4; word_add
    conn (word 576),16;
                            word_add conn (word 1752),40;
                            word_add conn (word 1858),1;
                            word_add conn (word 1896),4;
                            word_add conn (word 1908),1;
                            word_add conn (word 2104),8]
                              (Wb:(int64#num)list))`;
                 `R:(int64#num)list`; `word_add (conn:int64) (word off)`;
                 `k:num`; `s:armstate`; `s':armstate`] S2N_IMS_FRAME_BYTES2)
                   THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  SUBGOAL_THEN `contained (word_add (conn:int64) (word off),k) (conn,4280)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ALL_APPEND; ALL] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC S2N_IMS_ALL_NOV_CONTAINED THEN
      EXISTS_TAC `(conn:int64,4280)` THEN ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[S2N_HSL_NONOV_SYM] THEN
      MATCH_MP_TAC S2N_IMS_NOV_OFFS0 THEN ASM_ARITH_TAC;
      FIRST_ASSUM(fun th -> if is_disj(concl th) && can (find_term (fun t -> t
        = `576`)) (concl th) then ims_off_atom th else NO_TAC);
      FIRST_ASSUM(fun th -> if is_disj(concl th) && can (find_term (fun t -> t
        = `1752`)) (concl th) then ims_off_atom th else NO_TAC);
      FIRST_ASSUM(fun th -> if is_disj(concl th) && can (find_term (fun t -> t
        = `1858`)) (concl th) then ims_off_atom th else NO_TAC);
      FIRST_ASSUM(fun th -> if is_disj(concl th) && can (find_term (fun t -> t
        = `1896`)) (concl th) then ims_off_atom th else NO_TAC);
      FIRST_ASSUM(fun th -> if is_disj(concl th) && can (find_term (fun t -> t
        = `1908`)) (concl th) then ims_off_atom th else NO_TAC);
      FIRST_ASSUM(fun th -> if is_disj(concl th) && can (find_term (fun t -> t
        = `2104`)) (concl th) then ims_off_atom th else NO_TAC);
      MATCH_MP_TAC S2N_IMS_ALL_NOV_CONTAINED THEN
      EXISTS_TAC `(conn:int64,4280)` THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC S2N_IMS_ALL_NOV_CONTAINED THEN
    EXISTS_TAC `(conn:int64,4280)` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;

(* the three TLS 1.3 suites, their record algorithms and ciphers *)
let () = List.iter (fun n -> ignore(layout n))
  ["data_s2n_tls13_aes_128_gcm_sha256"; "data_s2n_tls13_aes_256_gcm_sha384";
   "data_s2n_tls13_chacha20_poly1305_sha256";
   "data_s2n_tls13_record_alg_aes128_gcm";
     "data_s2n_tls13_record_alg_aes256_gcm";
   "data_s2n_tls13_record_alg_chacha20_poly1305";
   "data_s2n_tls13_aes128_gcm"; "data_s2n_tls13_aes256_gcm";
   "data_s2n_chacha20_poly1305";
   "s2n_aead_cipher_aes_gcm_encrypt"; "s2n_aead_chacha20_poly1305_encrypt";
   "s2n_cipher_suite__record_alg"; "s2n_record_algorithm__flags";
   "s2n_cipher__io__aead__encrypt"; "s2n_cipher__io__aead__fixed_iv_size";
   "s2n_cipher__io__aead__record_iv_size"; "s2n_cipher__io__aead__tag_size"];;

let obb_suites = [`(data_s2n_tls13_aes_128_gcm_sha256:num)`;
  `(data_s2n_tls13_aes_256_gcm_sha384:num)`;
  `(data_s2n_tls13_chacha20_poly1305_sha256:num)`];;

(* the TLS 1.3 suite objects of the image: record algorithm, cipher, the     *)
(* encrypt function and the static facts, for each of the three suites       *)
let s2n_ims_suite3_stmt =
 `!pc imp hs12 sm12 (s:armstate) (cs:int64) (ra:int64) (c:int64) (flg:int32)
   (cty:int32) (fiv:byte) (riv:byte) (tag:byte) (encf:int64).
    s2n_srv_env pc imp hs12 sm12 s /\
    (cs = word(pc + data_s2n_tls13_aes_128_gcm_sha256) \/
     cs = word(pc + data_s2n_tls13_aes_256_gcm_sha384) \/
     cs = word(pc + data_s2n_tls13_chacha20_poly1305_sha256)) /\
    read (memory :> bytes64 (word_add cs (word 48))) s = ra /\
    read (memory :> bytes64 ra) s = c /\
    read (memory :> bytes32 (word_add ra (word 12))) s = flg /\
    read (memory :> bytes32 c) s = cty /\
    read (memory :> bytes8 (word_add c (word 8))) s = fiv /\
    read (memory :> bytes8 (word_add c (word 9))) s = riv /\
    read (memory :> bytes8 (word_add c (word 10))) s = tag /\
    read (memory :> bytes64 (word_add c (word 24))) s = encf
    ==> (ra = word(pc + data_s2n_tls13_record_alg_aes128_gcm) /\
         c = word(pc + data_s2n_tls13_aes128_gcm) /\
         encf = word(pc + s2n_aead_cipher_aes_gcm_encrypt) \/
         ra = word(pc + data_s2n_tls13_record_alg_aes256_gcm) /\
         c = word(pc + data_s2n_tls13_aes256_gcm) /\
         encf = word(pc + s2n_aead_cipher_aes_gcm_encrypt) \/
         ra = word(pc + data_s2n_tls13_record_alg_chacha20_poly1305) /\
         c = word(pc + data_s2n_chacha20_poly1305) /\
         encf = word(pc + s2n_aead_chacha20_poly1305_encrypt)) /\
        bit 2 flg /\ ~bit 0 flg /\ cty = word 2 /\ fiv = word 12 /\
        riv = word 0 /\ tag = word 16 /\
        read (memory :> bytes32 (word_add ra (word 8))) s = word 0`;;

let () = ignore(layout "s2n_aead_cipher_aes_gcm_encrypt");;

let S2N_IMS_SUITE3 = prove(s2n_ims_suite3_stmt,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_srv_env" (concl th) then
      MP_TAC(REWRITE_RULE[s2n_srv_env; s2n_lib_static; s2n_lib_init] th)
    else NO_TAC) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "elf_relocated" (concl th) then
      MAP_EVERY ASSUME_TAC
        (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
           ~select:(elf_slots_at [1029224; 1029200; 1029176; 1016240;
                                  1016136; 1016552]) th)
    else NO_TAC) THEN
  RULE_ASSUM_TAC ims_pcnorm THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && (try lhand(lhand(concl th)) = `cs:int64` with
      Failure _ -> false)
    then (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) th else NO_TAC) THEN
  RULE_ASSUM_TAC ims_pcnorm THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_var(rand(concl th)) &&
       mem (rand(concl th)) [`ra:int64`; `c:int64`; `flg:int32`; `cty:int32`;
                             `fiv:byte`; `riv:byte`; `tag:byte`; `encf:int64`]
    then SUBST_ALL_TAC(SYM th) else NO_TAC)) THEN
  REPEAT(CHANGED_TAC
    (ASM_REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC; WORD_ADD_0] THEN
     CONV_TAC(DEPTH_CONV NUM_ADD_CONV))));;

(* the big-endian reading of two bytes from the little-endian 16-bit read *)
let S2N_IMS_BE16_LE = prove
 (`!(a:int64) (s:armstate) n.
     read (memory :> bytes16 a) s = word n /\ n < 65536
     ==> s2n_rd_be16 a s = word(256 * (n MOD 256) + n DIV 256)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_rd_be16; BYTES8_WBYTES; READ_COMPONENT_COMPOSE] THEN
  SUBGOAL_THEN `read (bytes(a:int64,2)) (read memory (s:armstate)) = n`
    ASSUME_TAC THENL
   [MP_TAC(AP_TERM `val:int16->num`
      (ASSUME `read (memory :> bytes16 (a:int64)) (s:armstate) = word n`)) THEN
    REWRITE_TAC[BYTES16_WBYTES; READ_COMPONENT_COMPOSE; VAL_READ_WBYTES;
                DIMINDEX_16; VAL_WORD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `n MOD 65536 = n` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:int64`; `1`; `1`; `read memory (s:armstate)`]
           READ_BYTES_COMBINE) THEN
  REWRITE_TAC[ARITH_RULE `1 + 1 = 2`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`a:int64`; `1`; `read memory (s:armstate)`] READ_BYTES_BOUND)
    THEN
  MP_TAC(ISPECL [`word_add a (word 1):int64`; `1`; `read memory (s:armstate)`]
    READ_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ABBREV_TAC `b0 = read (bytes(a:int64,1)) (read memory (s:armstate))` THEN
  ABBREV_TAC `b1 = read (bytes(word_add a (word 1):int64,1)) (read memory
    (s:armstate))` THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `n MOD 256 = b0 /\ n DIV 256 = b1` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`; `256`; `b1:num`; `b0:num`] DIVMOD_UNIQ) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ASSUME `n = b0 + 256 * b1`) THEN ARITH_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_READ_WBYTES; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[]);;

let s2n_ims_su3_stmt =
 `!pc (su:int64) (s:armstate) (c16:int16).
     s2n_lib_static_tab pc s /\
     EX (\t. su = word(pc + FST t)) s2n_static_suites_gcc13_O2 /\
     s2n_rd_be16 (word_add su (word 24)) s = c16 /\
     (c16 = word 0x1301 \/ c16 = word 0x1302 \/ c16 = word 0x1303)
     ==> su = word(pc + data_s2n_tls13_aes_128_gcm_sha256) \/
         su = word(pc + data_s2n_tls13_aes_256_gcm_sha384) \/
         su = word(pc + data_s2n_tls13_chacha20_poly1305_sha256)`;;

let ims_su3_a =
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN
   `ALL (\(a,iana,auth,prf,minv).
          s2n_rd_be16 (word(pc + a + 24)) s =
          word(256 * (iana MOD 256) + iana DIV 256))
        s2n_static_suites_gcc13_O2` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if has_const_named "s2n_lib_static_tab" (concl th) then
        MP_TAC(CONJUNCT1(REWRITE_RULE[s2n_lib_static_tab] th))
      else NO_TAC) THEN
    REWRITE_TAC[s2n_static_suites_gcc13_O2; ALL] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC S2N_IMS_BE16_LE THEN
    (CONJ_TAC THENL [ASM_REWRITE_TAC[]; CONV_TAC NUM_REDUCE_CONV]);
    ALL_TAC] THEN
  ALL_TAC;;

let ims_su3_b =
  ims_su3_a THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_lib_static_tab" (concl th) then ALL_TAC else
      NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_static_suites_gcc13_O2; ALL; EX; FST]) THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && (try lhand(lhand(concl th)) = `su:int64` with
      Failure _ -> false)
    then (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) th else NO_TAC);;

let ims_su3_case =
  RULE_ASSUM_TAC ims_pcnorm THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && rand(concl th) = `c16:int16`
    then SUBST_ALL_TAC (SYM th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && has_const_named "s2n_rd_be16" (concl th)
    then MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  CONV_TAC WORD_REDUCE_CONV;;

let S2N_IMS_SU3 = prove(s2n_ims_su3_stmt, ims_su3_b THEN ims_su3_case);;

(* the choice of the suite is legal: the suite of the connection is a known  *)
(* one (a suite of TLS 1.3)                                                  *)
let S2N_IMS_CHOICE_KNOWN = prove
 (`!cfg conn (ms:(byte list)list) (s:armstate).
     s2n_int_choice cfg conn ms s /\ ~(ms = [])
     ==> tls_suite_known (s2n_conn_suite conn s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_choice; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) && lhand(concl th) =
    `~(ms:(byte list)list = [])`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GSYM EX_MEM; s2n_rel_choice] THEN
  DISCH_THEN(X_CHOOSE_THEN `cert:tls_cert` (CONJUNCTS_THEN2 MP_TAC (K
    ALL_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ch:tls_client_hello` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `tls_suite_legal cfg ch (s2n_conn_suite conn s)` THEN
  REWRITE_TAC[tls_suite_legal] THEN SIMP_TAC[]);;

(* the suite stored in the secure parameters is one of the three of TLS 1.3 *)
let S2N_IMS_SU3_OF_INV = prove
 (`!pc imp hs12 sm12 cfg conn (ms:(byte list)list) (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s /\ s2n_int_suite pc conn s /\
     s2n_int_choice cfg conn ms s /\ ~(ms = [])
     ==> read (memory :> bytes64
           (read (memory :> bytes64 (word_add conn (word 176))) s)) s =
         word(pc + data_s2n_tls13_aes_128_gcm_sha256) \/
         read (memory :> bytes64
           (read (memory :> bytes64 (word_add conn (word 176))) s)) s =
         word(pc + data_s2n_tls13_aes_256_gcm_sha384) \/
         read (memory :> bytes64
           (read (memory :> bytes64 (word_add conn (word 176))) s)) s =
         word(pc + data_s2n_tls13_chacha20_poly1305_sha256)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`pc:num`;
    `read (memory :> bytes64 (word_add (read (memory :> bytes64 (word_add conn
      (word 176))) s) (word 0))) s`;
    `s:armstate`; `s2n_conn_suite conn s`] S2N_IMS_SU3) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if has_const_named "s2n_srv_env" (concl th) then
          ACCEPT_TAC(find (fun c -> has_const_named "s2n_lib_static_tab" (concl
            c))
                      (CONJUNCTS(REWRITE_RULE[s2n_srv_env] th)))
        else NO_TAC);
      FIRST_X_ASSUM(fun th ->
        if has_const_named "s2n_int_suite" (concl th) then
          ACCEPT_TAC(find (fun c -> has_const_named "EX" (concl c))
                      (CONJUNCTS(REWRITE_RULE[s2n_int_suite; LET_DEF;
                        LET_END_DEF] th)))
        else NO_TAC);
      REWRITE_TAC[s2n_conn_suite];
      MP_TAC(MATCH_MP S2N_IMS_CHOICE_KNOWN (CONJ (ASSUME `s2n_int_choice cfg
        conn (ms:(byte list)list) s`) (ASSUME `~(ms:(byte list)list = [])`)))
        THEN
      REWRITE_TAC[tls_suite_known]];
    REWRITE_TAC[WORD_ADD_0] THEN SIMP_TAC[]]);;

let S2N_IMS_EVMSGS_APPEND = prove
 (`!(tr:tls_ev list) m. tls_ev_msgs (APPEND tr [EvMsg F m]) = APPEND
   (tls_ev_msgs tr) [m]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_ev_msgs] THEN
  X_GEN_TAC `m:byte list` THEN
  STRUCT_CASES_TAC (SPEC `h:tls_ev` (cases "tls_ev")) THEN
  ASM_REWRITE_TAC[tls_ev_msgs; APPEND]);;

let S2N_IMS_EVMSGS_APPEND_NE = prove
 (`!(tr:tls_ev list) m. ~(tls_ev_msgs (APPEND tr [EvMsg F m]) = [])`,
  REWRITE_TAC[S2N_IMS_EVMSGS_APPEND; APPEND_EQ_NIL; NOT_CONS_NIL]);;

let S2N_IMS_PC_NE = prove
 (`!pc a b. a < 1221912 /\ b < 1221912 /\ pc + 1016080 + 205832 <= 2 EXP 64 /\
            ~(a = b)
            ==> ~(word(pc + a):int64 = word(pc + b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(AP_TERM `val:int64->num` (ASSUME `word(pc + a):int64 = word(pc + b)`))
    THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(pc + a) MOD 2 EXP 64 = pc + a /\ (pc + b) MOD 2 EXP 64 = pc +
    b`
    (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
    MAP_EVERY (fun t -> MP_TAC t) (map ASSUME [`a < 1221912`; `b < 1221912`;
      `pc + 1016080 + 205832 <= 2 EXP 64`]) THEN
    ARITH_TAC;
    ASM_ARITH_TAC]);;

let S2N_IMS_OWN_SERVER = prove
 (`!(mode:int32) (p:int64) a b.
     mode = word 0
     ==> s2n_record_writev_own_gcc13_O2 mode p a b = word_add p (word b)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[s2n_record_writev_own_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[COND_CLAUSES]);;

(* ---- the protected records: the bytes of the writer are the wire of the *)
(* abstract machine                                                          *)
let S2N_IMS_BYTELIST_SEQ = prove
 (`!n. bytelist_of_num 8 (num_of_bytelist (tls_uint 8 n)) = tls_uint 8 n`,
  GEN_TAC THEN
  MP_TAC(SPEC `tls_uint 8 n` BYTELIST_OF_NUM_OF_BYTELIST) THEN
  REWRITE_TAC[LENGTH_TLS_UINT] THEN DISCH_THEN ACCEPT_TAC);;

let S2N_IMS_TLS_NUM_SEQ = prove
 (`!n. n < 2 EXP 64
       ==> tls_num (bytelist_of_num 8 (num_of_bytelist (tls_uint 8 n))) = n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_IMS_BYTELIST_SEQ; TLS_NUM_TLS_UINT] THEN
  MATCH_MP_TAC MOD_LT THEN
  SUBGOAL_THEN `256 EXP 8 = 2 EXP 64` SUBST1_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ASM_REWRITE_TAC[]]);;

let S2N_IMS_MOD_SUC64 = prove
 (`!n. (n MOD 256 EXP 8 + 1) MOD 256 EXP 8 = (n + 1) MOD 256 EXP 8`,
  GEN_TAC THEN
  MP_TAC(SPECL [`n:num`; `1`; `256 EXP 8`] MOD_ADD_MOD) THEN
  SUBGOAL_THEN `1 MOD 256 EXP 8 = 1` (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_IMS_NXT_SEQ = prove
 (`!n. num_of_bytelist (tls_uint 8
         (tls_num (bytelist_of_num 8 (num_of_bytelist (tls_uint 8 n))) + 1)) =
       num_of_bytelist (tls_uint 8 (n + 1))`,
  GEN_TAC THEN REWRITE_TAC[S2N_IMS_BYTELIST_SEQ; TLS_NUM_TLS_UINT] THEN
  AP_TERM_TAC THEN REWRITE_TAC[tls_uint] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`8`; `n MOD 256 EXP 8 + 1`] BYTELIST_OF_NUM_MOD) THEN
  MP_TAC(SPECL [`8`; `n + 1`] BYTELIST_OF_NUM_MOD) THEN
  REWRITE_TAC[S2N_IMS_MOD_SUC64] THEN MESON_TAC[]);;

let S2N_IMS_LENGTH_INNER = prove
 (`!(d:byte list) t. LENGTH (tls_inner_plaintext (d,t,0)) = LENGTH d + 1`,
  REWRITE_TAC[tls_inner_plaintext; LENGTH_APPEND; LENGTH; REPLICATE;
              ADD_CLAUSES; ADD1]);;

let S2N_IMS_WIRE_REC_PROT = prove
 (`!P c ss msh (spv:byte) SEAL ivb.
     tls_p_SEAL P = SEAL /\
     ivb = tls_traffic_iv (tls_p_H P) c (tls_s_hs_secret (tls_p_H P) c ss msh)
     ==> !(chs:(byte list)list) n.
           n + LENGTH chs <= 2 EXP 64
           ==> s2n_records_gcc13_O2
                 (\x y d. s2n_record_writev_record_gcc13_O2 F SEAL
                            (tls_suite_aead c)
                            (tls_traffic_key (tls_p_H P) c
                               (tls_s_hs_secret (tls_p_H P) c ss msh))
                            ivb (bytelist_of_num 8 x) spv y d)
                 (\x y d. num_of_bytelist
                            (tls_uint 8 (tls_num (bytelist_of_num 8 x) + 1)))
                 (num_of_bytelist (tls_uint 8 n))
                 (s2n_handshake_fragments_gcc13_O2 (word 22) F (word 0) chs) =
               tls_wire_out P c ss msh n (s2n_ims_recs (word 22) T chs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[S2N_IMS_FRAG] THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; s2n_records_gcc13_O2; S2N_IMS_RECS_CLAUSES; tls_wire_out]
    THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[LENGTH] THEN DISCH_TAC THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[S2N_IMS_NXT_SEQ] THEN
  SUBGOAL_THEN `n < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ASSUME `n + SUC (LENGTH (t:(byte list)list)) <= 2 EXP 64`) THEN
     ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n + 1`) THEN
  ANTS_TAC THENL
   [MP_TAC(ASSUME `n + SUC (LENGTH (t:(byte list)list)) <= 2 EXP 64`) THEN
     ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[s2n_record_writev_record_gcc13_O2; tls_protect; tls_s_hs_key;
              tls_s_hs_iv; COND_CLAUSES] THEN
  ASM_REWRITE_TAC[S2N_IMS_BYTELIST_SEQ; S2N_IMS_LENGTH_INNER;
                  s2n_record_writev_aad_gcc13_O2; tls_record_aad] THEN
  MP_TAC(SPEC `n:num` S2N_IMS_TLS_NUM_SEQ) THEN
  ASM_REWRITE_TAC[S2N_IMS_BYTELIST_SEQ] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ARITH_RULE `(LENGTH (h:byte list) + 1) + 16 = LENGTH h + 17`]);;

(* the state of the record layer after the records, the number of protected  *)
(* records                                                                   *)
let S2N_IMS_STATE_PROT = prove
 (`!(chs:(byte list)list) n.
     s2n_record_state_gcc13_O2
       (\x y d. num_of_bytelist
                  (tls_uint 8 (tls_num (bytelist_of_num 8 x) + 1)))
       (num_of_bytelist (tls_uint 8 n))
       (s2n_handshake_fragments_gcc13_O2 (word 22) F (word 0) chs) =
     num_of_bytelist (tls_uint 8 (n + LENGTH chs))`,
  REWRITE_TAC[S2N_IMS_FRAG] THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; s2n_record_state_gcc13_O2; LENGTH; ADD_CLAUSES] THEN
  X_GEN_TAC `n:num` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[S2N_IMS_NXT_SEQ] THEN
  ASM_REWRITE_TAC[ARITH_RULE `(n + 1) + k = n + SUC k`; ADD1] THEN
  REWRITE_TAC[ADD_ASSOC]);;

let S2N_IMS_FILTER_PROT0 = prove
 (`!(chs:(byte list)list).
     LENGTH (FILTER tls_rec_prot (s2n_ims_recs (word 22) T chs)) = LENGTH chs`,
  REWRITE_TAC[s2n_ims_recs] THEN
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[MAP; FILTER; tls_rec_prot; LENGTH]);;

let S2N_IMS_FILTER_PROT = prove
 (`!ro (chs:(byte list)list).
     LENGTH (FILTER tls_rec_prot (APPEND ro (s2n_ims_recs (word 22) T chs))) =
     LENGTH (FILTER tls_rec_prot ro) + LENGTH chs`,
  REWRITE_TAC[FILTER_APPEND; LENGTH_APPEND; S2N_IMS_FILTER_PROT0]);;

let S2N_IMS_MSG_OK_B = prove
 (`!P cfg (g:tls_ghost) m x xl chs b (Wd:byte list).
     tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\ tls_g_out P g = [] /\
     tls_g_fl g = [EvMsg F m] /\ (b <=> tls_msg_prot m) /\
     APPEND x xl = m /\ s2n_ims_cat chs = xl /\ ~(xl = []) /\
     s2n_ims_chunks_ok chs /\
     tls_ro_ok F (tls_items T [] (APPEND (tls_g_tr g) [EvMsg F x]))
       (tls_g_ro g) /\
     tls_srv_wire P (APPEND (tls_g_tr g) (tls_g_fl g)) (tls_g_ss g)
       (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) b chs)) =
     APPEND (tls_g_wire P g) Wd
     ==> tls_ro_ok F
           (tls_items T [] (APPEND (tls_g_tr g) [EvMsg F m]))
           (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) b chs)) /\
         tls_inv_abs P cfg
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) b chs))
              (APPEND (tls_g_S g) Wd)) /\
         tls_head_ok P cfg
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) b chs))
              (APPEND (tls_g_S g) Wd)) /\
         s2n_imw_mid g
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) b chs))
              (APPEND (tls_g_S g) Wd)) /\
         tls_g_S
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) b chs))
              (APPEND (tls_g_S g) Wd)) =
         tls_g_wire P
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) b chs))
              (APPEND (tls_g_S g) Wd))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `s2n_ims_cat (chs:(byte list)list) = xl` ASSUME_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(s2n_ims_cat (chs:(byte list)list) = [])` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(b:bool) <=> tls_msg_prot (APPEND (x:byte list) (s2n_ims_cat
    chs))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* the records carry the whole message, for the part flag T and F *)
  SUBGOAL_THEN
   `!part. tls_ro_ok part
      (tls_items T [] (APPEND (tls_g_tr g) [EvMsg F m]))
      (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) b chs))` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`tls_g_tr g`; `tls_g_ro g`; `x:byte list`;
                  `chs:(byte list)list`; `b:bool`; `part:bool`]
                    S2N_IMS_MSG_RO_FULL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) && can (find_term (fun t -> t =
    `part:bool`)) (concl th) then MP_TAC(SPEC `F` th) else NO_TAC) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
     `APPEND (tls_g_ro g) (s2n_ims_recs (word 22) b (chs:(byte list)list))`;
     `Wd:byte list`;
     `LENGTH (Wd:byte list)`]
     S2N_IMS_MSG_EXT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `m:byte list` THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[ASSUME `tls_g_fl g = [EvMsg F m]`] THEN
      FIRST_ASSUM(fun th -> if is_forall(concl th) && can (find_term (fun t ->
        t = `part:bool`)) (concl th) then ACCEPT_TAC(SPEC `T` th) else NO_TAC);
      REWRITE_TAC[S2N_IMS_PREFIX_APPEND];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[SUB_LIST_LENGTH] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[S2N_IMS_WITH_FIELDS]);;

let ims_msg_part_b_stmt =
 `!P cfg (g:tls_ghost) m x (chs1:(byte list)list) z k b (Wd:byte list).
     tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\ tls_g_out P g = [] /\
     tls_g_fl g = [EvMsg F m] /\ (b <=> tls_msg_prot m) /\
     APPEND (APPEND x (s2n_ims_cat chs1)) z = m /\
     ~(s2n_ims_cat chs1 = []) /\ s2n_ims_chunks_ok chs1 /\
     tls_ro_ok F (tls_items T [] (APPEND (tls_g_tr g) [EvMsg F x]))
       (tls_g_ro g) /\
     tls_srv_wire P (APPEND (tls_g_tr g) (tls_g_fl g)) (tls_g_ss g)
       (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) b chs1)) =
     APPEND (tls_g_wire P g) Wd
     ==> tls_ro_ok F
           (tls_items T [] (APPEND (tls_g_tr g)
              [EvMsg F (APPEND x (s2n_ims_cat chs1))]))
           (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) b chs1)) /\
         tls_inv_abs P cfg
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) b chs1))
              (APPEND (tls_g_S g)
                 (SUB_LIST(0,k) Wd))) /\
         tls_head_ok P cfg
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) b chs1))
              (APPEND (tls_g_S g)
                 (SUB_LIST(0,k) Wd))) /\
         s2n_imw_mid g
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) b chs1))
              (APPEND (tls_g_S g)
                 (SUB_LIST(0,k) Wd))) /\
         tls_g_wire P
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) b chs1))
              (APPEND (tls_g_S g)
                 (SUB_LIST(0,k) Wd))) =
         APPEND (tls_g_S g) Wd /\
         (!fr fw. tls_step P cfg fr fw g
           (s2n_ims_with g
              (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) b chs1))
              (APPEND (tls_g_S g)
                 (SUB_LIST(0,k) Wd)))
           OcFailed) /\
         (LENGTH(SUB_LIST(0,k) Wd) <
          LENGTH Wd
          ==> !fr fw. ~fw
                ==> tls_step P cfg fr fw g
                      (s2n_ims_with g
                         (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) b chs1))
                         (APPEND (tls_g_S g)
                            (SUB_LIST(0,k) Wd)))
                      OcBlockedWrite)`;;

let ims_msg_part_b_tac =
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `~(APPEND (x:byte list) (s2n_ims_cat chs1) = [])` ASSUME_TAC
    THENL
   [ASM_REWRITE_TAC[APPEND_EQ_NIL]; ALL_TAC] THEN
  MP_TAC(SPECL [`APPEND (x:byte list) (s2n_ims_cat chs1)`; `z:byte list`]
           S2N_IMS_MP_APPEND) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "mpa") THEN
  SUBGOAL_THEN `(b:bool) <=> tls_msg_prot (APPEND (x:byte list) (s2n_ims_cat
    chs1))`
    (LABEL_TAC "bp1") THENL
   [USE_THEN "mpa" MP_TAC THEN
    UNDISCH_TAC `(b:bool) <=> tls_msg_prot (m:byte list)` THEN
    UNDISCH_TAC `APPEND (APPEND (x:byte list) (s2n_ims_cat chs1)) z = m` THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:bool) <=> tls_msg_prot (APPEND (APPEND (x:byte list)
    (s2n_ims_cat chs1)) z)`
    (LABEL_TAC "bp2") THENL
   [UNDISCH_TAC `(b:bool) <=> tls_msg_prot (m:byte list)` THEN
    UNDISCH_TAC `APPEND (APPEND (x:byte list) (s2n_ims_cat chs1)) z = m` THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  (* the records carry the message as far as they go *)
  MP_TAC(SPECL [`tls_g_tr g`; `tls_g_ro g`; `x:byte list`;
                `chs1:(byte list)list`; `b:bool`; `F`] S2N_IMS_MSG_RO_FULL)
                  THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "bp1" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tie") THEN
  SUBGOAL_THEN
   `tls_ro_ok T (tls_items T [] (APPEND (tls_g_tr g) [EvMsg F m]))
      (APPEND (tls_g_ro g) (s2n_ims_recs (word 22) b chs1))` ASSUME_TAC THENL
   [ASM_CASES_TAC `z:byte list = []` THENL
     [MP_TAC(SPECL [`tls_g_tr g`; `tls_g_ro g`; `x:byte list`;
                    `chs1:(byte list)list`; `b:bool`; `T`] S2N_IMS_MSG_RO_FULL)
                      THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "bp1" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> if concl th = `APPEND (APPEND (x:byte list)
        (s2n_ims_cat chs1)) z = m` then
        MP_TAC(REWRITE_RULE[ASSUME `z:byte list = []`; APPEND_NIL] th) else
          NO_TAC) THEN
      DISCH_THEN(fun e -> DISCH_THEN(fun th -> ACCEPT_TAC(REWRITE_RULE[e]
        th)));
      MP_TAC(SPECL [`tls_g_tr g`; `tls_g_ro g`; `x:byte list`;
                    `chs1:(byte list)list`; `z:byte list`; `b:bool`]
                      S2N_IMS_MSG_RO_PART) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC; USE_THEN "bp2" ACCEPT_TAC; FIRST_ASSUM
            ACCEPT_TAC];
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> if concl th = `APPEND (APPEND (x:byte list)
        (s2n_ims_cat chs1)) z = m` then
        DISCH_THEN(fun th2 -> ACCEPT_TAC(REWRITE_RULE[th] th2)) else NO_TAC)];
    ALL_TAC] THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
     `APPEND (tls_g_ro g) (s2n_ims_recs (word 22) b (chs1:(byte list)list))`;
     `Wd:byte list`;
     `k:num`] S2N_IMS_MSG_EXT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `m:byte list` THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[ASSUME `tls_g_fl g = [EvMsg F m]`] THEN FIRST_ASSUM
        ACCEPT_TAC;
      REWRITE_TAC[S2N_IMS_PREFIX_APPEND];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "tie" ACCEPT_TAC;;

let S2N_IMS_MSG_PART_B = prove(ims_msg_part_b_stmt, ims_msg_part_b_tac);;

(* ---- further pure lemmas for the protected message send ----------------- *)
let S2N_IMS_BYTES_OF_BYTELIST = prove
 (`!(a:int64) n (s:armstate) (l:byte list).
     read (memory :> bytelist(a,n)) s = l
     ==> read (memory :> bytes(a,n)) s = num_of_bytelist l`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[bytelist; READ_COMPONENT_COMPOSE; read; through;
              NUM_OF_BYTELIST_OF_NUM] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPECL [`a:int64`; `n:num`; `read memory (s:armstate)`]
    READ_BYTES_BOUND) THEN
  REWRITE_TAC[EXP_MULT] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_IMS_CHUNKS_LEN = prove
 (`!(chs:(byte list)list). s2n_ims_chunks_ok chs
     ==> LENGTH chs <= LENGTH (s2n_ims_cat chs)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[S2N_IMS_CHUNKS_OK; s2n_ims_cat; LENGTH; LE_REFL];
    REWRITE_TAC[S2N_IMS_CHUNKS_OK; s2n_ims_cat; LENGTH; LENGTH_APPEND] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let S2N_IMS_REC1_PROT = prove
 (`!SEAL a k iv (spv:byte) n (c:byte list).
     n < 2 EXP 64
     ==> s2n_record_writev_record_gcc13_O2 F SEAL a k iv
           (bytelist_of_num 8 (num_of_bytelist (tls_uint 8 n))) spv (word 22) c
             =
         tls_protect SEAL a k iv n (word 22) c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` S2N_IMS_TLS_NUM_SEQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  REWRITE_TAC[s2n_record_writev_record_gcc13_O2; tls_protect; COND_CLAUSES]
    THEN
  ASM_REWRITE_TAC[S2N_IMS_LENGTH_INNER;
                  s2n_record_writev_aad_gcc13_O2; tls_record_aad] THEN
  REWRITE_TAC[ARITH_RULE `(LENGTH (c:byte list) + 1) + 16 = LENGTH c + 17`]);;

let S2N_IMS_WIRE_STEP_PROT = prove
 (`!P (tr:tls_ev list) (m:byte list) ss ro r2.
     tls_nonhello_msg m /\ tls_prefix_len (tls_ev_msgs tr)
     ==> tls_srv_wire P (APPEND tr [EvMsg F m]) ss (APPEND ro r2) =
         APPEND (tls_srv_wire P tr ss ro)
                (tls_wire_out P (tls_ms_suite (tls_ev_msgs tr)) ss
                   (tls_sh_prefix (tls_ev_msgs tr))
                   (LENGTH (FILTER tls_rec_prot ro)) r2)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_srv_wire; TLS_EV_MSGS_APPEND_MSG] THEN
  ASM_SIMP_TAC[TLS_MS_SUITE_APPEND; TLS_SH_PREFIX_APPEND] THEN
  REWRITE_TAC[S2N_IMS_WIRE_APPEND; ADD_CLAUSES]);;

let S2N_IMS_FILTER_LE = prove
 (`!(ro:tls_rec list).
     LENGTH ro <= 2 EXP 40 ==> LENGTH (FILTER tls_rec_prot ro) <= 2 EXP 40`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`tls_rec_prot`; `ro:tls_rec list`] LENGTH_FILTER) THEN
  MP_TAC(ASSUME `LENGTH (ro:tls_rec list) <= 2 EXP 40`) THEN ARITH_TAC);;

let S2N_IMS_REC1_WIRE = prove
 (`!P c ss msh (spv:byte) SEAL ivb n (c1:byte list).
     tls_p_SEAL P = SEAL /\
     ivb = tls_traffic_iv (tls_p_H P) c (tls_s_hs_secret (tls_p_H P) c ss msh)
       /\
     n < 2 EXP 64
     ==> s2n_record_writev_record_gcc13_O2 F SEAL (tls_suite_aead c)
           (tls_traffic_key (tls_p_H P) c
              (tls_s_hs_secret (tls_p_H P) c ss msh))
           ivb (bytelist_of_num 8 (num_of_bytelist (tls_uint 8 n))) spv
           (word 22) c1 =
         tls_wire_out P c ss msh n (s2n_ims_recs (word 22) T [c1])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`SEAL:tls_sealf`; `tls_suite_aead c`;
                `tls_traffic_key (tls_p_H P) c (tls_s_hs_secret (tls_p_H P) c
                  ss msh)`;
                `ivb:byte list`; `spv:byte`; `n:num`; `c1:byte list`]
         S2N_IMS_REC1_PROT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[S2N_IMS_RECS_CLAUSES; tls_wire_out; APPEND_NIL; tls_s_hs_key;
              tls_s_hs_iv] THEN
  ASM_REWRITE_TAC[]);;
