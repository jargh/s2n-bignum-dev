(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Invariance lemmas for the proof of the tail I of s2n_pg_tails_spec.ml     *)
(* (the store of the curve and the call of the extension list).              *)
(*                                                                           *)
(* After the call of s2n_extension_list_process the proof of the tail I      *)
(* needs the facts of its precondition that the callee does not change       *)
(* again: the atoms of the tables that the extension code reads (the         *)
(* predicate S2N_PGI_JT) and the atoms of the tail H that do not depend on   *)
(* the bytes of the connection (S2N_PGI_JC, eighty conjuncts: the            *)
(* precondition of H but for the registers, the connection and the heap).    *)
(* The simulation drops facts about the state before a call, so each group   *)
(* of atoms is folded into a predicate on the state, and a lemma says that   *)
(* the frame of a call (S2N_PGI_MEMKEPT: the memory outside the regions of   *)
(* the frame is kept) preserves the predicate. S2N_PGI_JTINV has the frame   *)
(* of the store of the curve into the connection; S2N_PGI_JCINV that of the  *)
(* call (the window of the stack, the connection, the region of AWS-LC and   *)
(* the thread-local block, with the regions of the allocator), and uses the  *)
(* snapshots of the live blocks. Both are proved from the geometric part of  *)
(* the antecedent of the tail (the separation facts) by one atom at a time:  *)
(* an atom is kept when its region is apart from the regions of the frame,   *)
(* by containment in a region that the antecedent separates                  *)
(* (S2N_PGI_NOV_TAC; the symbolic regions of the tables defeat               *)
(* NONOVERLAPPING_TAC), or lies in the image, in a block of the snapshot or  *)
(* in a block that the function reads (S2N_CHV2_FOREIGN).                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_keep.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_tac.ml";;

(* ------------------------------------------------------------------------- *)
(* Lemmas on containment, bounds and the regions that the function reads.    *)
(* ------------------------------------------------------------------------- *)

let S2N_PGI_ALL_LOS = prove(`!P (f:num->A) n. ALL P (list_of_seq f n) <=> (!i.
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

(* regions that are static: in the code or the data of the image *)
let S2N_PGI_STATICD_KEPT = prove
 (`!pc (r:int64#num) (x:int64#num) l s s'.
     S2N_CHV2_STATICD pc r /\ contained x r /\
     ALL (\y. ALL (nonoverlapping y) l)
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size] /\
     S2N_PGI_MEMKEPT l s s'
     ==> S2N_PGI_KEPT x s s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CHV2_STATICD] THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_PGI_MK_KEPT2 THEN EXISTS_TAC `l:(int64#num)list` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_PGI_ALL_CONTAINED2 THEN
  EXISTS_TAC `r:int64#num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_PGI_STATIC_ALL THEN EXISTS_TAC `pc:num` THEN
  ASM_REWRITE_TAC[S2N_PGI_EX_MEM; MEM] THEN
  EXISTS_TAC `word(pc + libs2n_data):int64,libs2n_data_size` THEN
  ASM_REWRITE_TAC[]);;

let S2N_PGI_STATIC_KEPT = prove
 (`!pc (r:int64#num) (x:int64#num) l s s'.
     S2N_CHV2_STATIC pc r /\ contained x r /\
     ALL (\y. ALL (nonoverlapping y) l)
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size] /\
     S2N_PGI_MEMKEPT l s s'
     ==> S2N_PGI_KEPT x s s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CHV2_STATIC] THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_PGI_MK_KEPT2 THEN EXISTS_TAC `l:(int64#num)list` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_PGI_ALL_CONTAINED2 THEN
  EXISTS_TAC `r:int64#num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_PGI_STATIC_ALL THEN EXISTS_TAC `pc:num` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun u ->
    is_const u && fst(dest_const u) = "EX")) (concl th))) THEN
  REWRITE_TAC[S2N_PGI_EX_MEM; MEM] THEN MESON_TAC[]);;

(* the pieces of a representation are kept if each of them is *)
let S2N_PGI_ALL_KEEP = prove
 (`!(l:(int64#num)list) (c:int64#num->num) (s:armstate) (s':armstate).
     ALL (\r. read (memory :> bytes r) s = c r) l /\
     (!r. MEM r l ==> read (memory :> bytes r) s' = read (memory :> bytes r) s)
     ==> ALL (\r. read (memory :> bytes r) s' = c r) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_PGI_CONTAINED_REFL2 = prove
 (`!x:int64#num. contained x x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC S2N_ERGA_CONTAINED_SAME THEN ARITH_TAC);;

(* a region at an offset inside the region at the base *)
let S2N_PGI_CONTAINED_OFF = prove
 (`!(a:int64) k n m. k + n <= m /\ 0 < n /\ m <= 2 EXP 64
     ==> contained (word_add a (word k),n) (a,m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add (a:int64) (word k)) a = word k`;
              VAL_WORD; DIMINDEX_64] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_binary "<=" (concl th) &&
                                          rand(concl th) = `2 EXP 64`)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  SUBGOAL_THEN `k MOD 18446744073709551616 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* the table of the cipher suites lies in the data of the library *)
let S2N_PGI_TABLE_BOUNDS = prove
 (`!i. i < 36
       ==> libs2n_data <= SND(EL i s2n_all_cipher_suites_gcc13_O2) /\
           SND(EL i s2n_all_cipher_suites_gcc13_O2) + 104 <=
           libs2n_data + libs2n_data_size`,
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[s2n_all_cipher_suites_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[SND] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_PGI_VAL_ZX16_32 = prove
 (`!x:int16. val(word_zx x:int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_PGI_VAL_BOUND16 = prove
 (`!x:int16. val x < 65536`,
  GEN_TAC THEN MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_PGI_VAL_BOUND8 = prove
 (`!x:byte. val x < 256`,
  GEN_TAC THEN MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

(* regions at offsets from the image base *)
let S2N_PGI_CONTAINED_PC = prove
 (`!pc a m b n. b <= a /\ (a - b) + m <= n
     ==> contained (word (pc + a):int64,m) (word (pc + b):int64,n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word pc:int64`; `a:num`; `b:num`; `m:num`; `n:num`]
                S2N_ERGA_CONTAINED_ADD) THEN
  ASM_REWRITE_TAC[WORD_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The engine for the atoms: instances of the quantified facts, the          *)
(* containments, the abbreviations of the addresses.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_PGI_INST_FRESH vars0 =
  W(fun (asl,w) ->
    let facts = map (fun (_,th) -> concl th) asl in
    let fvs = itlist (fun (_,th) -> union (frees (concl th))) asl (frees w) in
    let fresh = filter (fun v -> type_of v = `:num` && not (mem v vars0)) fvs
      in
    let qs = filter (fun (_,th) ->
      let c = concl th in
      is_forall c && type_of(fst(dest_forall c)) = `:num` &&
      not(is_iff(snd(dest_forall c)))) asl in
    MAP_EVERY (fun (_,th) ->
      MAP_EVERY (fun v ->
        let th' = SPEC v th in
        let c = concl th' in
        if is_imp c &&
           forall (fun x -> mem x facts) (conjuncts (lhand c))
        then MAP_EVERY ASSUME_TAC (CONJUNCTS
               (MP th' (end_itlist CONJ (map (fun x -> snd(find (fun (_,t) ->
                 concl t = x) asl)) (conjuncts (lhand c))))))
        else if is_imp c then ALL_TAC
        else MAP_EVERY ASSUME_TAC (CONJUNCTS th')) fresh) qs);;

let S2N_PGI_CONTAINED_DRIVERS =
  W(fun (asl,_) ->
    let ths = map snd asl in
    let is_c th = match concl th with
        Comb(Comb(Const("contained",_),_),_) -> true | _ -> false in
    let is_n th = match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),_) -> true | _ -> false in
    let conts = filter is_c ths and novs = filter is_n ths in
    let facts = map concl ths in
    let news = ref [] in
    List.iter (fun c ->
      let (_,z) = dest_comb (concl c) in
      List.iter (fun nv ->
        let (na,nb) = (rand(rator(concl nv)), rand(concl nv)) in
        let nv' = if nb = z then Some nv
                  else if na = z then
                    Some(CONV_RULE(REWR_CONV NONOVERLAPPING_SYM) nv)
                  else None in
        match nv' with
          None -> ()
        | Some th ->
            (try
               let r = MATCH_MP CONTAINED_NONOVERLAPPING (CONJ c th) in
               if not(mem (concl r) facts) && not(mem (concl r) (map concl
                 !news))
               then news := r :: !news
             with Failure _ -> ())) novs) conts;
    MAP_EVERY ASSUME_TAC !news);;

let S2N_PGI_ABBREV_APPS =
  W(fun (asl,w) ->
    let l = lhand w in
    let c = rand(rator l) in
    let e = match rand c with
        Comb(Const(k,_), a) when mem k ["bytes64";"bytes32";"bytes16";"bytes8"]
          -> a
      | Comb(Const("bytes",_), p) -> fst(dest_pair p)
      | Comb(Const("bytelist",_), p) -> fst(dest_pair p)
      | _ -> failwith "S2N_PGI_ABBREV_APPS" in
    let is_app u =
      type_of u = `:int64` && is_comb u &&
      (let h = fst(strip_comb u) in
       is_var h || (is_const h &&
         mem (fst(dest_const h)) ["s2n_compatible_cert_gcc13_O2";
                                  "s2n_sca_eff_gcc13_O2";
                                  "s2n_sca_kex_gcc13_O2";
                                  "s2n_sca_ra_gcc13_O2";
                                  "s2n_elp_pdata_gcc13_O2"])) in
    let apps = find_terms is_app e in
    let maximal = filter (fun u -> not(exists (fun v -> v <> u &&
      can (find_term (fun x -> x = u)) v) apps)) apps in
    MAP_EVERY (fun (k,u) ->
      ABBREV_TAC (mk_eq(mk_var("addr"^string_of_int k,`:int64`),u)))
      (zip (1--length maximal) maximal));;

(* ------------------------------------------------------------------------- *)
(* The predicates JT and JC: the atoms of the precondition of I that the     *)
(* call of the extension list does not change, as predicates on the state;   *)
(* the statements of their invariance.                                       *)
(* ------------------------------------------------------------------------- *)

let (s2n_pgi_ivs,s2n_pgi_ib) = strip_forall S2N_PGG_TAIL_I_STMT;;
let (s2n_pgi_iante,s2n_pgi_iens) = dest_imp s2n_pgi_ib;;
let s2n_pgi_ipure = conjuncts s2n_pgi_iante;;
let s2n_pgi_ipre =
  (match strip_comb s2n_pgi_iens with
     (_,[_;p;_;_]) -> conjuncts (snd(dest_abs p))
   | _ -> failwith "s2n_pgi_ipre");;

let s2n_pgi_mentions v t = can (find_term (fun u -> u = v)) t;;

let s2n_pgi_in_j t =
  not(s2n_pgi_mentions `aligned_bytes_loaded` t) &&
  not(s2n_pgi_mentions `PC` t) && not(s2n_pgi_mentions `SP` t) &&
  not(s2n_pgi_mentions `X19` t) && not(s2n_pgi_mentions `X1` t) &&
  not(s2n_pgi_mentions `conn:int64` t) &&
  not(s2n_pgi_mentions `ka:int64` t) &&
  not(s2n_pgi_mentions `heap_repr:H->armstate->bool` t) &&
  not(s2n_pgi_mentions `blocks:(int64#num)list` t);;

let s2n_pgi_jatoms = filter s2n_pgi_in_j s2n_pgi_ipre;;

let s2n_pgi_tatoms =
  filter (fun a -> s2n_pgi_mentions `arr:int64` a ||
                   s2n_pgi_mentions `1048896` a ||
                   s2n_pgi_mentions `s2n_extension_id_gcc13_O2` a)
         s2n_pgi_jatoms;;
let s2n_pgi_hatoms = filter (fun a -> not(mem a s2n_pgi_tatoms))
  s2n_pgi_jatoms;;

let s2n_pgi_mk_pred name atoms =
  let body = list_mk_conj atoms in
  let vs = filter (fun v -> mem v (frees body)) s2n_pgi_ivs in
  let ty = itlist (fun v t -> mk_type("fun",[type_of v;t])) vs
                  `:armstate->bool` in
  let c = mk_var(name,ty) in
  (vs,
   new_definition(mk_eq(list_mk_comb(c,vs @ [`s:armstate`]),body)));;

let (s2n_pgi_tvars,S2N_PGI_JT) = s2n_pgi_mk_pred "S2N_PGI_JT" s2n_pgi_tatoms;;
let (s2n_pgi_hvars,S2N_PGI_JC) = s2n_pgi_mk_pred "S2N_PGI_JC" s2n_pgi_hatoms;;

let s2n_pgi_jt s = list_mk_comb(fst(strip_comb(lhs(snd(strip_forall
  (concl S2N_PGI_JT))))), s2n_pgi_tvars @ [s]);;
let s2n_pgi_jc s = list_mk_comb(fst(strip_comb(lhs(snd(strip_forall
  (concl S2N_PGI_JC))))), s2n_pgi_hvars @ [s]);;

(* the geometric part of the pure facts of I: what the proofs of the        *)
(* invariance lemmas need                                                   *)
let s2n_pgi_has_c name c =
  can (find_term (fun u -> is_const u && fst(dest_const u) = name)) c;;
let s2n_pgi_is_geometry c =
  s2n_pgi_has_c "nonoverlapping" c || s2n_pgi_has_c "ALLPAIRS" c ||
  s2n_pgi_has_c "contained" c || s2n_pgi_has_c "S2N_CHV2_STATICD" c ||
  s2n_pgi_has_c "S2N_CHV2_STATIC" c || s2n_pgi_has_c "S2N_CHV2_FOREIGN" c ||
  s2n_pgi_has_c "S2N_CHV2_MSGAPART" c || s2n_pgi_has_c "allocator_model" c ||
  (is_binary "<=" c && type_of(lhand c) = `:num`) ||
  (is_binary "<" c && type_of(lhand c) = `:num`) ||
  is_neg c ||
  (is_imp c && forall is_neg (conjuncts(snd(dest_imp c)))) ||
  c = `aligned 4096 (word pc:int64)` || c = `aligned 16 (stackpointer:int64)`;;
let s2n_pgi_gpure =
  filter (fun c -> s2n_pgi_is_geometry c &&
                   not(s2n_pgi_has_c "s2n_elg_reach_gcc13_O2" c))
         s2n_pgi_ipure;;

let S2N_PGI_JTINV_STMT =
  list_mk_forall(s2n_pgi_ivs,
    mk_imp(list_mk_conj s2n_pgi_gpure,
      mk_forall(`s:armstate`,mk_forall(`s':armstate`,
        mk_imp(mk_conj(s2n_pgi_jt `s:armstate`,
                       `S2N_PGI_MEMKEPT [(conn:int64,4280)] s s'`),
               s2n_pgi_jt `s':armstate`)))));;


(* the list of the frame of the extension list, and the invariance lemma for *)
(* the atoms that the tail H needs                                          *)
let s2n_pgi_lb =
 `APPEND [word_sub (stackpointer:int64) (word 65760),65760;
          conn:int64,4280; ka:int64,kl:num; tlsb:int64,36]
         (regions:(int64#num)list)`;;

let s2n_pgi_snap st =
  subst [st,`s:armstate`]
   `ALL (\b. read (memory :> bytes b) s = (cont:int64#num->num) b)
        (blocks:(int64#num)list)`;;

let s2n_pgi_gpure_b =
  filter (fun c -> (s2n_pgi_is_geometry c || s2n_pgi_has_c "MEM" c) &&
                   not(s2n_pgi_has_c "s2n_elg_reach_gcc13_O2" c))
         s2n_pgi_ipure;;

let S2N_PGI_JCINV_STMT =
  list_mk_forall(s2n_pgi_ivs,
    mk_imp(list_mk_conj s2n_pgi_gpure_b,
      mk_forall(`s:armstate`,mk_forall(`s':armstate`,
        mk_imp(list_mk_conj [s2n_pgi_jc `s:armstate`;
                    list_mk_comb(`S2N_PGI_MEMKEPT`,
                                [s2n_pgi_lb; `s:armstate`; `s':armstate`]);
                    s2n_pgi_snap `s:armstate`; s2n_pgi_snap `s':armstate`],
               s2n_pgi_jc `s':armstate`)))));;

(* ------------------------------------------------------------------------- *)
(* The tactics of the atoms: the kept regions of the frame, the classes of   *)
(* atoms, the read set, the containment-based separation.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_PGI_EXPAND_ALL =
  W(fun (asl,w) ->
    let is_target c =
      (let (h,args) = strip_comb c in
       is_const h && mem (fst(dest_const h)) ["ALL";"ALLPAIRS"] &&
       can (find_term (fun u ->
         u = `nonoverlapping:int64#num->int64#num->bool`)) c) in
    let ths = mapfilter (fun (_,th) ->
      if is_target (concl th) then CONJUNCTS(REWRITE_RULE[ALL; ALLPAIRS] th)
      else failwith "no") asl in
    MAP_EVERY ASSUME_TAC (List.concat ths));;

(* ------------------------------------------------------------------------- *)
(* The tactics of the atoms.                                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_pgi_kept_to_eq =
  GENL [`r:int64#num`; `s:armstate`; `s':armstate`]
    (fst(EQ_IMP_RULE(SPEC_ALL S2N_PGI_KEPT)));;

let s2n_pgi_lbt = `APPEND [word_sub (stackpointer:int64) (word 65760),65760;
                           conn:int64,4280; ka:int64,kl:num; tlsb:int64,36]
                          (regions:(int64#num)list)`;;

let S2N_PGI_PC_NORM = prove
 (`!pc a. word (pc + a):int64 = word_add (word pc) (word a)`,
  REWRITE_TAC[WORD_ADD]);;

(* arithmetic with the numeric facts that mention the variables of the goal *)
let S2N_PGI_ARITH_TAC : tactic = fun (asl,w) ->
  let numfact c =
    (is_binary "<=" c || is_binary "<" c ||
     (is_eq c && type_of(lhand c) = `:num`)) && type_of(lhand c) = `:num` in
  let facts = filter (fun (_,th) -> numfact (concl th)) asl in
  let rec close vs k =
    if k = 0 then vs else
    let vs' = itlist (fun (_,th) acc ->
      let fv = frees (concl th) in
      if exists (fun v -> mem v acc) fv &&
         forall (fun v -> type_of v = `:num` || mem v vs) fv
      then union fv acc else acc) facts vs in
    if length vs' = length vs then vs else close vs' (k - 1) in
  let gv = close (frees w) 3 in
  let rel = filter (fun (_,th) ->
    forall (fun v -> mem v gv) (frees (concl th))) facts in
  (MAP_EVERY (MP_TAC o snd) rel THEN CONV_TAC NUM_REDUCE_CONV THEN
   ARITH_TAC) (asl,w);;

let S2N_PGI_CONT0_TAC : tactic =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         S2N_ERGA_CONTAINED_TAC;
         (MATCH_MP_TAC S2N_ERGA_CONTAINED_SAME THEN S2N_PGI_ARITH_TAC);
         (MATCH_MP_TAC S2N_PGI_CONTAINED_OFF THEN S2N_PGI_ARITH_TAC);
         (REWRITE_TAC[GSYM ADD_ASSOC] THEN
          MATCH_MP_TAC S2N_PGI_CONTAINED_PC THEN S2N_PGI_ARITH_TAC)];;

let S2N_PGI_CONT_TAC : tactic = fun (asl,w) ->
  try S2N_PGI_CONT0_TAC (asl,w) with Failure _ ->
  let y = rand w in
  tryfind (fun (_,th) ->
    match concl th with
      Comb(Comb(Const("contained",_),z),y') when y' = y && z <> rand(rator w)
        ->
        (MATCH_MP_TAC S2N_PGI_CONTAINED_TRANS2 THEN EXISTS_TAC z THEN
         CONJ_TAC THENL [S2N_PGI_CONT0_TAC; ACCEPT_TAC th]) (asl,w)
    | _ -> failwith "S2N_PGI_CONT_TAC") asl;;

let S2N_PGI_ALLREG_TAC : tactic = fun (asl,w) ->
  try FIRST_ASSUM ACCEPT_TAC (asl,w) with Failure _ ->
  tryfind (fun (_,th) ->
    match concl th with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),y)),l)
        when l = `regions:(int64#num)list` ->
        (MATCH_MP_TAC S2N_PGI_ALL_CONTAINED2 THEN EXISTS_TAC y THEN
         CONJ_TAC THENL [S2N_PGI_CONT_TAC; ACCEPT_TAC th]) (asl,w)
    | _ -> failwith "S2N_PGI_ALLREG_TAC") asl;;

let S2N_PGI_CLASS1 : tactic =
  MATCH_MP_TAC S2N_PGI_MK_KEPT2 THEN EXISTS_TAC s2n_pgi_lbt THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ALL_APPEND; ALL] THEN REPEAT CONJ_TAC THEN
    FIRST [NONOVERLAPPING_TAC; S2N_PGI_ALLREG_TAC]];;

let S2N_PGI_CLASS_STATIC : tactic = fun (asl,w) ->
  tryfind (fun (_,th) ->
    match strip_comb(concl th) with
      (Const(nm,_),[pcv;r']) when nm = "S2N_CHV2_STATICD" ||
                                  nm = "S2N_CHV2_STATIC" ->
        let lem = if nm = "S2N_CHV2_STATICD" then S2N_PGI_STATICD_KEPT
                  else S2N_PGI_STATIC_KEPT in
        (MATCH_MP_TAC (SPECL [pcv;r'] lem) THEN EXISTS_TAC s2n_pgi_lbt THEN
         REPEAT CONJ_TAC THENL
          [ACCEPT_TAC th; S2N_PGI_CONT_TAC; FIRST_ASSUM ACCEPT_TAC;
           FIRST_ASSUM ACCEPT_TAC]) (asl,w)
    | _ -> failwith "S2N_PGI_CLASS_STATIC") asl;;

let S2N_PGI_CLASS2 : tactic = fun (asl,w) ->
  let negs = filter (fun th -> is_neg(concl th)) (map snd asl) in
  tryfind (fun (_,th0) ->
    let th = (try REWRITE_RULE negs th0 with Failure _ -> th0) in
    match strip_comb(concl th) with
      (Const("S2N_CHV2_FOREIGN",_),[pcv;blk;sec;r']) ->
        (MATCH_MP_TAC (SPECL [pcv;blk;`cont:int64#num->num`;sec;r']
                         S2N_PGI_FOREIGN_KEPT) THEN
         EXISTS_TAC s2n_pgi_lbt THEN REPEAT CONJ_TAC THENL
          [ACCEPT_TAC th; S2N_PGI_CONT_TAC; FIRST_ASSUM ACCEPT_TAC;
           FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
           FIRST_ASSUM ACCEPT_TAC]) (asl,w)
    | _ -> failwith "S2N_PGI_CLASS2") asl;;

let S2N_PGI_CLASS_BLOCK : tactic = fun (asl,w) ->
  tryfind (fun (_,th) ->
    match concl th with
      Comb(Comb(Const("MEM",_),b),bl) when bl = `blocks:(int64#num)list` ->
        (MATCH_MP_TAC S2N_PGI_KEPT_SUB2 THEN EXISTS_TAC b THEN
         CONJ_TAC THENL
          [S2N_PGI_CONT_TAC;
           MP_TAC(SPECL [`blocks:(int64#num)list`; `cont:int64#num->num`;
                         b; `s:armstate`; `s':armstate`] S2N_PGI_BLOCK_KEPT)
           THEN ASM_REWRITE_TAC[]]) (asl,w)
    | _ -> failwith "S2N_PGI_CLASS_BLOCK") asl;;

let S2N_PGI_JC_KEPT : tactic =
  FIRST [S2N_PGI_CLASS_STATIC; S2N_PGI_CLASS1; S2N_PGI_CLASS2;
         S2N_PGI_CLASS_BLOCK];;

(* the conditional lists of the read set, when their condition is decided   *)
let S2N_PGI_RS_COND : tactic =
  W(fun (asl,w) ->
    let negs = filter (fun th -> is_neg(concl th)) (map snd asl) in
    let ths = mapfilter (fun (_,th) ->
      let c = concl th in
      match c with
        Comb(Comb(Const("ALL",_),Comb(Comb(Comb(Const("S2N_CHV2_FOREIGN",_),
            _),_),_)),l) when is_cond l ->
          let th' = REWRITE_RULE negs th in
          if concl th' = c then failwith "same"
          else REWRITE_RULE[ALL_APPEND; ALL; S2N_PGI_ALL_LOS; S2N_CHV2_BLK] th'
      | _ -> failwith "no") asl in
    MAP_EVERY ASSUME_TAC (List.concat (map CONJUNCTS ths)));;

(* the atom: goal read C s' = v, with read C s = v among the assumptions *)
let S2N_PGI_ATOM_TAC vars0 (kept_tac : tactic) =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
   (S2N_PGT_UNGUARD THEN S2N_PGI_INST_FRESH vars0 THEN
    S2N_PGT_EXPAND_COPIES THEN S2N_PGT_UNGUARD THEN
    S2N_PGI_RS_COND THEN S2N_PGI_INST_FRESH vars0 THEN
    S2N_PGI_ABBREV_APPS THEN S2N_PGI_CONTAINED_DRIVERS THEN
    W(fun (asl,w) ->
      let l = lhand w in
      let s' = rand l and c = rand(rator l) in
      let bc = rand c in
      let (kth,e) = match bc with
          Comb(Const("bytes64",_),a) ->
            (SPEC a (el 0 (CONJUNCTS S2N_PGI_KEPT_READS)),a)
        | Comb(Const("bytes32",_),a) ->
            (SPEC a (el 1 (CONJUNCTS S2N_PGI_KEPT_READS)),a)
        | Comb(Const("bytes16",_),a) ->
            (SPEC a (el 2 (CONJUNCTS S2N_PGI_KEPT_READS)),a)
        | Comb(Const("bytes8",_),a) ->
            (SPEC a (el 3 (CONJUNCTS S2N_PGI_KEPT_READS)),a)
        | Comb(Const("bytelist",_),p) ->
            let (a,n) = dest_pair p in
            (SPECL [a;n] (el 4 (CONJUNCTS S2N_PGI_KEPT_READS)),a)
        | Comb(Const("bytes",_),p) ->
            (ISPEC p s2n_pgi_kept_to_eq,fst(dest_pair p))
        | _ -> failwith "S2N_PGI_ATOM_TAC: kind" in
      let sth = find (fun th -> match concl th with
          Comb(Comb(Const("=",_),l1),_) ->
            is_comb l1 && is_comb(rator l1) && rand(rator l1) = c &&
            rand l1 <> s'
        | _ -> false) (map snd asl) in
      let s = rand(lhand(concl sth)) in
      let eqn = mk_eq(l,mk_comb(rator l,s)) in
      SUBGOAL_THEN eqn (fun th -> REWRITE_TAC[th] THEN
                                  FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC kth THEN kept_tac))];;

let S2N_PGI_MAPIN_TAC : tactic =
  MATCH_MP_TAC S2N_PGI_ALL_KEEP THEN EXISTS_TAC `s:armstate` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `r:int64#num` THEN DISCH_TAC THEN
    MATCH_MP_TAC s2n_pgi_kept_to_eq THEN
    SUBGOAL_THEN `S2N_CHV2_FOREIGN pc blocks sec (r:int64#num)` ASSUME_TAC
      THENL
       [FIRST_ASSUM(fun th -> match concl th with
          Comb(Comb(Const("ALL",_),Comb(Comb(Comb(Const("S2N_CHV2_FOREIGN",_),
            _),_),_)),Comb(Comb(Comb(Comb(Comb(Comb(Comb(
            Const("s2n_map_pieces_gcc13_O2",_),_),_),_),_),_),_),_)) ->
            MP_TAC(REWRITE_RULE[GSYM ALL_MEM] th) THEN
            DISCH_THEN(MP_TAC o SPEC `r:int64#num`) THEN
            FIRST_ASSUM(fun mth -> if concl mth = `MEM (r:int64#num)
              (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval)`
              then DISCH_THEN(ACCEPT_TAC o C MP mth) else NO_TAC)
        | _ -> NO_TAC);
        ALL_TAC] THEN
    MATCH_MP_TAC (SPECL [`pc:num`; `blocks:(int64#num)list`;
      `cont:int64#num->num`; `sec:int64`; `r:int64#num`; `r:int64#num`]
      S2N_PGI_FOREIGN_KEPT) THEN
    EXISTS_TAC s2n_pgi_lbt THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; MATCH_ACCEPT_TAC S2N_PGI_CONTAINED_REFL2;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]];;

(* the copies of the assumptions with the definitions of the regions
   unfolded *)
let S2N_PGI_UNFOLD_COPIES : tactic =
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      let c = concl th in
      if s2n_pgi_has_c "S2N_CHV2_MSGAPART" c ||
         s2n_pgi_has_c "S2N_CHV2_STATICD" c
      then REWRITE_RULE[S2N_CHV2_MSGAPART; S2N_CHV2_STATICD; ALL] th
      else failwith "no") asl in
    MAP_EVERY STRIP_ASSUME_TAC ths);;

let s2n_pgi_readset_tac : tactic =
  W(fun (asl,w) ->
    let rs = snd(find (fun (_,th) -> let c = concl th in
      s2n_pgi_has_c "S2N_CHV2_READSET" c && s2n_pgi_has_c "ALL" c) asl) in
    let rs' = REWRITE_RULE[S2N_CHV2_READSET; ALL_APPEND; ALL; S2N_PGI_ALL_LOS;
                           S2N_CHV2_BLK] rs in
    MAP_EVERY ASSUME_TAC (CONJUNCTS rs'));;


(* a region contained in one that is apart from z is apart from z *)
let S2N_PGI_NOV_CONTAINED = prove
 (`!(x:int64#num) (y:int64#num) (z:int64#num).
     contained x y /\ nonoverlapping y z ==> nonoverlapping x z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`x:int64#num`; `y:int64#num`; `[z:int64#num]`]
           S2N_PGI_ALL_CONTAINED2) THEN
  ASM_REWRITE_TAC[ALL]);;

let S2N_PGI_NOV_TAC : tactic = fun (asl,w) ->
  let x = rand(rator w) and z = rand w in
  tryfind (fun (_,th) ->
    match concl th with
      Comb(Comb(Const("nonoverlapping",_),y),z') when z' = z && y <> x ->
        (MATCH_MP_TAC S2N_PGI_NOV_CONTAINED THEN EXISTS_TAC y THEN
         CONJ_TAC THENL [S2N_PGI_CONT_TAC; ACCEPT_TAC th]) (asl,w)
    | Comb(Comb(Const("nonoverlapping",_),z'),y) when z' = z && y <> x ->
        (MATCH_MP_TAC S2N_PGI_NOV_CONTAINED THEN EXISTS_TAC y THEN
         CONJ_TAC THENL [S2N_PGI_CONT_TAC;
           ACCEPT_TAC(ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th)]) (asl,w)
    | _ -> failwith "S2N_PGI_NOV_TAC") asl;;

(* ------------------------------------------------------------------------- *)
(* The invariance lemma of the atoms of the tables (JT).                     *)
(* ------------------------------------------------------------------------- *)

let s2n_pgi_nz2808 =
  SUBGOAL_THEN `~(word_add (conn:int64) (word 2808) = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PGT_NZ_ADD THEN
    FIRST_X_ASSUM(fun th -> if concl th = `val (conn:int64) + 4280 <= 2 EXP 64`
                            then MP_TAC th else NO_TAC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC];;

let s2n_pgi_jt_kept =
  MATCH_MP_TAC S2N_PGI_MK_KEPT2 THEN EXISTS_TAC `[(conn:int64,4280)]` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    FIRST [S2N_PGI_NOV_TAC; NONOVERLAPPING_TAC]];;

let S2N_PGI_JTINV = prove(S2N_PGI_JTINV_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  S2N_PGT_EXPAND_COPIES THEN S2N_PGI_EXPAND_ALL THEN s2n_pgi_nz2808 THEN
  S2N_PGT_UNGUARD THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  REWRITE_TAC[S2N_PGI_JT] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  S2N_PGI_ATOM_TAC s2n_pgi_ivs s2n_pgi_jt_kept);;

(* ------------------------------------------------------------------------- *)
(* The invariance lemma of the facts that tail H needs (JC).                 *)
(* ------------------------------------------------------------------------- *)

let s2n_pgi_wirefact =
  SUBGOAL_THEN `!k. k < val (word_subword (csz:int32) (1,16):int16)
                    ==> ~(wire:int64 = word 0)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> if concl th =
      `~((word_subword (csz:int32) (1,16):int16) = word 0)
       ==> ~(wire:int64 = word 0)` then MATCH_MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[GSYM VAL_EQ_0] THEN
    UNDISCH_TAC `k < val (word_subword (csz:int32) (1,16):int16)` THEN
    ARITH_TAC;
    ALL_TAC];;

let s2n_pgi_statd_fact =
  SUBGOAL_THEN `S2N_CHV2_STATICD pc
                 (word(pc + libs2n_data):int64,libs2n_data_size)` ASSUME_TAC
  THENL [REWRITE_TAC[S2N_CHV2_STATICD; S2N_PGI_CONTAINED_REFL2]; ALL_TAC];;

let s2n_pgi_statics_ok =
  SUBGOAL_THEN
   `ALL (\y. ALL (nonoverlapping y)
        (APPEND [word_sub (stackpointer:int64) (word 65760),65760;
                 conn:int64,4280; ka:int64,kl:num; tlsb:int64,36]
                (regions:(int64#num)list)))
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size]` ASSUME_TAC THENL
   [REWRITE_TAC[ALL; ALL_APPEND] THEN REPEAT CONJ_TAC THEN
    FIRST [NONOVERLAPPING_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC];;

let s2n_pgi_bounds =
  ASSUME_TAC(ISPEC `cnt:byte` S2N_PGI_VAL_BOUND8) THEN
  ASSUME_TAC(ISPEC `ecnt:byte` S2N_PGI_VAL_BOUND8) THEN
  ASSUME_TAC(ISPEC `ncs:int16` S2N_PGI_VAL_BOUND16) THEN
  ASSUME_TAC(ISPEC `word_subword (csz:int32) (1,16):int16`
                   S2N_PGI_VAL_BOUND16) THEN
  ASSUME_TAC S2N_PGI_TABLE_BOUNDS;;

let s2n_pgi_jc_norm =
  CONV_TAC(DEPTH_CONV (S2N_VAL_WORD_NUMERAL_CONV ORELSEC NUM_RED_CONV)) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV
    (S2N_VAL_WORD_NUMERAL_CONV ORELSEC NUM_RED_CONV))) THEN
  REWRITE_TAC[ADD_CLAUSES; S2N_PGI_VAL_ZX16_32] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; S2N_PGI_VAL_ZX16_32]);;

let s2n_pgi_jc_atom_tac : tactic =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("ALL",_),_),_) -> S2N_PGI_MAPIN_TAC
    | _ -> S2N_PGI_ATOM_TAC s2n_pgi_ivs S2N_PGI_JC_KEPT);;

let S2N_PGI_JCINV = prove(S2N_PGI_JCINV_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  S2N_PGT_EXPAND_COPIES THEN S2N_PGI_EXPAND_ALL THEN s2n_pgi_nz2808 THEN
  S2N_PGT_UNGUARD THEN s2n_pgi_wirefact THEN s2n_pgi_statd_fact THEN
  s2n_pgi_readset_tac THEN S2N_PGI_UNFOLD_COPIES THEN
  s2n_pgi_statics_ok THEN s2n_pgi_bounds THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  REWRITE_TAC[S2N_PGI_JC; s2n_sca_wire_gcc13_O2; s2n_sca_data_gcc13_O2;
              s2n_map_in_gcc13_O2] THEN STRIP_TAC THEN
  s2n_pgi_jc_norm THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN s2n_pgi_jc_atom_tac);;
