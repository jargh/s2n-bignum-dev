(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Keeping the pieces of the map in the proofs that use                      *)
(* s2n_map_lookup_regs_spec.ml (s2n_map_lookup_regs_proof.ml,                *)
(* s2n_find_cert_matches_regs_proof.ml and                                   *)
(* s2n_conn_find_name_matching_certs_keep_proof.ml). The state fact          *)
(* s2n_map_in_gcc13_O2 (all the pieces of the map have their contents) is    *)
(* not an atomic fact about memory, so the simulation does not carry it      *)
(* from step to step. Here it is kept through any frame that writes          *)
(* registers, flags and regions apart from every piece, as the snapshots of  *)
(* utils/alloc_call.ml are.                                                  *)
(*                                                                           *)
(* S2N_MIF_UPDATE_TAC sv adds s2n_map_in_gcc13_O2 .. sv from the same fact   *)
(* about an earlier state sb and the frame (MAYCHANGE ..) sb sv among the    *)
(* assumptions, with the apartness of every piece from the frame, given as   *)
(* ALL (nonoverlapping x) (s2n_map_pieces_gcc13_O2 ..) for each region x     *)
(* that the frame writes (S2N_MIF_SPLIT_TAC makes those from the             *)
(* statements' ALL (\r. ALL (nonoverlapping r) [..]) form;                   *)
(* S2N_MIF_ALL_NOV_TAC proves such a fact for a region inside a larger       *)
(* one). S2N_MIF_SIM_TAC is S2N_SUBROUTINE_SIM_TAC for a callee whose        *)
(* precondition has such facts about the pieces (S2N_MIF_ALL_LAM_TAC proves  *)
(* them from the apartness facts of the caller).                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_map_lookup_regs_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

(* ------------------------------------------------------------------------- *)
(* Lemmas about ALL (\r. read (memory :> bytes r) s = c r) l and about       *)
(* lists of regions that are apart from a region.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_MIF_ORTH = prove
 (`!(a:int64) m b n.
     nonoverlapping (a,m) (b,n)
     ==> orthogonal_components (memory :> bytes(a,m)) (memory :> bytes(b,n))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ORTHOGONAL_COMPONENTS_COMPOSE_RIGHT THEN
  CONJ_TAC THENL
   [CONV_TAC VALID_COMPONENT_CONV;
    ASM_REWRITE_TAC[ORTHOGONAL_COMPONENTS_BYTES; DIMINDEX_64;
                    GSYM nonoverlapping]]);;

let S2N_MIF_ALL_KEEP = prove
 (`!(l:(int64#num)list) (c:int64#num->num) (s:armstate) (s':armstate).
     ALL (\r. read (memory :> bytes r) s = c r) l /\
     (!r. MEM r l ==> read (memory :> bytes r) s' = read (memory :> bytes r) s)
     ==> ALL (\r. read (memory :> bytes r) s' = c r) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_MIF_ASSIGNS_ORTH = prove
 (`!(l:(int64#num)list) (c:int64#num->num) (d:(armstate,A)component).
     orthogonal_components d memory
     ==> !s s'. ALL (\r. read (memory :> bytes r) s = c r) l /\
                ASSIGNS d s s'
                ==> ALL (\r. read (memory :> bytes r) s' = c r) l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ASSIGNS_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y:A`
    (SUBST_ALL_TAC o SYM))) THEN
  MATCH_MP_TAC S2N_MIF_ALL_KEEP THEN
  EXISTS_TAC `s:armstate` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `r:int64#num` THEN DISCH_TAC THEN
  MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
  MATCH_MP_TAC ORTHOGONAL_COMPONENTS_SUB_LEFT THEN
  ONCE_REWRITE_TAC[ORTHOGONAL_COMPONENTS_SYM] THEN ASM_REWRITE_TAC[]);;

let S2N_MIF_ASSIGNS_MEM = prove
 (`!(l:(int64#num)list) (c:int64#num->num) (a:int64) k.
     ALL (nonoverlapping (a,k)) l
     ==> !s s'. ALL (\r. read (memory :> bytes r) s = c r) l /\
                ASSIGNS (memory :> bytes(a,k)) s s'
                ==> ALL (\r. read (memory :> bytes r) s' = c r) l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ASSIGNS_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y:num`
    (SUBST_ALL_TAC o SYM))) THEN
  MATCH_MP_TAC S2N_MIF_ALL_KEEP THEN
  EXISTS_TAC `s:armstate` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `r:int64#num` THEN DISCH_TAC THEN
  MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
  SUBGOAL_THEN `?a' k'. r = (a':int64,k':num)` STRIP_ASSUME_TAC THENL
   [MESON_TAC[PAIR]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MATCH_MP_TAC S2N_MIF_ORTH THEN
  UNDISCH_TAC `MEM (a':int64,k':num) l` THEN
  UNDISCH_TAC `ALL (nonoverlapping (a:int64,k:num)) l` THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_MIF_NOV_SYM = prove
 (`!x y:int64#num. nonoverlapping x y ==> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_MIF_ALL_AND = prove
 (`!(P:A->bool) (Q:A->bool) l. ALL (\x. P x /\ Q x) l <=> ALL P l /\ ALL Q l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ALL] THEN
  CONV_TAC TAUT);;

let S2N_MIF_SWAP1 = prove
 (`!(l:(int64#num)list) (x:int64#num).
     ALL (\r. nonoverlapping r x) l ==> ALL (nonoverlapping x) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_MIF_NOV_SYM THEN
  ASM_SIMP_TAC[]);;

let S2N_MIF_SWAP2 = prove
 (`!(l:(int64#num)list) (x:int64#num).
     ALL (nonoverlapping x) l ==> ALL (\r. nonoverlapping r x) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_MIF_NOV_SYM THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* S2N_MIF_SPLIT_TAC: the facts ALL (nonoverlapping x) l (l the pieces) for  *)
(* the regions x of each assumption ALL (\r. ALL (nonoverlapping r) [x1;..]) *)
(* l (or the same with the inner ALL expanded).                              *)
(* ------------------------------------------------------------------------- *)

let S2N_MIF_SPLIT_TAC =
  W(fun (asl,w) ->
    MAP_EVERY (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("ALL",_),(Abs(_,_) as f)),l)
          when type_of l = `:(int64#num)list` &&
               can (find_term (fun t -> is_const t &&
                    fst(dest_const t) = "s2n_map_pieces_gcc13_O2")) l ->
          let rth = (REWRITE_CONV[ALL; S2N_MIF_ALL_AND] THENC
                     REWRITE_CONV[S2N_MIF_ALL_AND]) (concl th) in
          let th' = try EQ_MP rth th with Failure _ -> th in
          MAP_EVERY (fun c ->
            try ASSUME_TAC(MATCH_MP S2N_MIF_SWAP1 c) with Failure _ ->
            try ASSUME_TAC(CONV_RULE(DEPTH_CONV ETA_CONV) c)
            with Failure _ -> ALL_TAC)
            (CONJUNCTS th')
      | _ -> ALL_TAC) asl);;

(* ------------------------------------------------------------------------- *)
(* S2N_MIF_ALL_NOV_TAC: ALL (nonoverlapping (a,k)) l from the facts          *)
(* ALL (nonoverlapping x) l among the assumptions (their instances for an    *)
(* arbitrary piece, in the plain form of nonoverlapping that the simulation  *)
(* uses). It must come before NONOVERLAPPING_TAC in an ORELSE, which does    *)
(* not fail on such a goal.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_MIF_ALL_NOV_TAC =
  W(fun (asl,w) ->
    let l = rand w in
    let facts = filter (fun th ->
      match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),l') ->
          l' = l
      | _ -> false) (map snd asl) in
    let rb = genvar `:int64` and rlen = genvar `:num` in
    let mem = mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                              mk_pair(rb,rlen)),l) in
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [rb; rlen] THEN DISCH_TAC THEN
    MAP_EVERY (fun th ->
      ASSUME_TAC(MP (SPEC (mk_pair(rb,rlen)) (REWRITE_RULE[GSYM ALL_MEM] th))
                    (ASSUME mem))) facts THEN
    NONOVERLAPPING_TAC THEN NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The frame: S2N_MIF_FRAME_TAC proves                                       *)
(* !s s'. s2n_map_in .. s /\ R s s' ==> s2n_map_in .. s' for a concrete R,   *)
(* and S2N_MIF_UPDATE_TAC sv uses it with the frame among the assumptions.   *)
(* ------------------------------------------------------------------------- *)

let is_s2n_map_in tm =
  match strip_comb tm with
    Const("s2n_map_in_gcc13_O2",_),[_;_;_;_;_;_;_;_;_] -> true
  | _ -> false;;

(* Prove !s s'. ALL (\r. read (memory :> bytes r) s = c r) l /\ R s s'       *)
(* ==> ALL (...) s' for a concrete frame R, with ALL (nonoverlapping x) l    *)
(* among the assumptions for the regions x that R writes.                    *)

let S2N_MIF_FRAME_TAC =
  let bytes_comp rg =
    mk_binop `(:>):(armstate,int64->byte)component->
                   ((int64->byte),num)component->(armstate,num)component`
             `memory:(armstate,int64->byte)component`
             (mk_comb(`bytes:int64#num->((int64->byte),num)component`,rg)) in
  W(fun (asl,w) ->
    let s,bod = dest_forall w in
    let s',bod' = dest_forall bod in
    let all_s = lhand(lhand bod') in
    let pl = rand all_s in
    let mvr = rator(rand(snd(dest_abs(rand(rator all_s))))) in
    let orth_th = SPECL [pl; mvr] S2N_MIF_ASSIGNS_ORTH
    and mem_th = SPECL [pl; mvr] S2N_MIF_ASSIGNS_MEM in
    let mem_side_tac = FIRST [S2N_MIF_ALL_NOV_TAC; ALL_NONOVERLAPPING_TAC] in
    let leaf_tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
      | Comb(Const("ASSIGNS",_),c) ->
          (match (try Some(memory_range_of c) with Failure _ -> None) with
             Some rg ->
               (if c = bytes_comp rg
                then MATCH_MP_TAC mem_th THEN mem_side_tac
                else MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
                     EXISTS_TAC
                      (mk_icomb(`ASSIGNS:(armstate,num)component->
                                         armstate->armstate->bool`,
                                bytes_comp rg)) THEN
                     REWRITE_TAC[ETA_AX] THEN
                     CONJ_TAC THENL
                      [SUBSUMED_ASSIGNS_TAC;
                       MATCH_MP_TAC mem_th THEN mem_side_tac]) g
           | None ->
             (MATCH_MP_TAC orth_th THEN
              CONV_TAC ORTHOGONAL_COMPONENTS_CONV) g)
      | _ -> failwith "S2N_MIF_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

(* S2N_MIF_UPDATE_TAC sv: with s2n_map_in_gcc13_O2 .. sb and a frame from sb *)
(* to sv among the assumptions (for some sb), add s2n_map_in_gcc13_O2 .. sv. *)

let S2N_MIF_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snaps = filter (fun (_,th) -> is_s2n_map_in(concl th)) asl in
    if exists (fun (_,th) -> rand(concl th) = sv) snaps then ALL_TAC gl else
    let snap_th,tr_th = tryfind (fun (_,th) ->
      let sb = rand(concl th) in
      (th,snd(find (is_frame_between sb sv o snd) asl))) snaps in
    let sb = rand(concl snap_th) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),
                REWRITE_TAC[s2n_map_in_gcc13_O2] THEN S2N_MIF_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    ASSUME_TAC nth gl;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions of the image whose precondition has facts about the    *)
(* pieces: S2N_SUBROUTINE_SIM_TAC of utils/s2n_tls.ml, with the discharge of *)
(* its precondition extended to ALL (nonoverlapping (a,k)) l and to the form *)
(* ALL (\r. nonoverlapping r x1 /\ nonoverlapping r x2 ..) l.                *)
(* ------------------------------------------------------------------------- *)

(* ALL (\r. nonoverlapping r x1 /\ nonoverlapping r x2 ..) l, the form that  *)
(* ALL (\r. ALL (nonoverlapping r) [x1; x2; ..]) l has when expanded         *)

let S2N_MIF_ALL_LAM_TAC =
  REWRITE_TAC[S2N_MIF_ALL_AND] THEN REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC S2N_MIF_SWAP2 THEN S2N_MIF_ALL_NOV_TAC;
         TRY(CONV_TAC(DEPTH_CONV ETA_CONV)) THEN S2N_MIF_ALL_NOV_TAC];;

let S2N_MIF_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_MIF_SIM_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      (S2N_MIF_ALL_NOV_TAC ORELSE S2N_MIF_ALL_LAM_TAC ORELSE
       NONOVERLAPPING_TAC ORELSE
       DISJ1_TAC THEN NONOVERLAPPING_TAC ORELSE
       DISJ2_TAC THEN NONOVERLAPPING_TAC);
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
          (PRINT_GOAL_TAC THEN FAIL_TAC
            "S2N_MIF_SIM_TAC: could not discharge the precondition"));;
