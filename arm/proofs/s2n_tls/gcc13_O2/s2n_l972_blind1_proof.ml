(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* S2N_L972K_BLIND1: THE KEPT PARTS OF THE INVARIANT AT THE TAIL L972 OF THE *)
(* WRITE PASS HOLD AT EVERY STATE THAT AGREES WITH THE ENTRY STATE OUTSIDE   *)
(* THE 25 REGIONS THAT THE TAIL WRITES ON THE BYTES THAT ARE IN A LIVE BLOCK *)
(* OR APART FROM THE REGIONS OF THE ALLOCATOR (s2n_l972k_blind1_spec.ml).    *)
(*                                                                           *)
(* The proof of S2N_L972K_BLIND0 (s2n_l972_kept_proof.ml) with the transfer  *)
(* lemmas of the kind of the read driver (S2N_IKH_ZC_AGREE_RIO of            *)
(* s2n_ikh_zone.ml): besides the apartness of the window from the zone and   *)
(* the agreement of the statement, each lemma has the fact that every region *)
(* of the zone is apart from the regions of the allocator or in a live block *)
(* (S2N_L972K_ZRIO): the pieces of the connection and the blocks of L are in *)
(* live blocks, the first page, the image, its data and the region of the    *)
(* callbacks are apart from the regions (s2n_srv_apart_fixed), and the       *)
(* cipher suite pointer of the secure parameters is in that live block. The  *)
(* facts about the entry state are those of the proof of S2N_L972K_BLIND0.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972k_blind1_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_kept_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The zone is made of regions apart from the regions of the allocator or in *)
(* live blocks.                                                              *)
(* ------------------------------------------------------------------------- *)

(* the known regions of the environment are apart from the regions of the  *)
(* allocator                                                               *)
let S2N_L972K_KN_RIO = prove
 (`!pc tlsb ea el (ka:int64) kl (io:int64) iol eloc
    (regions:(int64#num)list).
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions
     ==> ALL (\k. ALL (nonoverlapping k) regions)
           [word 0,4096; word pc,846976; word(pc + 1016080),205832; io,iol]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_apart_fixed; ALLPAIRS; ALL; ALL_APPEND] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the zone is made of regions that are apart from the regions of the        *)
(* allocator or in a live block: S2N_IKH_ZONE_RIO with the known regions     *)
(* that may be in a live block as well                                       *)
let S2N_L972K_ZONE_RIO = prove
 (`!conn CP K L (regions:(int64#num)list) (lv:(int64#num)list).
     ALL (\p. FST p + SND p <= s2n_connection_size) CP /\
     MEM (conn,s2n_connection_size) lv /\
     ALL (\k. ALL (nonoverlapping k) regions \/ EX (contained k) lv) K /\
     ALL (\b. MEM b lv) L
     ==> ALL (\z. ALL (nonoverlapping z) regions \/ EX (contained z) lv)
           (s2n_ikh_zone conn CP K L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_ikh_zone; ALL_APPEND; s2n_ikh_pieces] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `ALL (\p. FST p + SND p <= s2n_connection_size) CP` THEN
    SPEC_TAC(`CP:(num#num)list`,`CP:(num#num)list`) THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; ALL] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_MEM_EX THEN
      EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `ALL (\b. MEM b (lv:(int64#num)list))
                   (L:(int64#num)list)` THEN
    REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN REPEAT STRIP_TAC THEN
    DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_MEM_EX THEN
    EXISTS_TAC `x:int64#num` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SPEC_TAC(`x:int64#num`,`x:int64#num`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; CONTAINED_REFL]]]);;

(* the zone of the tail: the hypothesis of the transfer lemmas             *)
let S2N_L972K_ZRIO = prove
 (`!pc tlsb ea el (ka:int64) kl (io:int64) iol eloc
    (regions:(int64#num)list) (live:H->(int64#num)list) (h:H) (conn:int64)
    (sec:int64) (HB:(int64#num)list).
     s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions /\
     MEM (conn,s2n_connection_size) (live h) /\ MEM (sec,952) (live h)
     ==> ALL (\z. ALL (nonoverlapping z) regions \/ EX (contained z) (live h))
           (s2n_ikh_zone conn
              [(0,184); (232,48); (568,4); (592,1184); (1789,107);
               (1909,20); (2026,6); (2036,2244)]
              [word 0,4096; word pc,846976; word(pc + 1016080),205832;
               io,iol; sec,8]
              (FILTER (\b. ~(MEM b HB)) (live h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_srv_apart_fixed" th
    then ASSUME_TAC(MATCH_MP S2N_L972K_KN_RIO th) else NO_TAC) THEN
  MATCH_MP_TAC S2N_L972K_ZONE_RIO THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(fun th -> if is_comb(concl th) && ikh_is_all (concl th)
        then MP_TAC(REWRITE_RULE[ALL] th) else NO_TAC) THEN
    REWRITE_TAC[ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_MEM_EX THEN
    EXISTS_TAC `(sec:int64,952)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The transfer lemmas.                                                      *)
(* ------------------------------------------------------------------------- *)

(* the transfer lemma of a part for states that agree outside W on the     *)
(* bytes that are in a live block or apart from the regions of the         *)
(* allocator (s2n_ikh_xf_build_rio of s2n_ikh_gen.ml, for agreement lemmas *)
(* with hypotheses besides the agreement of the read set or with nested    *)
(* implications)                                                           *)
let s2n_l972k_xf_build_rio (alem:thm) (zlem:thm) : thm =
  let a = xf_rename_apart "_x" alem and z = xf_rename_apart "_x" zlem in
  let (aants, acon) = xf_flat_imps (concl a) in
  let agr = find xf_is_agree aants in
  let (r,s,s') = xf_dest_agree agr in
  let (use_eq,q) = (match acon with
                      Comb(Comb(Const("=",_),_),rr) -> (true,rr)
                    | _ -> (false,last aants)) in
  let extras = filter (fun t -> not (xf_is_agree t) && not (t = q)) aants in
  let (zants, zcon) = xf_flat_imps (concl z) in
  let r0 = rand zcon in
  let inst = term_match [] r0 r in
  let z1 = INSTANTIATE_ALL inst z in
  let zants1 = map (instantiate inst) zants in
  let zcon1 = instantiate inst zcon in
  let zargs = snd(strip_comb(rator zcon1)) in
  let w = mk_var("W_x",`:(int64#num)list`) in
  let regions = mk_var("regions_x",`:(int64#num)list`) in
  let lv = mk_var("lv_x",`:(int64#num)list`) in
  let zf = list_mk_icomb "s2n_ikh_zf" (zargs @ [w]) in
  let zone = list_mk_icomb "s2n_ikh_zone" zargs in
  let zrio = vsubst [zone,`ZN:(int64#num)list`;
                     regions,`regions:(int64#num)list`;
                     lv,`lv:(int64#num)list`]
    `ALL (\z:int64#num.
            ALL (nonoverlapping z) regions \/ EX (contained z) lv) ZN` in
  let bag = vsubst [w,`W:(int64#num)list`;
                    regions,`regions:(int64#num)list`;
                    lv,`lv:(int64#num)list`; s,`s:armstate`; s',`s':armstate`]
    `!a:int64. ALL (nonoverlapping (a,1)) W /\
               (ALL (nonoverlapping (a,1)) regions \/
                EX (contained (a,1)) lv)
               ==> read (memory :> bytes8 a) s' =
                   read (memory :> bytes8 a) s` in
  let ant = list_mk_conj ([zf; bag; zrio] @ zants1 @ extras @ [q]) in
  let facts = CONJUNCTS (ASSUME ant) in
  let rec go th =
    if is_imp (concl th) then
      go (MP th (xf_prove_from facts (fst(dest_imp(concl th)))))
    else th in
  let zc_th = go z1 in
  let zf_th = el 0 facts and bag_th = el 1 facts and zrio_th = el 2 facts in
  let zca = ISPECL (zargs @ [w; r; s; s'; regions; lv]) S2N_IKH_ZC_AGREE_RIO in
  let ag_th = MP zca (CONJ zf_th (CONJ zc_th (CONJ zrio_th bag_th))) in
  let rec prove_ant t =
    if is_conj t then CONJ (prove_ant (lhand t)) (prove_ant (rand t))
    else if xf_is_agree t then ag_th else xf_prove_from facts t in
  let rec apply th =
    if is_imp (concl th)
    then apply (MP th (prove_ant (fst(dest_imp(concl th))))) else th in
  let a_th = apply a in
  let res = if use_eq then EQ_MP (SYM a_th) (last facts) else a_th in
  let th = DISCH ant res in
  GENL (frees (concl th)) th;;

(* the transfer lemmas of the parts of s2n_l972k_kept1, of the ties and of *)
(* the pending input for a zone                                            *)
let l972k_build_table_rio (cp:term) (k:term) (sel:term)
    : (string * thm) list * thm option * thm * string list =
  let tpls = l972k_reused @ l972k_templates in
  let (ok,bad) = ikh_prove_all cp k sel tpls in
  let tbl = List.concat (map (fun (n,a,t) ->
      try [n, s2n_l972k_xf_build_rio a (assoc t ok)] with Failure _ -> [])
    l972k_parts) in
  let tbl = ("s2n_int_heap",
             s2n_l972k_xf_build_rio S2N_L972K_AGREE_HEAP_INT
               (assoc "HEAP_INT" ok)) :: tbl in
  let tie = (try Some(s2n_l972k_xf_build_rio S2N_AGREE_TIE (assoc "IO" ok))
             with Failure _ -> None) in
  let pend = s2n_l972k_xf_build_rio S2N_AGREE_PENDING_IN_EQ
               (assoc "PENDING_IN" ok) in
  let uncovered = List.concat (map (fun (n,_,t) ->
      if can (assoc n) tbl then [] else [n ^ " (" ^ t ^ ")"]) l972k_parts) in
  (tbl, tie, pend, uncovered);;

let (l972k_tbl1,l972k_tie1,l972k_pend1,l972k_unc1) =
  l972k_build_table_rio l972k_cp hfrk_k l972k_sel;;

let () = if l972k_unc1 <> [] || l972k_tie1 = None
         then failwith "the zone of the tail L972 (RIO): uncovered parts";;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

(* the hypothesis of the transfer lemmas about the zone of the tail        *)
let l972k_zrio_tac : tactic =
  MP_TAC(SPECL [`pc:num`; `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`;
        `kl:num`; `io:int64`; `iol:num`; `eloc:int64`;
        `regions:(int64#num)list`; `live:H->(int64#num)list`; `h:H`;
        `conn:int64`; hfrk_sec_t; `s2n_l972k_hb (conn:int64) (s:armstate)`]
        S2N_L972K_ZRIO) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC];;

(* the part of the stuffers and the pointers                               *)
let l972k1_misc_tac : tactic =
  FIRST_ASSUM(fun th ->
      if negw_has_head "s2n_int_bufs" th then
        ASSUME_TAC(MATCH_MP (SPECL [`conn:int64`;
          `live:H->(int64#num)list`; `h:H`; `s:armstate`]
          S2N_L972K_BUFS_KEEP) th)
      else NO_TAC) THEN
  SUBGOAL_THEN `~(conn:int64 = word 0)` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`pc:num`; `sk:num`; `n:num`; `stackpointer:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`; `kl:num`;
        `blocked:int64`; `io:int64`; `iol:num`; `eloc:int64`;
        `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
        `conn:int64`] S2N_HFRK_NONNULL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  ASSUME_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_L972K_HB_NONNULL);;

let l972k1_prep_tac : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN l972k_unfold_tac THEN
  hfrk_blocks_tac THEN l972k_stuffers_tac THEN
  l972k_stuffer_facts 1872 THEN l972k_stuffer_facts 1752 THEN
  l972k_bit0_tac THEN l972k_iofacts_tac THEN l972k_outfacts_tac THEN
  l972k_pkg_tac THEN l972k_ohwm_tac THEN l972k_hbmem_tac THEN
  l972k_zf_inst_tac THEN l972k_zrio_tac THEN l972k1_misc_tac;;

let l972k1_tie_thm = match l972k_tie1 with
    Some t -> t | None -> failwith "l972k_tie1";;

let l972k1_transfer_tac : tactic =
  REWRITE_TAC[s2n_l972k_kept1] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_IKH_XFER_TAC l972k_tbl1;
         S2N_XFER_TAC l972k_pend1;
         S2N_XFER_TAC l972k1_tie_thm];;

let S2N_L972K_BLIND1_PROVED = prove(S2N_L972K_BLIND1_STMT,
  l972k1_prep_tac THEN l972k1_transfer_tac);;
