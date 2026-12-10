(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* S2N_L972CC_BLIND: THE PARTS OF THE INVARIANT OF THE DRIVERS THAT THE TAIL *)
(* L972 OF THE WRITE PASS KEEPS FOR A change_cipher_spec RECORD (s2n_l972cc_ *)
(* kept2 of s2n_l972_ccs_blind_spec.ml) HOLD AT EVERY STATE THAT AGREES WITH *)
(* THE ENTRY STATE OUTSIDE THE EIGHT REGIONS THAT THE TAIL WRITES THEN       *)
(* (s2n_l972cc_W) AND HAS THE FLAGS BYTE OF out OF s2n_l972k_oflags.         *)
(*                                                                           *)
(* The conjuncts of s2n_l972k_kept1 follow from S2N_L972K_BLIND0_PROVED      *)
(* (s2n_l972_kept_proof.ml): the eight regions are among the 25 regions of   *)
(* s2n_l972_W of all the cases, so the narrower agreement premise implies    *)
(* the premise of that lemma (S2N_L972CC_KEPT1). The six parts that the      *)
(* tail does not write (the record layer, the miscellaneous fields, the      *)
(* hashes, the secrets, the AEAD contexts and the key exchange) are          *)
(* transferred as the parts of that lemma are, in the zone of                *)
(* s2n_l972cc_zone.ml: the classification lemmas of their read sets are      *)
(* generated from the templates of s2n_ikh_gen.ml (l972cc_build_table), the  *)
(* facts about the entry state are those of s2n_l972_kept_proof.ml (the      *)
(* blobs of out and of handshake.io) with the package of s2n_ikh_pkg for the *)
(* two holes, and each part is transferred by its lemma.                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972cc_zone.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_kept_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The transfer lemmas of the six parts for the zone.                        *)
(* ------------------------------------------------------------------------- *)

(* the six parts of the record layer, the miscellaneous fields, the        *)
(* hashes, the secrets, the AEAD contexts and the key exchange: their      *)
(* agreement lemmas and templates                                          *)
let l972cc_parts : (string * thm * string) list =
  filter (fun (n,_,_) -> mem n
    ["s2n_rel_rec"; "s2n_int_misc"; "s2n_int_hashes"; "s2n_drv_secrets";
     "s2n_int_aead"; "s2n_int_kex"]) ikh_parts;;

(* the transfer lemmas of the six parts for a zone (the pieces of the      *)
(* connection, the known regions, the selected stuffers) and the names of  *)
(* the parts that are not covered                                          *)
let l972cc_build_table (cp:term) (k:term) (sel:term)
    : (string * thm) list * string list =
  let tpls = filter (fun (n,_,_) -> mem n
    ["REL_REC"; "MISC"; "HASHES"; "SECRETS"; "AEAD"; "KEX"])
    ikh_templates_all in
  let (ok,bad) = ikh_prove_all cp k sel tpls in
  let tbl = List.concat (map (fun (n,a,t) ->
      try [n, s2n_ikh_xf_build a (assoc t ok)] with Failure _ -> [])
    l972cc_parts) in
  let uncovered = List.concat (map (fun (n,_,t) ->
      if can (assoc n) tbl then [] else [n ^ " (" ^ t ^ ")"]) l972cc_parts) in
  (tbl, uncovered);;

let (l972cc_tbl,l972cc_unc) =
  l972cc_build_table l972cc_cp l972cc_k l972cc_sel;;

let () = if l972cc_unc <> []
         then failwith "the zone of the tail L972 for ccs: uncovered parts";;

(* ------------------------------------------------------------------------- *)
(* The parts of s2n_l972k_kept1.                                             *)
(* ------------------------------------------------------------------------- *)

(* the eight regions are among the 25 regions of s2n_l972_W: the agreement *)
(* premise of the eight implies that of the 25                             *)
let S2N_L972CC_W_SUB = prove
 (`!(sp:int64) sk n (tlsb:int64) (ka:int64) kl (eloc:int64) (conn:int64)
    (hs:int64) (sec:int64) (iod:int64) hwm (obd:int64) ohwm (a:int64).
     ALL (nonoverlapping (a,1))
       (s2n_l972_W sp sk n tlsb ka kl eloc conn hs sec iod hwm obd ohwm)
     ==> ALL (nonoverlapping (a,1))
           (s2n_l972cc_W sp sk n tlsb eloc conn iod hwm obd ohwm)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_l972_W; s2n_l972cc_W; ALL] THEN
  CONV_TAC TAUT);;

(* the parts of s2n_l972k_kept1 at a state that agrees outside the eight   *)
(* regions: the statement is that of S2N_L972CC_BLIND with that conclusion *)
let S2N_L972CC_KEPT1_STMT =
  let (vs,body) = strip_forall S2N_L972CC_BLIND_STMT in
  let (ant,_) = dest_imp body in
  list_mk_forall(vs,mk_imp(ant,
    `s2n_l972k_kept1 (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
       (P:tls_prims) (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64)
       (rctx:int64) (sctx:int64) (io:int64) (iol:num) (inpf:num->byte list)
       (outpf:num->byte list) (live:H->(int64#num)list) (h:H)
       (g:tls_ghost) (s':armstate)`));;

let S2N_L972CC_KEPT1 = prove(S2N_L972CC_KEPT1_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_L972K_BLIND0_PROVED THEN
  REPEAT(W(fun (asl,w) -> EXISTS_TAC (fst(dest_exists w)))) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
         FIRST_ASSUM(fun th -> if is_forall(concl th) &&
           can (find_term (fun t -> try fst(dest_const t) = "s2n_l972cc_W"
                                    with Failure _ -> false)) (concl th)
           then MATCH_MP_TAC(SPEC `a:int64` th) else NO_TAC) THEN
         MATCH_MP_TAC S2N_L972CC_W_SUB THEN
         MAP_EVERY EXISTS_TAC [`ka:int64`; `kl:num`;
           `read (memory :> bytes64 (word_add conn (word 1912)))
              (s:armstate)`;
           `read (memory :> bytes64 (word_add conn (word 176)))
              (s:armstate)`] THEN
         FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The facts about the entry state.                                          *)
(* ------------------------------------------------------------------------- *)

(* the apartness of the owned blocks from the holes, and the package       *)
let l972cc_pkg_tac : tactic =
  MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
        `live:H->(int64#num)list`; `h:H`; l972k_msgs; `s:armstate`]
        S2N_L972CC_APART_OF) THEN
     ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `cfg:tls_cfg`; l972k_msgs;
        `conn:int64`; l972cc_cp; l972cc_k; `live:H->(int64#num)list`; `h:H`;
        `s2n_l972cc_hb (conn:int64) (s:armstate)`; l972cc_sel;
        `s:armstate`] S2N_IKH_PKG_OF) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[MEM]; REWRITE_TAC[MEM];
         REWRITE_TAC[MEM];
         MATCH_MP_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_L972CC_HB_OWNED)
         THEN FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM ACCEPT_TAC];
       DISCH_TAC];;

(* the facts that the holes contain the blobs                              *)
let l972cc_hbmem_tac : tactic =
  FIRST_X_ASSUM(fun th -> if is_conj(concl th) &&
        can (find_term (fun t -> t = `17413`)) (concl th)
      then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else NO_TAC) THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_L972CC_HB_MEM) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC;;

let l972cc_zf_inst_tac : tactic =
  MP_TAC(SPECL [`pc:num`; `sk:num`; `n:num`; `stackpointer:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`; `kl:num`;
        `blocked:int64`; `io:int64`; `iol:num`; `eloc:int64`;
        `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
        `conn:int64`; hfrk_iod_t; hfrk_ios_t; hfrk_hwm_t;
        l972k_obd_t; l972k_obs_t; l972k_ohwm_t;
        `s2n_l972cc_hb (conn:int64) (s:armstate)`] S2N_L972CC_ZF) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN
       FIRST [FIRST_ASSUM ACCEPT_TAC;
              DISCH_TAC THEN
              hfrk_discharge_tac `~(read (memory :> bytes64
                 (word_add conn (word 1872))) (s:armstate) = word 0)` THEN
              ASM_REWRITE_TAC[] THEN NO_TAC;
              DISCH_TAC THEN
              hfrk_discharge_tac `~(read (memory :> bytes64
                 (word_add conn (word 1752))) (s:armstate) = word 0)` THEN
              ASM_REWRITE_TAC[] THEN NO_TAC];
       DISCH_TAC];;

(* the agreement of the two states in the form s2n_negw_agree              *)
let l972cc_agree_tac : tactic =
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "s2n_l972cc_W"
                                 with Failure _ -> false)) (concl th)
      then ASSUME_TAC(REWRITE_RULE[GSYM s2n_negw_agree] th) else NO_TAC);;

(* the facts that the transfer lemmas need: the parts of s2n_l972k_kept1,  *)
(* the blocks, the stuffers and the blobs, the package, the zone and the   *)
(* agreement                                                               *)
let l972cc_prep_tac : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the parts of s2n_l972k_kept1 *)
  SUBGOAL_THEN `s2n_l972k_kept1 (pc:num) (imp:string->int64) (hs12:num)
                  (sm12:num) (P:tls_prims) (cfg:tls_cfg) (conn:int64)
                  (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
                  (io:int64) (iol:num) (inpf:num->byte list)
                  (outpf:num->byte list) (live:H->(int64#num)list) (h:H)
                  (g:tls_ghost) (s':armstate)` ASSUME_TAC
    THENL
   [MATCH_MP_TAC S2N_L972CC_KEPT1 THEN
    REPEAT(W(fun (asl,w) -> EXISTS_TAC (fst(dest_exists w)))) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  l972k_unfold_tac THEN
  hfrk_blocks_tac THEN l972k_stuffers_tac THEN
  l972k_stuffer_facts 1872 THEN l972k_stuffer_facts 1752 THEN
  l972k_bit0_tac THEN l972k_iofacts_tac THEN l972k_outfacts_tac THEN
  l972cc_pkg_tac THEN l972k_ohwm_tac THEN l972cc_hbmem_tac THEN
  l972cc_zf_inst_tac THEN l972cc_agree_tac;;

let l972cc_transfer_tac : tactic =
  REWRITE_TAC[s2n_l972cc_kept2] THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_IKH_XFER_TAC l972cc_tbl];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_L972CC_BLIND_PROVED = prove(S2N_L972CC_BLIND_STMT,
  l972cc_prep_tac THEN l972cc_transfer_tac);;
