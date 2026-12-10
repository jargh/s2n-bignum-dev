(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The AFTER part of the lift of s2n_finish_read to the invariant of the     *)
(* drivers (s2n_hsl_finish_read2_spec.ml).                                   *)
(*                                                                           *)
(* After the call of the glue theorem the lift has to show the invariant of  *)
(* the drivers at the return for the trace with the message appended, the    *)
(* frame of the contract and the heap. This file has the tactics of the goal *)
(* after the call: the agreement of the final state with the entry state     *)
(* outside the frame of the glue (the reads of the final state through the   *)
(* keep lemmas of s2n_hsl_finish_read_entry.ml), the facts of the            *)
(* postcondition of the glue and of the contract of the key schedule, the    *)
(* parts of the invariant that the call keeps (the lemmas of blindness of    *)
(* s2n_hsl_finish_read_kept_proof.ml and                                     *)
(* s2n_hsl_finish_read_kept_cfg_proof.ml), the facts of handshake.io, the    *)
(* curve, the suite and the handshake hashes at the final state, the         *)
(* unfolding of the invariant into its atoms, and the dispatcher             *)
(* hfr_atom_all that closes each atom of the ClientHello kind. The closers   *)
(* of the atoms of the client's Finished are in                              *)
(* s2n_hsl_finish_read_cf_after.ml.                                          *)
(*                                                                           *)
(* The helper names have the prefixes hfr_ and S2N_HFR_.                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_entry.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_kept_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_kept_cfg_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* AFTER: the agreement of the states outside the frame of the glue, and the *)
(* top of the proof of the postcondition.                                    *)
(* ------------------------------------------------------------------------- *)

let hfr_find_frame_ss (asl:(string*thm) list) : thm =
  snd (find (fun (_,th) ->
    try
      let c = concl th in
      let (f,b) = dest_comb c in
      let (g,a) = dest_comb f in
      a = `s:armstate` && b = `s':armstate` &&
      fst(dest_const(fst(strip_comb g))) = ",,"
    with Failure _ -> false) asl);;

(* the frame of the glue for a message type that is not the client's
   Finished *)
let hfr_frame_simp (mtype:thm) (fr:thm) : thm =
  REWRITE_RULE[mtype; ARITH_EQ; COND_CLAUSES; MAP; CONJUNCT1 MAYCHANGE; SEQ_ID]
    fr;;

(* the frame of the glue simplified for the kind of the message, in place of
   the original (hfr_find_frame then finds it) *)
let hfr_after_frame_tac (mt:term) : tactic =
  fun (asl,w) ->
    let fnd p = snd (find (fun (_,th) -> p (concl th)) asl) in
    let fr = hfr_find_frame_ss asl in
    let sm = fnd (fun c -> c = `sm = word 2:int32`) in
    let mth = fnd (fun c -> c = mt) in
    let fr' = hfr_frame_simp mth (REWRITE_RULE[sm] fr) in
    (FIRST_X_ASSUM(fun th -> if th = fr then ALL_TAC else NO_TAC) THEN
     ASSUME_TAC fr') (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The frame of the contract from that of the glue: the regions of the glue  *)
(* inside the blocks, which are inside the regions of the allocator.        *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_EX_SUB = prove
 (`!(a:int64#num) (b:int64#num) (regions:(int64#num)list).
     EX (contained b) regions /\ contained a b ==> EX (contained a) regions`,
  REWRITE_TAC[GSYM EX_MEM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `r:int64#num` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  EXISTS_TAC `r:int64#num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`FST(a:int64#num)`; `SND(a:int64#num)`; `FST(b:int64#num)`;
                 `SND(b:int64#num)`; `FST(r:int64#num)`; `SND(r:int64#num)`]
         CONTAINED_TRANS) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[]);;

(* the regions of the frame of the glue that lie in a block are in the
   regions of the allocator *)
let hfr_after_ex_tac : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("hfr_after_ex_tac: no assumption " ^ name) in
    let mk blk sub contained_th =
      let exb = fnd "ex" (fun c -> c =
        mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
                            mk_comb(`contained:int64#num->int64#num->bool`,
                              blk)),
                            `regions:(int64#num)list`)) in
      MATCH_MP S2N_HFR_EX_SUB (CONJ exb contained_th) in
    let ctac tm tac = TAC_PROOF((hfr_nov_asl asl, tm), tac) in
    let c1 = ctac `contained (hs:int64,392) (hs,496)` hfr_cont_leaf in
    let c2 = ctac `contained (word_add (conn:int64) (word 1896),13)
      (conn,4280)` hfr_cont_leaf in
    let c3 = ctac `contained (iodata:int64,val(hwm:int32))
      (iodata,val(hsize:int32))` hfr_cont_leaf in
    let c4 = ctac `contained (word_add (conn:int64) (word 2032),4) (conn,4280)`
      hfr_cont_leaf in
    let th1 = mk `(hs:int64,496)` `(hs:int64,392)` c1 in
    let th2 = mk `(conn:int64,4280)` `(word_add (conn:int64) (word 1896),13)`
      c2 in
    let th3 = mk `(iodata:int64,val(hsize:int32))`
      `(iodata:int64,val(hwm:int32))` c3 in
    let th4 = mk `(conn:int64,4280)` `(word_add (conn:int64) (word 2032),4)` c4
      in
    MAP_EVERY ASSUME_TAC [th1; th2; th3; th4] (asl,w);;

let hfr_sub_leaf_tac =
  let cont_tac =
    ALLOC_CONTAINED_TAC ORELSE
    (MATCH_MP_TAC S2N_HFR_SUBWIN THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN cont_tac in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let hfr_sub_tac idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> hfr_sub_leaf_tac g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let hfr_after_frame_goal_tac : tactic =
  fun (asl,w) ->
    let s = rand(rator w) and s' = rand w in
    let tr = snd(find (is_frame_between s s' o snd) asl) in
    let fc = rator(rator w) in
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE fc in
    (MATCH_MP_TAC MONOTONE_FRAME THEN EXISTS_TAC (rator(rator(concl tr))) THEN
     CONJ_TAC THENL [ACCEPT_TAC tr; hfr_sub_tac idem]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The agreement outside the frame, the heap and the top of the post.        *)
(* ------------------------------------------------------------------------- *)

let hfr_ag_term (wl:term) : term =
  let a = `a:int64` in
  let nv = mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                    mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                            mk_pair(a,`1`))), wl) in
  mk_forall(a, mk_imp(nv,
    mk_eq(`read (memory :> bytes8 (a:int64)) s'`,
          `read (memory :> bytes8 (a:int64)) s`)));;

let hfr_ag_thm (asl:(string*thm) list) : thm =
  let fr = hfr_find_frame asl in
  let wl = hfr_frame_regions fr in
  let tm = hfr_ag_term wl in
  TAC_PROOF((asl, tm),
    X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun nv ->
      let ag = MP (REWRITE_RULE [MAP]
                    (ISPECL [wl; `a:int64`; `1`; `s:armstate`; `s':armstate`]
                       S2N_HFR_FRAME_BYTES_R1))
                  (CONJ nv fr) in
      REWRITE_TAC[bytes8; COMPONENT_COMPOSE_ASSOC; READ_COMPONENT_COMPOSE; ag;
                  REWRITE_RULE [READ_COMPONENT_COMPOSE] ag]));;

let S2N_HFR_MEM_EX = prove
 (`!(b:int64#num) (l:(int64#num)list). MEM b l ==> EX (contained b) l`,
  REWRITE_TAC[GSYM EX_MEM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`FST(b:int64#num)`; `SND(b:int64#num)`] CONTAINED_REFL) THEN
  REWRITE_TAC[PAIR]);;

(* the regions of the frame of the glue that lie in a block are in a live
   block *)
let hfr_after_live_tac : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("hfr_after_live_tac: no assumption " ^ name)
        in
    let ctac tm tac = TAC_PROOF((hfr_nov_asl asl, tm), tac) in
    let mk blk sub contained_th =
      let m = fnd "mem" (fun c -> c =
        mk_comb(mk_comb(`MEM:(int64#num)->(int64#num)list->bool`, blk),
                                              `(live:H->(int64#num)list) h`))
                                                in
      MATCH_MP S2N_HFR_EX_SUB (CONJ (MATCH_MP S2N_HFR_MEM_EX m) contained_th)
        in
    let c1 = ctac `contained (hs:int64,392) (hs,496)` hfr_cont_leaf in
    let c2 = ctac `contained (word_add (conn:int64) (word 1896),13)
      (conn,4280)` hfr_cont_leaf in
    let c3 = ctac `contained (iodata:int64,val(hwm:int32))
      (iodata,val(hsize:int32))` hfr_cont_leaf in
    let c4 = ctac `contained (word_add (conn:int64) (word 2032),4) (conn,4280)`
      hfr_cont_leaf in
    MAP_EVERY ASSUME_TAC
      [mk `(hs:int64,496)` `(hs:int64,392)` c1;
       mk `(conn:int64,4280)` `(word_add (conn:int64) (word 1896),13)` c2;
       mk `(iodata:int64,val(hsize:int32))` `(iodata:int64,val(hwm:int32))` c3;
       mk `(conn:int64,4280)` `(word_add (conn:int64) (word 2032),4)` c4]
         (asl,w);;

let hfr_heap_keep_tac : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("hfr_heap_keep_tac: no assumption " ^ name)
        in
    let am = fnd "am" (fun c -> c = `allocator_model (regions:(int64#num)list)
      align
        (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
        (alloc:H->num->int64#H) (free:H->int64->H)`) in
    let hr = fnd "hr" (fun c -> c = `(heap_repr:H->armstate->bool) h s`) in
    let ag = hfr_ag_thm asl in
    let fr = hfr_find_frame asl in
    let wl = hfr_frame_regions fr in
    let win = TAC_PROOF((asl,
      mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
        `\w:int64#num. ALL (nonoverlapping w) (regions:(int64#num)list) \/
                       EX (contained w) ((live:H->(int64#num)list) h)`), wl)),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
      FIRST [DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC;
             DISJ1_TAC THEN hfr_nov_all]) in
    ACCEPT_TAC (MATCH_MP S2N_HSL_HEAP_KEEP (CONJ am (CONJ hr (CONJ win ag))))
      (asl,w);;

(* the top of the postcondition: the program counter, the heap, the result *)
let hfr_after_post_top : tactic =
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `h:H` THEN
  CONJ_TAC THENL [hfr_heap_keep_tac; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) &&
       (try lhand(lhand(concl th)) = `read X0 s'` with Failure _ -> false)
    then DISJ_CASES_TAC th else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The reads of the final state: the equations of the postcondition of the   *)
(* glue, then the reads outside the frame as those of the entry state (and   *)
(* these by the ghost equations), innermost reads first.                     *)
(* ------------------------------------------------------------------------- *)

let hfr_is_post_eq (th:thm) =
  match concl th with
    Comb(Comb(Const("=",_),l),_) ->
      (match l with
         Comb(Comb(Const("read",_),
           Comb(Comb(Const(":>",_),Const("memory",_)),_)),sv)
           -> sv = `s':armstate`
       | _ -> false)
  | _ -> false;;

(* a read of the memory of s' whose address has no read of s' *)
let hfr_inner_reads (sv:term) (w:term) : term list =
  let all = setify (find_terms (hfr_is_mem_read sv) w) in
  filter (fun r ->
    let addr = rand (rator r) in    (* the component: memory :> bytesN a *)
    let a = rand addr in
    not (can (find_term (hfr_is_mem_read sv)) a)) all;;

let hfr_post_rw_tac : tactic =
  fun (asl,w) ->
    let post = map snd (filter (fun (_,th) -> hfr_is_post_eq th) asl) in
    GEN_REWRITE_TAC DEPTH_CONV post (asl,w);;

let hfr_keep_round (flem:thm) : tactic =
  fun (asl,w) ->
    let fr = hfr_find_frame asl in
    let reads = hfr_inner_reads `s':armstate` w in
    let eqs = mapfilter (fun r -> hfr_agree_eq flem fr asl r) reads in
    if eqs = [] then failwith "hfr_keep_round: no progress" else
    GEN_REWRITE_TAC DEPTH_CONV (eqs @ hfr_geqs asl) (asl,w);;

let hfr_keep_iter_tac (flem:thm) : tactic =
  TRY hfr_post_rw_tac THEN REPEAT (hfr_keep_round flem);;

(* the postcondition of the glue for a successful call: its facts are
   assumptions *)
let hfr_x0_facts_tac : tactic =
  fun (asl,w) ->
    let x0 = snd (find (fun (_,th) -> concl th = `read X0 s' = word 0`) asl) in
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `read X0 s' = word 0`
      then MAP_EVERY ASSUME_TAC (CONJUNCTS (MP th x0))
      else NO_TAC) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The parts of the invariant that the call keeps: the lemma of blindness.   *)
(* ------------------------------------------------------------------------- *)

let hfr_kblind_args =
  [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`; `sk:num`; `n:num`;
   `stackpointer:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`;
   `kl:num`; `blocked:int64`; `io:int64`; `iol:num`; `eloc:int64`;
   `regions:(int64#num)list`; `align:num`;
   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`;
   `pkv:num->int64->num option`; `mds:num->int64`;
   `mdr:num->int64->num->byte list->bool`; `blkv:num->int64->num option`;
   `aeadv:num->int64->(num#byte list)option`; `cipv:num->int64->C option`;
   `kv:num->int64->kex_obj option`; `P:tls_prims`; `cfg:tls_cfg`;
   `conn:int64`; `recvf:int64`; `sendf:int64`; `rctx:int64`; `sctx:int64`;
   `inpf:num->byte list`; `outpf:num->byte list`; `h:H`;
   `TlsGhost ss tr [EvMsg true m] ri ro R [] S inp`;
   `s:armstate`; `s':armstate`];;

let hfr_kblind_tac : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("hfr_kblind_tac: no assumption " ^ name) in
    let kb = REWRITE_RULE[tls_g_ri] (SPECL hfr_kblind_args
      S2N_HFR_KBLIND_PROVED) in
    let (ant,_) = dest_imp (concl kb) in
    let cs = conjuncts ant in
    let ag_kind = hfr_ag_thm asl in
    let geqs = hfr_geqs asl in
    let prove_premise c =
      try snd (find (fun (_,t) -> concl t = c) asl)
      with Failure _ ->
        if is_forall c then
          (* the agreement outside the union of the written regions *)
          TAC_PROOF((asl,c),
            X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
            MP_TAC(SPEC `a:int64` ag_kind) THEN
            ANTS_TAC THENL
             [FIRST_ASSUM(fun th ->
                if hfr_is_app "ALL" (concl th) &&
                   can (find_term (fun t -> t = `s2n_hfr_W`)) (concl th) then
                  MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                          (REWRITE_RULE (geqs @ [s2n_hfr_W; ALL]) th))
                else NO_TAC) THEN
              REWRITE_TAC[ALL] THEN
              REPEAT STRIP_TAC THEN REPEAT CONJ_TAC THEN
              FIRST [FIRST_ASSUM ACCEPT_TAC;
                     (* the window of the glue is in that of the contract *)
                     (FIRST_ASSUM(fun th ->
                        if hfr_is_app "nonoverlapping" (concl th) &&
                           can (find_term (fun t -> t = `sk + n`)) (concl th)
                        then
                          (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN
                           MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
                           EXISTS_TAC (rand(concl th)) THEN
                           CONJ_TAC THENL
                            [MATCH_MP_TAC S2N_HFR_SUBWIN THEN
                             CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                             ACCEPT_TAC th])
                        else NO_TAC))];
              DISCH_THEN ACCEPT_TAC])
        else
          TAC_PROOF((asl,c),
            REWRITE_TAC[s2n_srv_apart_fixed; s2n_srv_apart_stack; ALLPAIRS;
                        ALL; ALL_APPEND] THEN
            REPEAT CONJ_TAC THEN
            FIRST [FIRST_ASSUM ACCEPT_TAC; hfr_nov_close; hfr_nov_all]) in
    let ths = mapi (fun i c ->
      try prove_premise c
      with Failure m ->
        failwith ("hfr_kblind_tac: premise " ^ string_of_int i ^ ": " ^ m)) cs
          in
    ASSUME_TAC (MP kb (end_itlist CONJ ths)) (asl,w);;

let hfr_inv_mid_defs = hfr_inv_defs @
  [s2n_drv_inv_mid; s2n_drv_mem_mid; s2n_drv_in_rec; s2n_drv_buf_in;
   s2n_drv_int_core; s2n_drv_secrets; s2n_srv_pos_ok; s2n_srv_hs_in;
   s2n_cfg_rel];;

(* the kept parts at the final state as facts *)
let hfr_kept_defs = [s2n_hfr_kept; s2n_hsl_int_bufs_nohio];;

let hfr_after_kept_facts_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if hfr_is_app "s2n_hfr_kept" (concl th) then
      MAP_EVERY ASSUME_TAC
        (CONJUNCTS (REWRITE_RULE (hfr_kept_defs @ hfr_inv_mid_defs @
                                  [APPEND_NIL; ALL]) th))
    else NO_TAC);;

(* the invariant at the final state, as a conjunction of atoms *)
let hfr_after_unfold_tac : tactic =
  REWRITE_TAC hfr_inv_mid_defs THEN REWRITE_TAC[APPEND_NIL] THEN REPEAT
    CONJ_TAC;;

(* the postcondition up to the invariant at the final state, with the facts of
   the successful call and the kept parts as assumptions *)
let hfr_after_stage1 : tactic =
  hfr_after_post_top THENL
   [DISJ2_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    hfr_x0_facts_tac THEN hfr_kblind_tac THEN hfr_after_kept_facts_tac;
    DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

(* ------------------------------------------------------------------------- *)
(* The group of the negotiated curve, and the empty region at NULL: the      *)
(* regions of the group are inside the page of address 0, the image or the   *)
(* data of the image.                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_STATIC_EX3 = prove
 (`!(pc:num) (p:int64).
     ~(p = word 0) /\
     EX (contained (p,8)) [word pc,libs2n_size;
                           word(pc + libs2n_data),libs2n_data_size]
     ==> EX (contained (p,2)) [word 0,4096; word pc,libs2n_size;
                               word(pc + libs2n_data),libs2n_data_size]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP S2N_HFR_EX_SUB
    (CONJ (ASSUME `EX (contained (p:int64,8)) [word pc,libs2n_size;
                           word(pc + libs2n_data),libs2n_data_size]`)
          (SPECL [`p:int64`; `2`; `8`] S2N_HFR_CONT_PREFIX |>
           (fun th -> MP th (ARITH_RULE `2 <= 8`))))) THEN
  REWRITE_TAC[EX] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HFR_NULL_EX3 = prove
 (`!(pc:num) (p:int64).
     p = word 0
     ==> EX (contained (p,2)) [word 0,4096; word pc,libs2n_size;
                               word(pc + libs2n_data),libs2n_data_size]`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[EX] THEN
  DISJ1_TAC THEN MATCH_MP_TAC S2N_HFR_CONT_PREFIX THEN ARITH_TAC);;

let hfr_flat (s:string) =
  let b = Buffer.create (String.length s) in
  let last_space = ref false in
  String.iter (fun c ->
    if c = '\n' || c = ' ' || c = '\t' then
      (if not !last_space then (Buffer.add_char b ' '; last_space := true))
    else (Buffer.add_char b c; last_space := false)) s;
  Buffer.contents b;;

(* ------------------------------------------------------------------------- *)
(* AFTER: the closers of the atoms of the invariant at the final state.      *)
(* ------------------------------------------------------------------------- *)

let hfr_has_sub (sub:string) (s:string) =
  let n = String.length sub and m = String.length s in
  let rec go i = i + n <= m && (String.sub s i n = sub || go (i+1)) in go 0;;

let hfr_has_head (nm:string) (th:thm) =
  try fst(dest_const(fst(strip_comb(concl th)))) = nm with Failure _ -> false;;

(* the postcondition Q of the glue as facts: the region at the return is m'
   with the predicate PA, and the decoders of that region are those of mreg *)
let hfr_after_q_tac : tactic = fun (asl,w) ->
  let find_head nm = snd (find (fun (_,th) -> hfr_has_head nm th) asl) in
  let q' = CONV_RULE(DEPTH_CONV BETA_CONV)
             (REWRITE_RULE[s2n_hfr_q] (find_head "s2n_hfr_q")) in
  let ties = CONJUNCT1 (REWRITE_RULE[s2n_lib_ties] (find_head "s2n_lib_ties"))
    in
  (MAP_EVERY ASSUME_TAC (CONJUNCTS (CONJUNCT2 q')) THEN
   X_CHOOSE_THEN `m':num` (fun mth ->
     let eqm = CONJUNCT1 mth in
     let pa = REWRITE_RULE[s2n_hfr_pa] (CONJUNCT2 mth) in
     let tie_inst = MP (SPECL [`m':num`; `mreg:num`] ties) (CONJUNCT1 pa) in
     MAP_EVERY ASSUME_TAC ([eqm; CONJUNCT2 pa] @ CONJUNCTS tie_inst))
     (CONJUNCT1 q')) (asl,w);;

(* the equations that rewrite the region at the return and its decoders *)
let hfr_dec_eqs (asl:(string*thm) list) : thm list =
  let m' = `m':num` in
  map snd (filter (fun (_,th) ->
    let c = concl th in
    is_eq c && (rand c = m' || (is_comb (lhand c) && rand (lhand c) = m') ||
                lhand c = `s2n_conn_suite conn s'`)) asl);;

(* an atom: an assumption, or the same with the reads outside the frame as
   those of the entry state and the region at the return as that of the
   entry *)
let hfr_atom_generic (flem:thm) : tactic = fun g ->
  (FIRST [FIRST_ASSUM ACCEPT_TAC;
          (hfr_keep_iter_tac flem THEN
           (fun (asl,w) -> GEN_REWRITE_TAC DEPTH_CONV (hfr_dec_eqs asl)
             (asl,w)) THEN
           FIRST_ASSUM ACCEPT_TAC)]) g;;

(* the assumptions ALL P [l1;..;ln] and PAIRWISE R [l1;..;ln] with an
   explicit short list, as the conjunction of their instances *)
let rec hfr_conjs (th:thm) : thm list =
  if is_conj (concl th) then hfr_conjs (CONJUNCT1 th) @ hfr_conjs (CONJUNCT2
    th)
  else [th];;

let hfr_expand_lists_tac : tactic = fun (asl,w) ->
  let ths = mapfilter (fun (_,th) ->
    let c = concl th in
    match c with
      Comb(Comb(Const("ALL",_),Abs(_,_)),l) |
        Comb(Comb(Const("PAIRWISE",_),Abs(_,_)),l)
        when is_list l && length (dest_list l) <= 8 ->
          let th' = CONV_RULE(DEPTH_CONV BETA_CONV)
                      (REWRITE_RULE[ALL; PAIRWISE] th) in
          if is_conj (concl th') then th' else failwith "no"
    | _ -> failwith "no") asl in
  let geqs = hfr_geqs asl in
  MAP_EVERY ASSUME_TAC
    (List.concat (map (fun th -> hfr_conjs (REWRITE_RULE geqs th)) ths))
    (asl,w);;

let hfr_after_unfold2_tac : tactic =
  REWRITE_TAC (hfr_inv_mid_defs @ [APPEND_NIL; ALL; PAIRWISE]) THEN
  REPEAT CONJ_TAC;;

let hfr_atoms_left (flem:thm) (g:goal) : goal list =
  let t0 = Sys.time() in
  let (_,gl,_) = (hfr_after_q_tac THEN hfr_expand_lists_tac THEN
                  hfr_after_unfold2_tac) g in
  Printf.printf "@@ atoms: %d (%.1fs)\n%!" (length gl) (Sys.time() -. t0);
  let left = filter (fun a ->
    try let (_,r,_) = hfr_atom_generic flem a in r <> []
    with Failure _ -> true) gl in
  Printf.printf "@@ atoms left: %d (%.1fs)\n%!" (length left) (Sys.time() -.
    t0);
  left;;

(* ------------------------------------------------------------------------- *)
(* An implication p ==> q whose consequent is known (its conjuncts are       *)
(* assumptions), or whose antecedent is refuted by an assumption.            *)
(* ------------------------------------------------------------------------- *)

let hfr_cl_imp : tactic = fun (asl,w) ->
  let (p,q) = dest_imp w in
  (FIRST
    [(DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
     (DISCH_TAC THEN
      FIRST_ASSUM(fun th ->
        if concl th = mk_neg p then CONTR_TAC(MP th (ASSUME p)) else NO_TAC))])
  (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The facts of the message number and the position (S2N_HFR_FIELDS): the    *)
(* invariant of the fields for the trace with the message, as atoms at the   *)
(* final state.                                                              *)
(* ------------------------------------------------------------------------- *)

let hfr_fields_facts_tac (flem:thm) : tactic = fun (asl,w) ->
  let geqs = hfr_geqs asl in
  let th = SPECL [`conn:int64`; `tr:tls_ev list`; `m:byte list`;
                  `s:armstate`; `s':armstate`] S2N_HFR_FIELDS in
  let (ant,_) = dest_imp (concl th) in
  let prove_c c =
    TAC_PROOF((asl,c),
      REWRITE_TAC (hfr_inv_defs @ geqs @ [WORD_ADD_0]) THEN
      REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC; hfr_cl_imp;
             (hfr_keep_iter_tac flem THEN
              (fun (asl',w') ->
                 GEN_REWRITE_TAC DEPTH_CONV (hfr_geqs asl') (asl',w')) THEN
              FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC])]) in
  let ths = map prove_c (conjuncts ant) in
  let conc = MP th (end_itlist CONJ ths) in
  let conc' = REWRITE_RULE (hfr_inv_mid_defs @ [APPEND_NIL; ALL]) conc in
  MAP_EVERY ASSUME_TAC (hfr_conjs conc') (asl,w);;

(* the atoms of the goal and those that the generic closer leaves *)
let hfr_atoms_of (g:goal) : goal list =
  let (_,gl,_) = hfr_after_unfold2_tac g in gl;;

let hfr_filter_left (flem:thm) (gl:goal list) : goal list =
  filter (fun a ->
    try let (_,r,_) = hfr_atom_generic flem a in r <> []
    with Failure _ -> true) gl;;

let hfr_show_atoms (gl:goal list) =
  List.iteri (fun i (_,w) ->
    Printf.printf "@@ Q%d %s\n%!" i (hfr_short (hfr_flat (string_of_term w))
      170)) gl;;

(* ------------------------------------------------------------------------- *)
(* The block of the initial crypto parameters, (ini,952), apart from the     *)
(* regions that the call writes: it is a live block of the allocator that is *)
(* not one of the carved blocks, so it is apart from the stack window, the   *)
(* thread-local block, the region of AWS-LC, errno (they are apart from the  *)
(* regions of the allocator) and from the blocks of the connection.          *)
(* ------------------------------------------------------------------------- *)

let hfr_ini_term = `read (memory :> bytes64 (word_add conn (word 168))) s`;;

let hfr_ini_facts_tac : tactic = fun (asl,w) ->
  let fnd name p =
    try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("hfr_ini_facts_tac: no assumption " ^ name) in
  let ini = hfr_ini_term in
  let live = `(live:H->(int64#num)list) h` in
  let memt b bn = mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                                  mk_pair(b,bn)), live) in
  let am = fnd "model" (fun c -> c = `allocator_model (regions:(int64#num)list)
      align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
      (alloc:H->num->int64#H) (free:H->int64->H)`) in
  let w01 = fnd "w01" (fun c ->
    c = `ALL (nonoverlapping (word 0:int64,1)) (regions:(int64#num)list)`) in
  let hr = fnd "repr" (fun c -> c = `(heap_repr:H->armstate->bool) h s`) in
  let mem_ini = fnd "mem ini" (fun c -> c = memt ini `952`) in
  let lf = MP (SPECL [`regions:(int64#num)list`; `align:num`;
                      `heap_repr:H->armstate->bool`;
                      `live:H->(int64#num)list`;
                      `alloc:H->num->int64#H`; `free:H->int64->H`;
                      `h:H`; `s:armstate`; ini; `952`] ALLOC_IB_LIVE_FACTS)
             (CONJ am (CONJ w01 (CONJ (ARITH_RULE `0 < 952`)
                                      (CONJ hr mem_ini)))) in
  let exr,allne,allsz =
    (match CONJUNCTS lf with
       [a;_;_;c;d] -> a,c,d | _ -> failwith "hfr_ini_facts_tac: live facts") in
  let allne' = REWRITE_RULE[GSYM ALL_MEM] allne
  and allsz' = REWRITE_RULE[GSYM ALL_MEM] allsz in
  (* a block (b,bn) of the allocator, apart from ini: its size is not 952 *)
  let blk b bn sz_ne =
    let m = fnd "mem blk" (fun c -> c = memt b bn) in
    let pr = mk_pair(b,bn) in
    let ne = (match sz_ne with
        Some th -> th
      | None ->
          (* b <> ini from the sizes *)
          let szi = CONV_RULE(DEPTH_CONV GEN_BETA_CONV)
                      (MP (SPEC (mk_pair(b,bn)) allsz') m) in
          let e = mk_eq(b,ini) in
          let c = mk_neg e in
          TAC_PROOF((asl,c),
            DISCH_TAC THEN MP_TAC(MP szi (ASSUME e)) THEN
            FIRST [ARITH_TAC;
                   (FIRST_ASSUM(MP_TAC o check (fun th ->
                      concl th = `17413 <= val (hsize:int32)`)) THEN
                    ARITH_TAC)])) in
    let nov = MP (CONV_RULE(DEPTH_CONV GEN_BETA_CONV)
                    (MP (SPEC pr allne') m)) ne in
    nov in
  let ini952 = mk_pair(ini,`952`) in
  let apart y =
    let l = fnd "apart" (fun c ->
      c = mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
            mk_comb(`nonoverlapping:int64#num->int64#num->bool`,y)),
            `regions:(int64#num)list`)) in
    MP (ISPECL [ini952; y; `regions:(int64#num)list`]
         EX_CONTAINED_NONOVERLAPPING) (CONJ exr l) in
  let secne = fnd "sec ne" (fun c -> c = mk_neg(mk_eq(`sec:int64`,ini))) in
  let facts =
    [apart `(word_sub stackpointer (word (sk + n)),sk + n):int64#num`;
     apart `(tlsb:int64,36)`; apart `(ka:int64,kl:num)`;
     apart `(eloc:int64,4)`;
     blk `conn:int64` `4280` None; blk `hs:int64` `496` None;
     blk `sec:int64` `952` (Some secne);
     blk `iodata:int64` `val(hsize:int32)` None] in
  hfr_blk_extra := [ini,`952`];
  MAP_EVERY ASSUME_TAC facts (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The trace with the ClientHello appended: no ServerHello was sent and no   *)
(* Finished message was in it. The conjunction of the two, to simplify the   *)
(* atoms with.                                                               *)
(* ------------------------------------------------------------------------- *)

let hfr_trace_ch_tm =
 `~tls_sent_sh (tls_ev_msgs (APPEND tr [EvMsg true m])) /\
  tls_nfin (tls_ev_msgs (APPEND tr [EvMsg true m])) = 0`;;

let hfr_trace_facts_ch_tac : tactic = fun (asl,w) ->
  let ths = CONJUNCTS S2N_HFR_MSG_TYPES in
  let g1 = `~tls_sent_sh (tls_ev_msgs (APPEND tr [EvMsg true m]))`
  and g2 = `tls_nfin (tls_ev_msgs (APPEND tr [EvMsg true m])) = 0` in
  let f1 = TAC_PROOF((asl,g1),
    REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG] THEN
    MP_TAC(SPECL [`tls_ev_msgs tr`; `m:byte list`] S2N_HFR_SENT_SH_APPEND) THEN
    ASM_REWRITE_TAC ths) in
  let f2 = TAC_PROOF((asl,g2),
    REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG; S2N_HFR_NFIN_APPEND] THEN
    ASM_REWRITE_TAC (ths @ [ADD_CLAUSES; COND_CLAUSES])) in
  MAP_EVERY ASSUME_TAC [f1; f2] (asl,w);;

(* an atom simplified with the facts of the trace *)
let hfr_arith_lite =
  filter (fun th -> not (can (find_term (fun t -> t = `(EXP):num->num->num`))
                              (concl th))) (CONJUNCTS ARITH);;

let hfr_triv_tac (facts:thm list) : tactic =
  REWRITE_TAC (facts @ hfr_arith_lite @ [s2n_fl_msg]) THEN REWRITE_TAC[];;

let hfr_atom_generic2 (flem:thm) (facts:thm list) : tactic = fun g ->
  (FIRST [hfr_atom_generic flem;
          (hfr_triv_tac facts THEN hfr_atom_generic flem)]) g;;

(* the facts of the assumptions that mention the trace or the message in
   flight, simplified with the facts of the trace for the final state *)
let hfr_norm_trace_asl_tac (facts:thm list) : tactic = fun (asl,w) ->
  let consts = ["tls_sent_sh"; "tls_nfin"; "s2n_fl_msg"] in
  let mentions th =
    can (find_term (fun t ->
      try mem (fst(dest_const t)) consts with Failure _ -> false)) (concl th)
        in
  let new_ths = mapfilter (fun (_,th) ->
    if not (mentions th) then failwith "no" else
    let th' = REWRITE_RULE (facts @ hfr_arith_lite @ [s2n_fl_msg]) th in
    if concl th' = concl th then failwith "same" else th') asl in
  MAP_EVERY ASSUME_TAC new_ths (asl,w);;

(* the assumptions with the ghost equations applied: the atoms are
   rewritten with them, and so must be the facts that close them *)
let hfr_geq_norm_asl_tac : tactic = fun (asl,w) ->
  let geqs = hfr_geqs asl in
  let is_geq th = mem (concl th) (map concl geqs) in
  let new_ths = mapfilter (fun (_,th) ->
    if is_geq th then failwith "geq" else
    let th' = REWRITE_RULE geqs th in
    if concl th' = concl th then failwith "same" else th') asl in
  MAP_EVERY ASSUME_TAC new_ths (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The simple atoms: no handshake bytes are left over, and the view of the   *)
(* trace with the message (S2N_HFR_VIEW). *)
(* ------------------------------------------------------------------------- *)

let hfr_cl_incomplete : tactic =
  REWRITE_TAC[tls_hs_incomplete; LENGTH] THEN ARITH_TAC;;

let hfr_cl_view : tactic = fun (asl,w) ->
  let fnd nm = snd (find (fun (_,t) -> hfr_has_head nm t) asl) in
  let pm = fnd "tls_view_mid" and ia = fnd "tls_inv_abs" in
  let ia' = REWRITE_RULE[tls_inv_abs; tls_inv_st; tls_g_fl; tls_g_tr; tls_g_ss;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
              NOT_CONS_NIL] ia in
  let (_,args) = strip_comb (concl pm) in
  let [pp;cfg;ss;tr;ri;ro;rr;rest;ssv;mm;st;_] = args in
  let lem = SPECL [pp;cfg;ss;tr;ri;ro;rr;rest;ssv;mm;st] S2N_HFR_VIEW in
  let (ant,_) = dest_imp (concl lem) in
  let (_,exg) = dest_conj ant in
  let ex2 = TAC_PROOF((asl,exg),
    X_CHOOSE_THEN `stv:tls_server_state` STRIP_ASSUME_TAC ia' THEN
    EXISTS_TAC `stv:tls_server_state` THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           (REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC)]) in
  ACCEPT_TAC (MP lem (CONJ pm ex2)) (asl,w);;

(* the observation of the keys of the certificates in the region of AWS-LC
   is the same at the two states *)
let hfr_pkv_eq_tac : tactic = fun (asl,w) ->
  let fnd p = snd (find (fun (_,t) -> p (concl t)) asl) in
  let eqm = fnd (fun c -> c = `read (memory :> bytes(ka,kl)) s' = m'`) in
  let pk = fnd (fun c -> c = `(pkv:num->int64->num option) m' = pkv mreg`) in
  let gm = fnd (fun c -> c = `read (memory :> bytes(ka,kl)) s = mreg`) in
  let g = `(pkv:num->int64->num option) (read (memory :> bytes(ka,kl)) s') =
           pkv (read (memory :> bytes(ka,kl)) s)` in
  ASSUME_TAC (TAC_PROOF(([],g) |> (fun (_,g) -> (asl,g)),
    REWRITE_TAC[eqm; pk; gm])) (asl,w);;

(* the instance of a blindness lemma at the final state: the premises are
   assumptions, the agreement outside the written regions (from the frame),
   or the disjointness facts of the environment *)
let hfr_kblind_gen_tac (lem:thm) : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("hfr_kblind_gen_tac: no assumption " ^ name)
        in
    let kb = REWRITE_RULE[tls_g_ri] (SPECL hfr_kblind_args lem) in
    let (ant,_) = dest_imp (concl kb) in
    let cs = conjuncts ant in
    let ag_kind = hfr_ag_thm asl in
    let geqs = hfr_geqs asl in
    let prove_premise c =
      try snd (find (fun (_,t) -> concl t = c) asl)
      with Failure _ ->
        if is_forall c then
          TAC_PROOF((asl,c),
            X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
            MP_TAC(SPEC `a:int64` ag_kind) THEN
            ANTS_TAC THENL
             [FIRST_ASSUM(fun th ->
                if hfr_is_app "ALL" (concl th) &&
                   can (find_term (fun t -> t = `s2n_hfr_W`)) (concl th) then
                  MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                          (REWRITE_RULE (geqs @ [s2n_hfr_W; ALL]) th))
                else NO_TAC) THEN
              REWRITE_TAC[ALL] THEN
              REPEAT STRIP_TAC THEN REPEAT CONJ_TAC THEN
              FIRST [FIRST_ASSUM ACCEPT_TAC;
                     (FIRST_ASSUM(fun th ->
                        if hfr_is_app "nonoverlapping" (concl th) &&
                           can (find_term (fun t -> t = `sk + n`)) (concl th)
                        then
                          (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN
                           MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
                           EXISTS_TAC (rand(concl th)) THEN
                           CONJ_TAC THENL
                            [MATCH_MP_TAC S2N_HFR_SUBWIN THEN
                             CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                             ACCEPT_TAC th])
                        else NO_TAC))];
              DISCH_THEN ACCEPT_TAC])
        else
          TAC_PROOF((asl,c),
            REWRITE_TAC[s2n_srv_apart_fixed; s2n_srv_apart_stack; ALLPAIRS;
                        ALL; ALL_APPEND] THEN
            REPEAT CONJ_TAC THEN
            FIRST [FIRST_ASSUM ACCEPT_TAC; hfr_nov_close; hfr_nov_all]) in
    let ths = mapi (fun i c ->
      try prove_premise c
      with Failure m ->
        failwith ("hfr_kblind_gen_tac: premise " ^ string_of_int i ^ ": " ^ m))
          cs in
    ignore(fnd);
    ASSUME_TAC (MP kb (end_itlist CONJ ths)) (asl,w);;

(* the configuration relation at the final state, as atoms *)
let hfr_cfg_facts_tac : tactic = fun (asl,w) ->
  let th = snd (find (fun (_,t) ->
    hfr_has_head "s2n_cfg_rel" t &&
    can (find_term (fun x -> x = `s':armstate`)) (concl t)) asl) in
  let th' = REWRITE_RULE (hfr_inv_mid_defs @ [APPEND_NIL; ALL]) th in
  MAP_EVERY ASSUME_TAC (hfr_conjs th') (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The cleanup of an atom whose reads are known: values of words, empty      *)
(* lists, the output of the ghost state. *)
(* ------------------------------------------------------------------------- *)

let S2N_HFR_BIT251 = prove
 (`!f:byte. (bit 0 (word_and f (word 251)) <=> bit 0 f) /\
            (bit 1 (word_and f (word 251)) <=> bit 1 f)`,
  GEN_TAC THEN CONJ_TAC THEN BITBLAST_TAC);;

let hfr_keep_dec (flem:thm) : tactic =
  hfr_keep_iter_tac flem THEN
  (fun (asl,w) -> GEN_REWRITE_TAC DEPTH_CONV (hfr_dec_eqs asl) (asl,w));;

let S2N_HFR_BYTELIST0 = prove
 (`!(a:int64) (s:armstate). read (memory :> bytelist (a,0)) s = []`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses]);;

let hfr_cl_cleanup : tactic =
  REWRITE_TAC[VAL_WORD_0; SUB_REFL; bytelist_clauses; S2N_HFR_BYTELIST0;
              tls_g_out; tls_g_wire;
              tls_g_S; tls_g_tr; tls_g_fl; tls_g_ss; tls_g_ro; APPEND_NIL;
              S2N_HFR_BIT251; LE_REFL; LE_0];;

(* an atom that is a conjunction of facts, after the keep and the cleanup *)
let hfr_atom_conj (flem:thm) (facts:thm list) : tactic =
  hfr_triv_tac facts THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (hfr_keep_dec flem THEN hfr_cl_cleanup THEN
          REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; hfr_cl_imp])];;

(* ------------------------------------------------------------------------- *)
(* handshake.io after the call: the facts of S2N_HFR_INT_HIO for the trace   *)
(* with the message, as atoms at the final state.                            *)
(* ------------------------------------------------------------------------- *)

let hfr_hio_facts_tac (flem:thm) (facts:thm list) : tactic = fun (asl,w) ->
  let th = SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                  `tls_ev_msgs tr`; `m:byte list`; `s:armstate`; `s':armstate`]
                 S2N_HFR_INT_HIO in
  let (ant,_) = dest_imp (concl th) in
  let geqs = hfr_geqs asl in
  let prove_c c =
    TAC_PROOF((asl,c),
      FIRST
       [FIRST_ASSUM ACCEPT_TAC;
        (* a field kept: the same read at the two states *)
        (hfr_keep_dec flem THEN REWRITE_TAC[] THEN NO_TAC);
        (* the flags: the bits survive the clearing of the tainted bit *)
        (hfr_keep_dec flem THEN hfr_cl_cleanup THEN
         FIRST [hfr_cl_imp; REWRITE_TAC[]] THEN NO_TAC);
        (* the old invariant of handshake.io, from the resolved facts *)
        (REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
         CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC geqs THEN
         REPEAT CONJ_TAC THEN
         FIRST [FIRST_ASSUM ACCEPT_TAC; hfr_cl_imp;
                (DISJ1_TAC THEN REPEAT CONJ_TAC THEN
                 FIRST [FIRST_ASSUM ACCEPT_TAC; hfr_cl_imp])]);
        (let nf0 = snd (find (fun (_,t) ->
            concl t = `tls_nfin (tls_ev_msgs tr) = 0` ||
            concl t = `tls_nfin (tls_ev_msgs tr) = 1`) asl) in
         REWRITE_TAC [nf0; ARITH_EQ] THEN NO_TAC);
        (let fnd c = snd (find (fun (_,t) -> concl t = c) asl) in
         REWRITE_TAC geqs THEN
         MP_TAC(fnd `val (wc:int32) = LENGTH (m:byte list)`) THEN
         MP_TAC(fnd `val (hwm:int32) <= val (hsize:int32)`) THEN
         MP_TAC(fnd `val (wc:int32) <= val (hwm:int32)`) THEN ARITH_TAC)]) in
  let ths = map prove_c (conjuncts ant) in
  let conc = MP th (end_itlist CONJ ths) in
  let app = SPECL [`tr:tls_ev list`; `T`; `m:byte list`] TLS_EV_MSGS_APPEND_MSG
    in
  let conc1 = REWRITE_RULE [GSYM app; s2n_int_hio; LET_DEF; LET_END_DEF] conc
    in
  let conc' = REWRITE_RULE (facts @ hfr_arith_lite @ [s2n_fl_msg]) conc1 in
  MAP_EVERY ASSUME_TAC (hfr_conjs conc') (asl,w);;

(* ------------------------------------------------------------------------- *)
(* An implication whose antecedent is that of an assumption: the facts that  *)
(* the assumption has, with the constant values of the reads rewritten.      *)
(* ------------------------------------------------------------------------- *)

let hfr_const_eqs_of (asl:(string*thm) list) : thm list =
  mapfilter (fun (_,th) ->
    let c = concl th in
    if is_eq c && hfr_is_mem_read `s:armstate` (lhand c) &&
       subset (frees (rand c)) [`pc:num`]
    then th else failwith "no") asl;;

let hfr_cl_pre_imp : tactic = fun (asl,w) ->
  let (p,q) = dest_imp w in
  let ceqs = hfr_const_eqs_of asl in
  (DISCH_TAC THEN
   FIRST_ASSUM(fun th ->
     let c = concl th in
     if is_imp c && lhand c = p then
       MP_TAC (MP th (ASSUME p)) THEN REWRITE_TAC ceqs THEN
       DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC
     else NO_TAC)) (asl,w);;

(* the stuffer handshake.io at the final state *)
let hfr_cl_stuffer (flem:thm) (facts:thm list) : tactic =
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF; S2N_HFR_ADD_ADD] THEN
  REWRITE_TAC hfr_arith_lite THEN
  hfr_atom_conj flem facts;;

(* ------------------------------------------------------------------------- *)
(* The curve of the connection (the pointer at the offset 600): NULL or a    *)
(* static descriptor of the image, so apart from the regions that the call   *)
(* writes.                                                                   *)
(* ------------------------------------------------------------------------- *)

let hfr_p0_tm = `read (memory :> bytes64 (word_add conn (word 600))) s`;;

let hfr_nov_tm (a:term) (b:term) =
  mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,a),b);;

(* nonoverlapping a b from the assumptions, in either orientation *)
let hfr_nov_pair (asl:(string*thm) list) (a:term) (b:term) : thm =
  try snd (find (fun (_,t) -> concl t = hfr_nov_tm a b) asl)
  with Failure _ ->
    ONCE_REWRITE_RULE[S2N_HFR_NOV_SYM]
      (snd (find (fun (_,t) -> concl t = hfr_nov_tm b a) asl));;

let hfr_p0_facts_tac : tactic = fun (asl,w) ->
  let fnd name p =
    try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("hfr_p0_facts_tac: no assumption " ^ name) in
  let p0 = hfr_p0_tm in
  let dis = fnd "p0" (fun c ->
    c = mk_disj(mk_eq(p0,`word 0:int64`),
                mk_comb(mk_comb(`MEM:int64->(int64)list->bool`,p0),
                        `s2n_pol_curve_list conn s`))) in
  let st = fnd "static" (fun c -> c = `s2n_pol_static pc conn s`) in
  let page0 = `(word 0:int64,4096)` and code = `(word pc:int64,846976)`
  and data = `(word (pc + 1016080):int64,205832)` in
  let p02 = mk_pair(p0,`2`) in
  let ex_goal = mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
                          mk_comb(`contained:int64#num->int64#num->bool`,p02)),
          `[word 0:int64,4096; word pc,846976; word (pc + 1016080),205832]`) in
  let ex = TAC_PROOF((asl,ex_goal),
    DISJ_CASES_TAC dis THENL
     [MATCH_MP_TAC(SPECL [`pc:num`; p0] S2N_HFR_NULL_EX3) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_CASES_TAC (mk_eq(p0,`word 0:int64`)) THENL
       [MATCH_MP_TAC(SPECL [`pc:num`; p0] S2N_HFR_NULL_EX3) THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC(SPECL [`pc:num`; p0] S2N_HFR_STATIC_EX3) THEN
        CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MATCH_MP_TAC(SPECL [`pc:num`; `conn:int64`; `s:armstate`; p0]
                       S2N_HFR_CURVE_STATIC |> (fun th -> th)) THEN
        ASM_REWRITE_TAC[] THEN ACCEPT_TAC st]]) in
  (* the regions of the allocator, and the blocks in them *)
  let regs = `regions:(int64#num)list` in
  let all_reg x = fnd "all" (fun c ->
    c = mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
          mk_comb(`nonoverlapping:int64#num->int64#num->bool`,x)),regs)) in
  let ex_reg y = fnd "ex" (fun c ->
    c = mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
          mk_comb(`contained:int64#num->int64#num->bool`,y)),regs)) in
  let blk_apart y x =
    MP (ISPECL [y; x; regs] EX_CONTAINED_NONOVERLAPPING)
       (CONJ (ex_reg y) (all_reg x)) in
  let apart y =
    let fixed = (try Some (hfr_nov_pair asl y page0, hfr_nov_pair asl y code,
                           hfr_nov_pair asl y data)
                 with Failure _ -> None) in
    let (a,b,c) = (match fixed with
        Some t -> t
      | None -> (blk_apart y page0, blk_apart y code, blk_apart y data)) in
    MP (SPECL [`pc:num`; p02; y] S2N_HFR_STATIC_NOV)
       (CONJ ex (CONJ a (CONJ b c))) in
  let ys = [`(word_sub stackpointer (word (sk + n)),sk + n):int64#num`;
            `(tlsb:int64,36)`; `(ka:int64,kl:num)`; `(eloc:int64,4)`;
            `(hs:int64,496)`; `(conn:int64,4280)`;
            `(iodata:int64,val(hsize:int32))`; `(sec:int64,952)`] in
  hfr_blk_extra := (p0,`2`) :: !hfr_blk_extra;
  MAP_EVERY ASSUME_TAC (map apart ys) (asl,w);;

(* the keep without the rewriting by the equations of the final state *)
let hfr_keep_dec0 (flem:thm) : tactic =
  REPEAT (hfr_keep_round flem) THEN
  (fun (asl,w) ->
     GEN_REWRITE_TAC DEPTH_CONV (hfr_dec_eqs asl @ hfr_geqs asl) (asl,w));;

let hfr_atom_generic0 (flem:thm) (facts:thm list) : tactic = fun g ->
  (FIRST [FIRST_ASSUM ACCEPT_TAC;
          (hfr_triv_tac facts THEN hfr_keep_dec0 flem THEN
           FIRST [FIRST_ASSUM ACCEPT_TAC;
                  (REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC)]);
          (hfr_keep_dec0 flem THEN FIRST_ASSUM ACCEPT_TAC)]) g;;

(* the secrets at their slots: with no ServerHello sent and no Finished in
   the trace all the premises of s2n_rel_secrets are false *)
let hfr_cl_secrets_ch (facts:thm list) : tactic =
  REWRITE_TAC[s2n_rel_secrets; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN hfr_triv_tac facts;;

(* ------------------------------------------------------------------------- *)
(* The handshake hashes after the call (S2N_HFR_INT_HASHES): the premises of *)
(* the lemma at the final state and its conclusion as atoms.                 *)
(* ------------------------------------------------------------------------- *)


(* ------------------------------------------------------------------------- *)
(* The handshake hashes after the call (S2N_HFR_INT_HASHES): the keyed MAC   *)
(* state of the initial parameters at the final state (S2N_HFR_B2_FULL).     *)
(* ------------------------------------------------------------------------- *)

let hfr_keyed_final_thm (flem:thm) (asl:(string*thm) list) : thm =
  let ex = snd (find (fun (_,t) ->
    let c = concl t in
    is_exists c &&
    can (find_term (fun x -> try fst(dest_const x) = "s2n_hmac_keyed_gcc13_O2"
                             with Failure _ -> false)) c &&
    not (can (find_term (fun x -> x = `s':armstate`)) c)) asl) in
  let ex' = REWRITE_RULE[ETA_AX] ex in
  let dm = snd (find (fun (_,t) -> hfr_has_head "s2n_hfr_dm" t) asl) in
  let ini_s = `read (memory :> bytes64 (word_add conn (word 168))) s` in
  let ag = TAC_PROOF((asl, `s2n_agree (s2n_hfr_fpl_mac (read (memory :> bytes64
    (word_add conn (word 168))) s)) s s'`),
    REWRITE_TAC[s2n_agree; s2n_hfr_fpl_mac; ALL] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    hfr_keep_dec0 flem THEN REWRITE_TAC[] THEN NO_TAC) in
  let ini_eq = TAC_PROOF((asl, `read (memory :> bytes64 (word_add conn (word
    168))) s' =
                               read (memory :> bytes64 (word_add conn (word
                                 168))) s`),
    hfr_keep_dec0 flem THEN REWRITE_TAC[] THEN NO_TAC) in
  let goal = `?ictx ikctx octx okctx mkey.
      s2n_hmac_keyed_gcc13_O2 pc mds mdr (tls_p_H P) m'
        (word_add (read (memory :> bytes64 (word_add conn (word 168))) s')
                  (word 40)) ictx ikctx octx okctx 0 mkey s' /\
      ALL (\q. ~MEM q (s2n_handshake_hashes_ctxs_gcc13_O2 ctx))
          [ictx; ikctx; octx; okctx]` in
  ignore ini_s;
  TAC_PROOF(((("ag",ag)) :: asl, goal),
    REWRITE_TAC[ini_eq] THEN
    MP_TAC ex' THEN
    DISCH_THEN(X_CHOOSE_THEN `ictx:int64` (X_CHOOSE_THEN `ikctx:int64`
      (X_CHOOSE_THEN `octx:int64` (X_CHOOSE_THEN `okctx:int64`
        (X_CHOOSE_THEN `mkey:byte list` STRIP_ASSUME_TAC))))) THEN
    MAP_EVERY EXISTS_TAC [`ictx:int64`; `ikctx:int64`; `octx:int64`;
                          `okctx:int64`; `mkey:byte list`] THEN
    MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
        `mdr:num->int64->num->byte list->bool`; `tls_p_H P`; `mreg:num`;
        `m':num`; `ctx:num->int64`;
        `read (memory :> bytes64 (word_add conn (word 168))) s`;
        `ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`;
        `mkey:byte list`; `s:armstate`; `s':armstate`] S2N_HFR_B2_FULL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC]);;

let hfr_hash_inst_tm = SPECL
  [`pc:num`; `mds:num->int64`; `mdr:num->int64->num->byte list->bool`;
   `ka:int64`; `kl:num`; `P:tls_prims`; `conn:int64`;
   `tls_ev_msgs tr`; `m:byte list`; `hs:int64`; `ctx:num->int64`;
   `(s2n_conn_message_type_gcc13_O2 sm hs12 (val (htype:int32)) (val
     (mn:int32)) = 13)`;
   `val (alg:int32)`; `rq:num->byte`; `val (wa32:int32)`;
   `~(wrb:byte = word 0)`; `s':armstate`] S2N_HFR_INT_HASHES;;

let hfr_hashes_dbg = ref false;;

let hfr_hashes_facts_gen_tac (extra:thm list) (flem:thm) (facts:thm list) :
  tactic = fun (asl,w) ->
  let th = hfr_hash_inst_tm in
  let (ant,_) = dest_imp (concl th) in
  let keyed = hfr_keyed_final_thm flem asl in
  let eqm = snd (find (fun (_,t) -> concl t = `read (memory :> bytes(ka,kl)) s'
    = m'`) asl) in
  let prims = snd (find (fun (_,t) ->
    concl t = `P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps`) asl) in
  let qr = snd (find (fun (_,t) ->
    hfr_has_head "s2n_hfr_fin_hashes" t &&
    can (find_term (fun x -> x = `s':armstate`)) (concl t)) asl) in
  let hdm = snd (find (fun (_,t) -> concl t = `HD (m:byte list) = word 1` ||
    concl t = `HD (m:byte list) = word 20`) asl) in
  let valalg = snd (find (fun (_,t) -> concl t = `val (alg:int32) =
    tls_suite_prf cst`) asl) in
  let prove_c c =
    let tac =
      FIRST
       [FIRST_ASSUM ACCEPT_TAC;
        (* the algorithm of the digest of the PRF is 4 or 5 *)
        (REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC);
        (* the message is not a HelloRetryRequest *)
        (MATCH_MP_TAC S2N_HFR_NOT_HRR THEN CONJ_TAC THENL
          [FIRST_ASSUM ACCEPT_TAC;
           REWRITE_TAC[hdm; tls_msg_server_hello] THEN
           CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]]);
        (* the lists of the required algorithms *)
        (REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
         REPEAT CONJ_TAC THEN
         FIRST [FIRST_ASSUM ACCEPT_TAC;
                (hfr_keep_dec0 flem THEN REWRITE_TAC[] THEN NO_TAC);
                (hfr_keep_dec0 flem THEN FIRST_ASSUM ACCEPT_TAC)]);
        (REWRITE_TAC[ALL; valalg] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
         REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
        (* reads that the call keeps *)
        (hfr_keep_dec0 flem THEN REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC);
        (hfr_keep_dec0 flem THEN FIRST_ASSUM ACCEPT_TAC);
        (hfr_keep_dec0 flem THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
         FIRST_ASSUM ACCEPT_TAC);
        (* the representation after the call *)
        (MP_TAC qr THEN
         REWRITE_TAC ([S2N_ABSORBED_RECV; prims; s2n_prims_of; tls_p_H] @
           extra) THEN
         NO_TAC);
        (* the keyed state *)
        (REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC(DEPTH_CONV BETA_CONV)
          THEN
         REWRITE_TAC[eqm] THEN ACCEPT_TAC keyed)] in
    try TAC_PROOF((asl,c), tac)
    with Failure m ->
      (if !hfr_hashes_dbg then
         Printf.printf "@@ premise not proved: %s\n%!"
           (hfr_short (hfr_flat (string_of_term c)) 400));
      failwith "hfr_hashes_facts_tac" in
  let ths = map prove_c (conjuncts ant) in
  let conc = MP th (end_itlist CONJ ths) in
  let app = SPECL [`tr:tls_ev list`; `T`; `m:byte list`] TLS_EV_MSGS_APPEND_MSG
    in
  let conc1 = REWRITE_RULE [GSYM app; s2n_int_hashes; LET_DEF; LET_END_DEF;
    APPEND_NIL;
                            tls_ev_msgs; ALL] conc in
  let conc' = REWRITE_RULE (facts @ hfr_arith_lite @ [s2n_fl_msg]) conc1 in
  MAP_EVERY ASSUME_TAC (hfr_conjs conc') (asl,w);;

(* the cipher suite of the connection, the 16-bit value read through the
   pointers of the secure parameters, is the same at the two states *)
let hfr_suite_eq_tac (flem:thm) : tactic = fun (asl,w) ->
  let th = TAC_PROOF((asl, `s2n_conn_suite conn s' = s2n_conn_suite conn s`),
    REWRITE_TAC[s2n_conn_suite; s2n_rd_be16] THEN hfr_keep_dec0 flem THEN
    REWRITE_TAC[]) in
  ASSUME_TAC th (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The last conjunct of s2n_int_misc at the final state: no protected record *)
(* is read before the server's Finished. With no Finished in the trace with  *)
(* the message (the ClientHello) it is the clause of the entry state; with   *)
(* the client's Finished in it the premise is false.                         *)
(* ------------------------------------------------------------------------- *)

let hfr_cl_noprot (facts:thm list) : tactic = fun (asl,w) ->
  let is_np t =
    (try fst(dest_const(fst(strip_comb t))) = "s2n_int_noprot"
     with Failure _ -> false) in
  if not (is_np w) then failwith "hfr_cl_noprot: not the clause" else
  let unfold = [s2n_int_noprot; tls_g_tr; tls_g_ri] in
  let ent = REWRITE_RULE unfold
    (snd (find (fun (_,th) -> is_np (concl th)) asl)) in
  (REWRITE_TAC unfold THEN hfr_triv_tac facts THEN
   (fun (asl1,w1) ->
      let nf0 = snd (find (fun (_,th) ->
        concl th = `tls_nfin (tls_ev_msgs (tr:tls_ev list)) = 0`) asl1) in
      ACCEPT_TAC (REWRITE_RULE [nf0] ent) (asl1,w1))) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The dispatcher of the atoms of the invariant at the final state (kind CH).*)
(* ------------------------------------------------------------------------- *)

let hfr_atom_all (flem:thm) (facts:thm list) : tactic = fun g ->
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    hfr_cl_noprot facts;
    hfr_cl_incomplete;
    hfr_cl_view;
    hfr_atom_generic0 flem facts;
    hfr_atom_generic2 flem facts;
    hfr_atom_conj flem facts;
    (hfr_triv_tac facts THEN hfr_keep_dec flem THEN hfr_cl_pre_imp);
    hfr_cl_stuffer flem facts;
    (DISCH_TAC THEN hfr_keep_dec0 flem THEN REPEAT CONJ_TAC THEN
     FIRST_ASSUM ACCEPT_TAC);
    (hfr_cl_secrets_ch facts THEN hfr_atom_generic0 flem facts)] g;;

(* ------------------------------------------------------------------------- *)
(* The frame of the glue for the Finished kind: two lists of regions, merged *)
(* into one; the regions of the frame inside the blocks of the connection    *)
(* are inside the regions of the allocator and inside live blocks.           *)
(* ------------------------------------------------------------------------- *)

let hfr_frame_simp_cf (mtype:thm) (fr:thm) : thm =
  REWRITE_RULE [S2N_HFR_MAYCHANGE_APPEND; APPEND] (hfr_frame_simp mtype fr);;

let hfr_after_frame_cf_tac (mt:term) : tactic =
  fun (asl,w) ->
    let fnd p = snd (find (fun (_,th) -> p (concl th)) asl) in
    let fr = hfr_find_frame_ss asl in
    let sm = fnd (fun c -> c = `sm = word 2:int32`) in
    let mth = fnd (fun c -> c = mt) in
    let fr' = hfr_frame_simp_cf mth (REWRITE_RULE[sm] fr) in
    (FIRST_X_ASSUM(fun th -> if th = fr then ALL_TAC else NO_TAC) THEN
     ASSUME_TAC fr') (asl,w);;

let hfr_cf_pairs =
  [`(hs:int64,392)`, `(hs:int64,496)`;
   `(word_add (hs:int64) (word 392),48)`, `(hs:int64,496)`;
   `(word_add (hs:int64) (word 440),24)`, `(hs:int64,496)`;
   `(word_add (conn:int64) (word 1896),13)`, `(conn:int64,4280)`;
   `(word_add (conn:int64) (word 472),48)`, `(conn:int64,4280)`;
   `(word_add (conn:int64) (word 576),16)`, `(conn:int64,4280)`;
   `(word_add (conn:int64) (word 2032),4)`, `(conn:int64,4280)`;
   `(iodata:int64,val(hwm:int32))`, `(iodata:int64,val(hsize:int32))`;
   `(word_add (sec:int64) (word 904),48)`, `(sec:int64,952)`];;

let hfr_after_ex_live_tac (pairs:(term*term) list) : tactic = fun (asl,w) ->
  let fnd name p =
    try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("hfr_after_ex_live_tac: no assumption " ^ name)
      in
  let ctac tm tac = TAC_PROOF((hfr_nov_asl asl, tm), tac) in
  let exs = map (fun (sub,blk) ->
    let exb = fnd "ex" (fun c ->
      c = mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
            mk_comb(`contained:int64#num->int64#num->bool`, blk)),
            `regions:(int64#num)list`)) in
    let ct = ctac
      (mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,sub),blk))
               hfr_cont_leaf in
    MATCH_MP S2N_HFR_EX_SUB (CONJ exb ct)) pairs in
  let lives = map (fun (sub,blk) ->
    let m = fnd "mem" (fun c -> c =
      mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`, blk),
                                            `(live:H->(int64#num)list) h`)) in
    let ct = ctac
      (mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,sub),blk))
               hfr_cont_leaf in
    MATCH_MP S2N_HFR_EX_SUB (CONJ (MATCH_MP S2N_HFR_MEM_EX m) ct)) pairs in
  MAP_EVERY ASSUME_TAC (exs @ lives) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The Finished kind: the trace with the client's Finished appended has both *)
(* Finished messages and the ServerHello that it had.                        *)
(* ------------------------------------------------------------------------- *)

let hfr_trace_cf_tm =
 `tls_sent_sh (tls_ev_msgs (APPEND tr [EvMsg true m])) /\
  tls_nfin (tls_ev_msgs (APPEND tr [EvMsg true m])) = 2`;;

let hfr_trace_facts_cf_tac : tactic = fun (asl,w) ->
  let ths = CONJUNCTS S2N_HFR_MSG_TYPES in
  let fnd c = snd (find (fun (_,t) -> concl t = c) asl) in
  let sh = fnd `tls_sent_sh (tls_ev_msgs tr)`
  and nf1 = fnd `tls_nfin (tls_ev_msgs tr) = 1`
  and hd20 = fnd `HD (m:byte list) = word 20`
  and nm = fnd `~(m:byte list = [])` in
  let g1 = `tls_sent_sh (tls_ev_msgs (APPEND tr [EvMsg true m]))`
  and g2 = `tls_nfin (tls_ev_msgs (APPEND tr [EvMsg true m])) = 2` in
  let f1 = TAC_PROOF((asl,g1),
    REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG] THEN
    MP_TAC(SPECL [`tls_ev_msgs tr`; `m:byte list`] S2N_HFR_SENT_SH_APPEND) THEN
    REWRITE_TAC[hd20; nm; sh] THEN REWRITE_TAC ths THEN
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[th])) in
  let f2 = TAC_PROOF((asl,g2),
    REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG; S2N_HFR_NFIN_APPEND; nf1; hd20; nm]
      THEN
    REWRITE_TAC ths THEN REWRITE_TAC[ARITH]) in
  MAP_EVERY ASSUME_TAC [f1; f2] (asl,w);;

(* the postcondition Q of the glue for the Finished kind: the region in the
   middle (after the secrets update) mc and the final region m', the
   observations of AWS-LC's decoders that the key schedule keeps and the
   facts of the new client key *)
let hfr_after_q_cf_tac : tactic = fun (asl,w) ->
  let find_head nm = snd (find (fun (_,th) -> hfr_has_head nm th) asl) in
  let q' = CONV_RULE(DEPTH_CONV BETA_CONV)
             (REWRITE_RULE[s2n_hfr_q] (find_head "s2n_hfr_q")) in
  let ties = CONJUNCT1 (REWRITE_RULE[s2n_lib_ties] (find_head "s2n_lib_ties"))
    in
  let norm = REWRITE_RULE[ALL; VAL_WORD; DIMINDEX_32; COND_CLAUSES] in
  (MAP_EVERY ASSUME_TAC (CONJUNCTS (CONJUNCT2 q')) THEN
   X_CHOOSE_THEN `mc:num` (fun mth ->
     let pa = REWRITE_RULE[s2n_hfr_pa] (CONJUNCT1 mth) in
     let tie_inst = MP (SPECL [`mc:num`; `mreg:num`] ties) (CONJUNCT1 pa) in
     MAP_EVERY ASSUME_TAC (CONJUNCT2 pa :: CONJUNCTS tie_inst) THEN
     X_CHOOSE_THEN `m':num` (fun rth ->
       let rth' = CONV_RULE(DEPTH_CONV GEN_BETA_CONV) (norm rth) in
       let rth'' = CONV_RULE(DEPTH_CONV NUM_RED_CONV) rth' in
       MAP_EVERY ASSUME_TAC (hfr_conjs rth''))
       (CONJUNCT2 mth)) (CONJUNCT1 q')) (asl,w);;

(* the final region (CF): the observations of the decoders are those of the
   entry, except the aead context of the client, and the digest relations are
   those of the entry outside the contexts of the hashes *)
let hfr_dec_compose_cf_tac : tactic = fun (asl,w) ->
  let fnd c = snd (find (fun (_,t) -> concl t = c) asl) in
  let comp f =
    let a = fnd (mk_eq(mk_comb(f,`m':num`),mk_comb(f,`mc:num`)))
    and b = fnd (mk_eq(mk_comb(f,`mc:num`),mk_comb(f,`mreg:num`))) in
    TRANS a b in
  let ths = map comp [`blkv:num->int64->num option`;
                      `cipv:num->int64->C option`;
                      `pkv:num->int64->num option`;
                      `kv:num->int64->kex_obj option`] in
  let dm0 = snd (find (fun (_,t) -> hfr_has_head "s2n_hfr_dm" t) asl) in
  let step = snd (find (fun (_,t) ->
    concl t = `!q a bs. ~(q = word 0:int64) /\ (mdr:num->int64->num->byte
      list->bool) mc q a bs ==> mdr m' q a bs`) asl) in
  let dm = MP (SPECL [`mdr:num->int64->num->byte list->bool`;
                      `ctx:num->int64`; `mreg:num`; `mc:num`; `m':num`]
                     S2N_HFR_DM_COMPOSE) (CONJ dm0 step) in
  MAP_EVERY ASSUME_TAC (dm :: ths) (asl,w);;

let hfr_hashes_facts_tac (flem:thm) (facts:thm list) : tactic =
  hfr_hashes_facts_gen_tac [] flem facts;;

let hfr_trace_facts_of (asl:(string*thm) list) : thm list =
  map snd (filter (fun (_,th) ->
    concl th = `~tls_sent_sh (tls_ev_msgs (APPEND tr [EvMsg true m]))` ||
    concl th = `tls_nfin (tls_ev_msgs (APPEND tr [EvMsg true m])) = 0`) asl)
  @ [S2N_HFR_BUTLAST_MSGS];;

let hfr_trace_facts_of_cf (asl:(string*thm) list) : thm list =
  map snd (filter (fun (_,th) ->
    concl th = `tls_sent_sh (tls_ev_msgs (APPEND tr [EvMsg true m]))` ||
    concl th = `tls_nfin (tls_ev_msgs (APPEND tr [EvMsg true m])) = 2` ||
    concl th = `tls_sent_sh (tls_ev_msgs (tr:tls_ev list))`) asl)
  @ [S2N_HFR_BUTLAST_MSGS];;

let S2N_HFR_NFIN1_NONEMPTY = prove
 (`!(ms:(byte list)list). tls_nfin ms = 1 ==> ~(ms = [])`,
  GEN_TAC THEN REWRITE_TAC[tls_nfin] THEN
  ASM_CASES_TAC `ms:(byte list)list = []` THEN
  ASM_REWRITE_TAC[FILTER; LENGTH] THEN ARITH_TAC);;

(* the statements of the file have no free variables *)
let () =
  let ths = [S2N_HFR_EX_SUB; S2N_HFR_MEM_EX; S2N_HFR_STATIC_EX3;
    S2N_HFR_NULL_EX3; S2N_HFR_BIT251; S2N_HFR_BYTELIST0;
    S2N_HFR_NFIN1_NONEMPTY] in
  if exists (fun th -> frees (concl th) <> []) ths
  then failwith "s2n_hsl_finish_read_after.ml: free variables in a theorem";
  ();;
