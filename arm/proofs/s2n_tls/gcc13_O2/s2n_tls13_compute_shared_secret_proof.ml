(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_compute_shared_secret_spec.ml. The      *)
(* cases are split before the simulation: a NULL conn; for the ECDHE secret  *)
(* (no KEM group) a NULL config and NULL security policies, which make       *)
(* s2n_tls13_compute_ecc_shared_secret fail; for the KEM group a NULL KEM    *)
(* and a NULL KEM secret. Each case is simulated to the end by S2N_RUN_TAC   *)
(* (copied with stop points, as in                                           *)
(* s2n_tls13_compute_pq_shared_secret_proof.ml), with handlers for the       *)
(* calls. The two computations of the secret are used through corollaries of *)
(* their theorems with the outcomes merged into a failure and a success that *)
(* carries the negated failure conditions; on success the outcome is split   *)
(* on an empty secret, and otherwise the snapshot of the allocator is        *)
(* restated with the block of the secret in front of the live blocks and a   *)
(* contents function that gives its bytes. The calls of the two wipes are    *)
(* instances of their contracts for the live blocks and contents of that     *)
(* snapshot (the blobs stay freeable in the larger list of blocks, and the   *)
(* blobs of the pre-shared keys in the blocks that the first wipe keeps),    *)
(* each followed by a new snapshot. At the end the block of the secret is    *)
(* taken out of the contents of the kept blocks.                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_compute_shared_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_TLS13_COMPUTE_SHARED_SECRET_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_tls13_compute_shared_secret"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Writes into part of a live block that the snapshot does not record (as   *)
(* in s2n_tls13_compute_pq_shared_secret_proof.ml): the snapshot stays      *)
(* (S2N_TCSS_SNAPSHOT_ASSIGNS_SUB, the version of ALLOC_SNAPSHOT_ASSIGNS of  *)
(* utils/alloc_call.ml for a range inside a live block b), and the range is  *)
(* inside the owned regions (S2N_TCSS_EX_CONTAINED_SUB).                     *)
(* ------------------------------------------------------------------------- *)

let S2N_TCSS_SNAPSHOT_ASSIGNS_SUB = prove
 (`!regions align heap_repr live alloc free (h:H) blocks cont b a k.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\b. EX (contained b) regions) blocks /\
     MEM b (live h) /\ contained (a,k) b /\
     ALL (nonoverlapping (a,k)) blocks
     ==> !s s'. alloc_snapshot heap_repr h blocks cont s /\
                ASSIGNS (memory :> bytes(a,k)) s s'
                ==> alloc_snapshot heap_repr h blocks cont s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN
  DISCH_THEN(CHOOSE_THEN (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC ALLOC_SNAPSHOT_FRAME THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
  MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
  REWRITE_TAC[bytes8] THEN MATCH_MP_TAC ORTHOGONAL_MEMORY_BYTES THENL
   [ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[ALL_MEM];
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `blocks:(int64#num)list` THEN ASM_REWRITE_TAC[]]);;

let S2N_TCSS_EX_CONTAINED_SUB = prove
 (`!b a k (l:(int64#num)list).
     EX (contained b) l /\ contained (a,k) b ==> EX (contained (a,k)) l`,
  REWRITE_TAC[FORALL_PAIR_THM; GSYM EX_MEM] THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN MESON_TAC[CONTAINED_TRANS]);;

(* Linear arithmetic on the values of 32-bit and 64-bit words, with their   *)
(* bounds and the bounds among the assumptions                               *)

let S2N_TCSS_VAL_ARITH_TAC =
  REWRITE_TAC[VAL_WORD_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32; DIMINDEX_64;
              ADD_CLAUSES; LE_REFL] THEN
  W(fun (asl,w) ->
    let bnds = mapfilter (fun (_,th) ->
      let c = concl th in
      if (is_binary "<" c || is_binary "<=" c) && type_of(lhand c) = `:num` &&
         not(can (find_term (fun t -> is_const t &&
                    fst(dest_const t) = "read")) c)
      then th else fail()) asl in
    let vb = map (fun v -> CONV_RULE(ONCE_DEPTH_CONV DIMINDEX_CONV)
                             (ISPEC (rand v) VAL_BOUND))
      (setify(find_terms (fun t -> match t with
          Comb(Const("val",_),v) -> is_var v
        | _ -> false) w)) in
    let facts = map (CONV_RULE NUM_REDUCE_CONV) (bnds @ vb) in
    POP_ASSUM_LIST(K ALL_TAC) THEN MAP_EVERY ASSUME_TAC facts THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT] THEN
    ASM_ARITH_TAC);;

(* contained (word_add q (word w),k) (q,n) or contained (q,k) (q,n) from the *)
(* arithmetic facts among the assumptions                                    *)

let S2N_TCSS_SUBCONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),k)),
           Comb(Comb(Const(",",_),q),n)) ->
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN
        (if a = q then
           REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES]
         else
           REWRITE_TAC[WORD_RULE `word_sub (word_add q x) q:int64 = x`]) THEN
        S2N_TCSS_VAL_ARITH_TAC
    | _ -> failwith "S2N_TCSS_SUBCONTAINED_TAC");;

(* The blocks b with EX (contained b) regions among the assumptions          *)

let s2n_tcss_ex_blocks asl =
  mapfilter (fun (_,th) -> match concl th with
      Comb(Comb(Const("EX",_),Comb(Const("contained",_),b)),
           Var("regions",_)) -> b
    | _ -> fail()) asl;;

(* ALLOC_SNAPSHOT_FRAME_TAC of utils/alloc_call.ml, with writes into parts   *)
(* of the candidate blocks as a third case                                   *)

let S2N_TCSS_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and bytes_comp rg =
    mk_binop `(:>):(armstate,int64->byte)component->
                   ((int64->byte),num)component->(armstate,num)component`
             `memory:(armstate,int64->byte)component`
             (mk_comb(`bytes:int64#num->((int64->byte),num)component`,rg)) in
  W(fun (asl,w) ->
    let s,bod = dest_forall w in
    let s',bod' = dest_forall bod in
    let snap = lhand(lhand bod') in
    let ins = term_match [] pat snap in
    let th1 = INSTANTIATE ins th0 in
    let hr = rand(rator(rator(rator(rator snap)))) in
    let model_th = snd(find (is_allocator_model hr o concl o snd) asl) in
    let regions = rand(rator(rator(rator(rator(rator(concl model_th)))))) in
    let ant2 = vsubst [regions,`regions:(int64#num)list`]
                      (rand(lhand(concl th1))) in
    let blocks_th = snd(find (fun (_,th) -> aconv (concl th) ant2) asl) in
    let sth = MATCH_MP th1 (CONJ model_th blocks_th) in
    let orth_th = CONJUNCT1 sth and mem_th = CONJUNCT2 sth in
    let sub_th =
      let bv = genvar `:int64#num` and av = genvar `:int64`
      and kv = genvar `:num` in
      let th = INSTANTIATE ins
                (INST [bv,`b:int64#num`; av,`a:int64`; kv,`k:num`]
                  (SPEC_ALL S2N_TCSS_SNAPSHOT_ASSIGNS_SUB)) in
      let th' = REWRITE_RULE[IMP_CONJ]
                 (INST [regions,`regions:(int64#num)list`] th) in
      GENL [bv; av; kv]
       (REWRITE_RULE[IMP_IMP] (MP (MP th' model_th) blocks_th)) in
    let cands = s2n_tcss_ex_blocks asl in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let sub_side_tac =
      MATCH_MP_TAC sub_th THEN
      FIRST(map (fun b ->
        EXISTS_TAC b THEN REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[MEM] THEN NO_TAC;
          S2N_TCSS_SUBCONTAINED_TAC;
          ALL_NONOVERLAPPING_TAC]) cands) in
    let leaf_tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
      | Comb(Const("ASSIGNS",_),c) ->
          (match (try Some(memory_range_of c) with Failure _ -> None) with
             Some rg ->
               (if c = bytes_comp rg
                then (MATCH_MP_TAC mem_th THEN mem_side_tac) ORELSE
                     sub_side_tac
                else MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
                     EXISTS_TAC
                      (mk_icomb(`ASSIGNS:(armstate,num)component->
                                         armstate->armstate->bool`,
                                bytes_comp rg)) THEN
                     REWRITE_TAC[ETA_AX] THEN
                     CONJ_TAC THENL
                      [SUBSUMED_ASSIGNS_TAC;
                       (MATCH_MP_TAC mem_th THEN mem_side_tac) ORELSE
                       sub_side_tac]) g
           | None ->
             (MATCH_MP_TAC orth_th THEN
              CONV_TAC ORTHOGONAL_COMPONENTS_CONV) g)
      | _ -> failwith "S2N_TCSS_SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) g
      | r -> (try leaf_tac g with Failure msg ->
                failwith(msg ^ " at " ^ string_of_term r)) in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV(ALLOC_FRAME_CANON_CONV THENC
                             REWRITE_CONV[VAL_WORD_0; WORD_ADD_0])))))) THEN
    tac);;

let S2N_TCSS_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_TCSS_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

(* The contents of the live blocks with a new block in front                 *)

let S2N_TCSS_ALL_COND = prove
 (`!(f:int64#num->num) g p n v l.
     ALL (\(q,m). ~(q = p)) l /\ ALL (\b. f b = g b) l
     ==> ALL (\b. f b = (if b = (p,n) then v else g b)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* The state of the allocator and the contents function of the snapshot     *)

let s2n_tcss_snapshot asl =
  match concl(snd(find (is_alloc_snapshot o concl o snd) asl)) with
    Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),c),_) ->
      hh,c
  | _ -> failwith "s2n_tcss_snapshot";;

(* ------------------------------------------------------------------------- *)
(* The windows of the callees below the stack pointer, inside the window of  *)
(* sk + 384 bytes of the stack region: the facts about them from those about *)
(* that window.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_TCSS_WINDOW_CONTAINED = prove
 (`!(sp:int64) sk c.
     c <= sk + 384 /\ (sk + 384) + 32 <= 2 EXP 64
     ==> contained (word_sub sp (word c),c)
                   (word_sub sp (word(sk + 384)),sk + 384)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word c)) (word_sub sp (word(sk + 384))):int64 =
    word((sk + 384) - c)`
   SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word c)) (word_sub sp (word d)):int64 =
      word_sub (word d) (word c)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `((sk + 384) - c) MOD 2 EXP 64 = (sk + 384) - c`
     SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]]);;

let S2N_TCSS_SUB_NONOV = prove
 (`(!a n b m c k.
      contained (b,m) (a:int64,n) /\ nonoverlapping (a,n) (c:int64,k)
      ==> nonoverlapping (b,m) (c,k)) /\
   (!a n b m l:(int64#num)list.
      contained (b,m) (a:int64,n) /\ ALL (nonoverlapping (a,n)) l
      ==> ALL (nonoverlapping (b,m)) l)`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(a:int64,n:num)` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN ASM_MESON_TAC[]]);;

(* contained (word_sub sp (word c),m) (word_sub sp (word d),n), for the      *)
(* windows of fixed size of the callees inside the stack region             *)

let S2N_TCSS_WCONTAINED = prove
 (`!(sp:int64) c d m n.
     c <= d /\ d < 2 EXP 64 /\ (d - c) + m <= n
     ==> contained (word_sub sp (word c),m) (word_sub sp (word d),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word c)) (word_sub sp (word d)):int64 =
    word(d - c)`
   SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word c)) (word_sub sp (word d)):int64 =
      word_sub (word d) (word c)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `(d - c) MOD 2 EXP 64 = d - c` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]]);;

let S2N_TCSS_WCONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),
                Comb(Comb(Const(",",_),
                          Comb(Comb(Const("word_sub",_),sp),
                               Comb(Const("word",_),c))),m)),
           Comb(Comb(Const(",",_),
                     Comb(Comb(Const("word_sub",_),sp'),
                          Comb(Const("word",_),d))),n)) when sp = sp' ->
        MATCH_MP_TAC S2N_TCSS_WCONTAINED THEN
        REPEAT CONJ_TAC THEN
        (ARITH_TAC ORELSE
         (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            let c = concl th in
            (is_binary "<" c || is_binary "<=" c) &&
            type_of(lhand c) = `:num` &&
            not(can (find_term (fun t -> is_const t &&
                       mem (fst(dest_const t)) ["read"; "val"])) c)))) THEN
          ARITH_TAC))
    | _ -> failwith "S2N_TCSS_WCONTAINED_TAC");;

let s2n_tcss_value asl c s =
  let l = mk_comb(c,s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = l) asl)));;

(* ------------------------------------------------------------------------- *)
(* The frame with stack regions at symbolic offsets (as in                   *)
(* s2n_ecc_evp_generate_ephemeral_key_proof.ml), in the tactics of           *)
(* utils/alloc_call.ml for the subsumption of frames (ALLOC_SUBSUMED_TAC,    *)
(* ALLOC_REBASE_TAC and ALLOC_FINAL_STATE_TAC, copied with that leaf).       *)
(* ------------------------------------------------------------------------- *)

let S2N_TCSS_CONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        let t = list_mk_icomb "word_sub" [a;b] in
        let fvs = filter (fun v -> type_of v = `:int64` || type_of v = `:num`)
                    (frees t) in
        let t0 = subst (map (fun v -> (if type_of v = `:num` then `0`
                                       else `word 0:int64`),v) fvs) t in
        let dth = DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV) t0 in
        let d = rand(rhs(concl dth)) in
        let eth = prove(mk_eq(t,mk_comb(`word:num->int64`,d)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ARITH_TAC
    | _ -> failwith "S2N_TCSS_CONTAINED_TAC");;

let S2N_TCSS_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_TCSS_CONTAINED_TAC ORELSE
     S2N_TCSS_WCONTAINED_TAC) in
  let sub_tac (asl,w as g) =
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     MATCH_MP_TAC S2N_TCSS_EX_CONTAINED_SUB THEN
     FIRST(map (fun b ->
       EXISTS_TAC b THEN CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; S2N_TCSS_SUBCONTAINED_TAC])
       (s2n_tcss_ex_blocks asl))) g in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (sub_tac THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_TCSS_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_TCSS_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_TCSS_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_TCSS_ALLOC_SUBSUMED_TAC idem_th) in
    let tc_th = MATCH_MP SUBSUMED_FOR_SEQ
                  (CONJ idem_th (CONJ (sub t) (sub c))) in
    let seq_th = MATCH_MP SEQ_INTRO (CONJ tr_th c_th) in
    let fth = MP (SPECL [sb; sv'] (REWRITE_RULE[subsumed] tc_th)) seq_th in
    let lth = BETA_RULE(ISPECL [step; mk_abs(sp,q); f; sb; sv']
                               EVENTUALLY_REBASE) in
    (MATCH_MP_TAC lth THEN
     CONJ_TAC THENL [ACCEPT_TAC fth; ALL_TAC] THEN
     CONJ_TAC THENL [ACCEPT_TAC idem_th; ALL_TAC] THEN
     REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
       (fun th -> concl th = concl tr_th)))) gl;;

let S2N_TCSS_ALLOC_FINAL_STATE_TAC sv =
  S2N_TCSS_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_TCSS_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_stuffer_alloc_proof.ml (copies of its helpers).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_TCSS_FRAME_SPLIT_CONV =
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

let S2N_TCSS_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_TCSS_FRAME_SPLIT_CONV tm in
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

let S2N_TCSS_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_TCSS_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_TCSS_FINAL_TAC sv =
  S2N_TCSS_IDEMPOT_TAC THEN S2N_TCSS_ALLOC_FINAL_STATE_TAC sv;;

let S2N_TCSS_STACK_BOUND = prove
 (`!(sp:int64) sk k a n.
     nonoverlapping (word_sub sp (word sk),sk + k) (a,n) /\ ~(n = 0)
     ==> sk + k <= 2 EXP 64`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `sk + k = 0` THEN
  ASM_REWRITE_TAC[LE_0] THEN
  MP_TAC(ISPECL [`2 EXP 64`; `val(word_sub sp (word sk):int64)`;
                 `sk + k:num`; `val(a:int64)`; `n:num`]
                NONOVERLAPPING_IMP_SMALL_2) THEN
  ASM_REWRITE_TAC[GSYM DIMINDEX_64; GSYM nonoverlapping] THEN
  REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC);;

(* word_sub (word_add x (word c)) (word(y + k)) for numerals c >= k, as      *)
(* word_sub (word_add x (word(c - k))) (word y) or word_sub x (word y)       *)

let S2N_TCSS_STACK_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                     word_sub (word_add x (word a)) (word y)`,
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_sub",_),
                Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),c))),
           Comb(Const("word",_),Comb(Comb(Const("+",_),y),k)))
        when is_numeral c && is_numeral k && type_of x = `:int64` ->
        let cn = dest_numeral c and kn = dest_numeral k in
        if cn </ kn then failwith "STACK_NORM_CONV" else
        if cn =/ kn then ISPECL [x; k; y] ALLOC_STACK_OFFSET else
        let th = ISPECL [x; mk_numeral(cn -/ kn); k; y] lemma in
        CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) th
    | _ -> failwith "STACK_NORM_CONV";;

(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_TCSS_SNAPSHOT_TAC sv =
  fun (asl,w as gl) ->
    let ath = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),
                  Abs(b,Comb(Comb(Const("=",_),
                    Comb(Comb(Const("read",_),_),s)),Comb(_,b')))),_) ->
          s = sv && b' = b
      | _ -> false) asl) in
    let model_th = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true
      | _ -> false) asl) in
    let hr = el 2 (snd(strip_comb(concl model_th)))
    and lv = el 3 (snd(strip_comb(concl model_th))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(hr',_),s) -> hr' = hr && s = sv
      | _ -> false) asl) in
    let blocks = rand(concl ath) in
    let lth =
      if is_comb blocks && rator blocks = lv &&
         rand blocks = rand(rator(concl hth))
      then [CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model_th hth))]
      else [] in
    let sth = PURE_ONCE_REWRITE_RULE[GSYM alloc_snapshot] (CONJ hth ath) in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
     ASSUME_TAC sth THEN MAP_EVERY ASSUME_TAC lth) gl;;

(* The conditions of the theorem of a callee                                 *)

let S2N_TCSS_SUB_NONOV_MOD = prove
 (`(!a n b m x k.
      contained (b,m) (a:int64,n) /\
      nonoverlapping_modulo (2 EXP 64) (val a,n) (x,k)
      ==> nonoverlapping_modulo (2 EXP 64) (val b,m) (x,k)) /\
   (!a n b m x k.
      contained (b,m) (a:int64,n) /\
      nonoverlapping_modulo (2 EXP 64) (x,k) (val a,n)
      ==> nonoverlapping_modulo (2 EXP 64) (x,k) (val b,m))`,
  REWRITE_TAC[contained; DIMINDEX_64] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_SUBREGIONS THENL
   [MAP_EVERY EXISTS_TAC [`val(a:int64)`; `n:num`; `x:num`; `k:num`];
    MAP_EVERY EXISTS_TAC [`x:num`; `k:num`; `val(a:int64)`; `n:num`]] THEN
  ASM_REWRITE_TAC[CONTAINED_MODULO_REFL; LE_REFL]);;

(* A goal about the window of a callee, from a fact about the stack region  *)
(* (or its part below the stack pointer) by containment                      *)

let S2N_TCSS_WINDOW_CONTAINED2 = prove
 (`!(sp:int64) sk c.
     c <= sk + 384 /\ (sk + 384) + 32 <= 2 EXP 64
     ==> contained (word_sub sp (word c),c)
                   (word_sub sp (word(sk + 384)),(sk + 384) + 32)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word c)) (word_sub sp (word(sk + 384))):int64 =
    word((sk + 384) - c)`
   SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word c)) (word_sub sp (word d)):int64 =
      word_sub (word d) (word c)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `((sk + 384) - c) MOD 2 EXP 64 = (sk + 384) - c`
     SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]]);;

let S2N_TCSS_WIN_GOAL_TAC =
  let win t = match t with
      Comb(Comb(Const(",",_),Comb(Const("val",_),
           Comb(Comb(Const("word_sub",_),Var("stackpointer",_)),
                Comb(Const("word",_),c)))),c') when c = c' -> c
    | _ -> failwith "win" in
  W(fun (asl,w) ->
    let x,y = match w with
        Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),x),y) -> x,y
      | _ -> failwith "S2N_TCSS_WIN_GOAL_TAC" in
    let left,c = try true,win x with Failure _ -> false,win y in
    let bth = snd(find (fun (_,th) ->
      concl th = `(sk + 384) + 32 <= 2 EXP 64`) asl) in
    let cle = ARITH_RULE(mk_binop `(<=):num->num->bool` c `sk + 384`) in
    let cths = map (fun th -> MATCH_MP (SPECL [`stackpointer:int64`; `sk:num`;
                                                c] th) (CONJ cle bth))
                   [S2N_TCSS_WINDOW_CONTAINED; S2N_TCSS_WINDOW_CONTAINED2] in
    let m = (if left then CONJUNCT1 else CONJUNCT2) S2N_TCSS_SUB_NONOV_MOD in
    FIRST(map (fun cth -> FIRST_ASSUM(fun th ->
      ACCEPT_TAC(MATCH_MP m (CONJ cth th)))) cths));;

let S2N_TCSS_RESOLVE_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && not(is_forall(concl th)) then
      FIRST_ASSUM(fun ath ->
        if concl ath = lhand(concl th) then STRIP_ASSUME_TAC(MP th ath)
        else NO_TAC)
    else NO_TAC));;

let rec S2N_TCSS_SIDE_TAC g =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  (CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
   ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
   TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
   (FIRST_ASSUM ACCEPT_TAC ORELSE
    (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
    W(fun (asl,w) ->
      if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
    S2N_TCSS_WIN_GOAL_TAC ORELSE
    NONOVERLAPPING_TAC ORELSE
    (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
    (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
    FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN
                          NO_TAC) ORELSE
    W(fun (asl,w) ->
      if is_imp w
      then DISCH_TAC THEN S2N_TCSS_RESOLVE_TAC THEN S2N_TCSS_SIDE_TAC
      else NO_TAC) ORELSE
    FAIL_TAC "SIDE_TAC")) g;;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

(* Writes of no bytes, in the frames of callees for empty blobs             *)

let S2N_TCSS_ASSIGNS_EMPTY = prove
 (`!a:int64. ASSIGNS (memory :> bytes(a,0)) = (=)`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ASSIGNS_THM] THEN
  REWRITE_TAC[WRITE_COMPONENT_COMPOSE; bytes] THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  MP_TAC(EXTENSIONALLY_VALID_COMPONENT_CONV
   `extensionally_valid_component (memory:(armstate,int64->byte)component)`)
  THEN REWRITE_TAC[EXTENSIONALLY_VALID_COMPONENT] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]));;
let S2N_TCSS_MAYCHANGE_EMPTY = prove
 (`!a:int64 l. MAYCHANGE (CONS (memory :> bytes(a,0)) l) = MAYCHANGE l`,
  REWRITE_TAC[MAYCHANGE; S2N_TCSS_ASSIGNS_EMPTY; SEQ_ID]);;

(* word_add (word_add x (word a)) (word b) as word_add x (word(a + b)),      *)
(* the form of the simulation (the callee's fields at offsets of a struct    *)
(* inside the connection)                                                    *)

let S2N_TCSS_ADDR_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b. word_add (word_add x (word a)) (word b) =
                   word_add x (word(a + b))`,
    REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]) in
  TOP_DEPTH_CONV
   (REWR_CONV lemma THENC RAND_CONV(RAND_CONV(TRY_CONV NUM_ADD_CONV)));;

let S2N_TCSS_SUB_TAC (execth,subth) =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_TCSS_IDEMPOT_TAC THEN
    S2N_TCSS_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; VAL_WORD_0;
                   S2N_TCSS_MAYCHANGE_EMPTY; READ_MEMORY_BYTES_TRIVIAL;
                   fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_TCSS_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_TCSS_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC S2N_TCSS_ADDR_NORM_CONV THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC S2N_TCSS_ALL_COND THEN ASM_REWRITE_TAC[] THEN
          NO_TAC) THEN
      FAIL_TAC "SUB_TAC: precondition";
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_TCSS_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_TCSS_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* Val forms of the facts that pointers are not NULL, and the implications   *)
(* of a postcondition resolved by the facts (as in                           *)
(* s2n_ecc_evp_compute_shared_secret_proof.ml).                              *)
(* ------------------------------------------------------------------------- *)

let S2N_TCSS_VALS_TAC =
  ASSUM_LIST(fun ths ->
    let cs = map concl ths in
    MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then
        let th' = REWRITE_RULE[GSYM VAL_EQ_0] th in
        if mem (concl th') cs then ALL_TAC else ASSUME_TAC th'
      else ALL_TAC) ths);;
(* ------------------------------------------------------------------------- *)
(* The windows of the callees below the stack pointer, added just before a  *)
(* call and removed after it (every store checks the memory facts against    *)
(* all the separation facts): their facts from those (in the modular form of *)
(* NONOVERLAPPING_CLAUSES) of the window of sk + 384 bytes.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_TCSS_WINDOW_MOD_TAC c =
  W(fun (asl,w) ->
    let bth = snd(find (fun (_,th) ->
      concl th = `(sk + 384) + 32 <= 2 EXP 64`) asl) in
    let cle = ARITH_RULE(mk_binop `(<=):num->num->bool` c `sk + 384`) in
    let cth = MATCH_MP (SPECL [`stackpointer:int64`; `sk:num`; c]
                         S2N_TCSS_WINDOW_CONTAINED) (CONJ cle bth) in
    let m1,m2 = CONJ_PAIR S2N_TCSS_SUB_NONOV_MOD in
    let r2 = CONJUNCT2 S2N_TCSS_SUB_NONOV in
    let reg = `(word_sub stackpointer (word(sk + 384)):int64,sk + 384)` in
    let vreg =
      `(val(word_sub stackpointer (word(sk + 384)):int64),sk + 384)` in
    let cs = map (concl o snd) asl in
    let add th = if mem (concl th) cs then ALL_TAC else ASSUME_TAC th in
    MAP_EVERY (fun (_,th) ->
      match concl th with
        Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),r),_)
          when r = vreg -> add(MATCH_MP m1 (CONJ cth th))
      | Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),_),r)
          when r = vreg -> add(MATCH_MP m2 (CONJ cth th))
      | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_)
          when r = reg -> add(MATCH_MP r2 (CONJ cth th))
      | _ -> ALL_TAC) asl);;

let S2N_TCSS_UNWINDOW_TAC c =
  let wt = mk_comb(mk_comb(`word_sub:int64->int64->int64`,
                           `stackpointer:int64`),
                   mk_comb(`word:num->int64`,c)) in
  let is_sep tm =
    match tm with
      Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),_),_) -> true
    | Comb(Comb(Const("nonoverlapping",_),_),_) -> true
    | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_sep(concl th) && free_in wt (concl th))));;

let S2N_TCSS_WINDOWED c tac k =
  if c = `sk + 384` then tac k else
  S2N_TCSS_WINDOW_MOD_TAC c THEN tac k THEN S2N_TCSS_UNWINDOW_TAC c;;
let S2N_TCSS_RUN_UNTIL_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_RUN_TAC: no current state" in
  let pc_offset t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
           Comb(Const("word",_),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let value asl c s =
    let l = mk_comb(c,s) in
    try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                          lhand(concl th) = l) asl)))
    with Failure _ -> failwith "S2N_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs,stops) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n ->
         (if mem n stops then ALL_TAC
          else if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_RUN_TAC: unknown TLS variable")
              | None -> failwith "S2N_RUN_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

let s2n_tcss_model_th asl =
  snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Comb(Comb(Comb(Comb(Const("allocator_model",_),_),
           _),_),_),_),_) -> true | _ -> false) asl);;
(* ------------------------------------------------------------------------- *)
(* The conditions of the wiping callees after the computation of the secret: *)
(* the keys keep being freeable, the blobs keep being freeable in a list     *)
(* with more blocks or with the blocks of other blobs left out, and the      *)
(* frames of AWS-LC's objects compose.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_TCSS_FREEABLE_FILTER = prove
 (`!l l' (ds:int64 list) v.
     (!x. MEM x l ==> MEM x l') /\ s2n_blob_freeable l v /\
     (s2n_blobv_data v = word 0 \/ ~MEM (s2n_blobv_data v) ds)
     ==> s2n_blob_freeable (FILTER (\(q,n). ~MEM q ds) l') v`,
  REWRITE_TAC[s2n_blob_freeable; MEM_FILTER] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[]);;

let S2N_TCSS_FREEABLE_MONO = prove
 (`!l l' v. (!x. MEM x l ==> MEM x l') /\ s2n_blob_freeable l v
            ==> s2n_blob_freeable l' v`,
  REWRITE_TAC[s2n_blob_freeable] THEN MESON_TAC[]);;

let S2N_TCSS_ALL_FREEABLE_FILTER = prove
 (`!l l' (ds:int64 list) vs.
     (!x. MEM x l ==> MEM x l') /\ ALL (s2n_blob_freeable l) vs /\
     ALL (\v. s2n_blobv_data v = word 0 \/ ~MEM (s2n_blobv_data v) ds) vs
     ==> ALL (s2n_blob_freeable (FILTER (\(q,n). ~MEM q ds) l')) vs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  MESON_TAC[S2N_TCSS_FREEABLE_FILTER]);;

let S2N_TCSS_KEYS_FREEABLE_FRAME = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m m' ks.
     evp_kex_frame kv ko m (word 0) m' /\ s2n_evp_keys_freeable kv m ks
     ==> s2n_evp_keys_freeable kv m' ks`,
  REWRITE_TAC[evp_kex_frame; s2n_evp_keys_freeable; GSYM ALL_MEM] THEN
  MESON_TAC[]);;

let S2N_TCSS_KEYS_FRAME_TRANS = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m m' m'' ks.
     evp_kex_frame kv ko m (word 0) m' /\ s2n_evp_keys_frame kv ko m' ks m''
     ==> s2n_evp_keys_frame kv ko m ks m''`,
  REWRITE_TAC[evp_kex_frame; s2n_evp_keys_frame] THEN MESON_TAC[]);;

let S2N_TCSS_ALL_FILTER = prove
 (`!(P:A->bool) Q l. ALL P l ==> ALL P (FILTER Q l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; FILTER] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[ALL]);;

let S2N_TCSS_FILTER_CONS = prove
 (`!(ds:int64 list) p n l.
     ~MEM p ds
     ==> FILTER (\(q,m). ~MEM q ds) (CONS (p,n) l) =
         CONS (p,n) (FILTER (\(q,m). ~MEM q ds) l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[]);;

(* The new block p is not the block of a freeable blob of the old blocks    *)

let S2N_TCSS_NOT_MEM_DATA = prove
 (`!(l:(int64#num)list) p vs.
     ALL (\(q,m). ~(q = p)) l /\ ALL (s2n_blob_freeable l) vs /\
     ~(p = word 0)
     ==> ~MEM p (MAP s2n_blobv_data vs)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_MAP; s2n_blob_freeable; FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[]);;

(* The facts that the model gives about a block in front of the live blocks *)
(* (as in s2n_tls13_compute_pq_shared_secret_proof.ml)                      *)

let S2N_TCSS_LIVE_CONS = prove
 (`!regions align heap_repr live alloc free (h:H) s p n l.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ live h = CONS (p,n) l
     ==> ~(p = word 0) /\ EX (contained (p,n)) regions /\
         ALL (\(q,m). ~(q = p)) l /\ ALL (\b. EX (contained b) regions) l /\
         ALL (nonoverlapping (p,n)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o SPECL [`h:H`; `s:armstate`] o CONJUNCT1) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[ALL; PAIRWISE] THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  MESON_TAC[]);;

(* With no pre-shared keys, s2n_psk_parameters_wipe_secrets changes no     *)
(* blocks                                                                    *)

let S2N_TCSS_PW_WIPED_0 = prove
 (`!ac es. s2n_pw_wiped ac es 0 = ac`,
  REWRITE_TAC[s2n_pw_wiped]);;

let S2N_TCSS_PW_BLOBS_0 = prove
 (`!ac es. s2n_pw_blobs ac es 0 = []`,
  REWRITE_TAC[s2n_pw_blobs]);;

(* ------------------------------------------------------------------------- *)
(* The final contents: the new block in front of the kept blocks, and the    *)
(* contents of the kept blocks without the block of the secret.             *)
(* ------------------------------------------------------------------------- *)

let S2N_TCSS_FILTER_T = prove
 (`!l. FILTER (\(q:int64,n:num). T) l = l`,
  SUBGOAL_THEN `(\(q:int64,n:num). T) = (\x. T)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[];
    LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[FILTER]]);;

let S2N_TCSS_ALL_CC0 = prove
 (`!(f:int64#num->num) p n x c l.
     ALL (\(q,m). ~(q = p)) l /\
     ALL (\b. f b = (if b = (p,n) then x else c b)) l
     ==> ALL (\b. f b = c b) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p1:int64`; `p2:num`]) THEN
  ASM_SIMP_TAC[]);;

let S2N_TCSS_ALL_CCS_PW = prove
 (`!(f:int64#num->num) a e k p n x c l.
     ALL (\(q,m). ~(q = p)) l /\
     ALL (\b. f b = (if b = a
                     then s2n_pw_wiped (if b = (p,n) then x else c b) e k
                     else (if b = (p,n) then x else c b))) l
     ==> ALL (\b. f b = (if b = a then s2n_pw_wiped (c b) e k else c b)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p1:int64`; `p2:num`]) THEN
  ASM_SIMP_TAC[]);;

let S2N_TCSS_NE_OF_MEM = prove
 (`!(l:(int64#num)list) p a n.
     ALL (\(q,m). ~(q = p)) l /\ MEM (a,n) l ==> ~(p = a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two functions that compute the secret, for a connection that is not   *)
(* NULL, with their outcomes in two cases (success, or failure with the      *)
(* blob unchanged or zero and the live blocks of h): corollaries of their    *)
(* theorems, whose errors before the computation become failures with no    *)
(* change.                                                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_tcss_cor th =
  let vars,body = strip_forall(concl th) in
  let a,e = dest_imp body in
  let ens,args = strip_comb e in
  let step = el 0 args and p = el 1 args and q = el 2 args
  and f = el 3 args in
  let sv,qb = dest_abs q in
  let c1,rest = dest_conj qb in
  let c2,cnd = dest_conj rest in
  let rec chain t =
    if is_cond t then let c,(_,e) = dest_cond t in
                      let cs,l = chain e in c::cs,l
    else [],t in
  let conds,last = chain cnd in
  let evs,eb = strip_exists last in
  let rec rebuild t =
    if is_conj t then mk_conj(lhand t,rebuild(rand t)) else
    let c,(s1,f1) = dest_cond t in
    mk_cond(c,mk_conj(list_mk_conj(map mk_neg conds),s1),f1) in
  let q' = mk_abs(sv,mk_conj(c1,mk_conj(c2,list_mk_exists(evs,rebuild eb)))) in
  let a' = mk_conj(`~(conn:int64 = word 0)`,a) in
  let goal = list_mk_forall(vars,
               mk_imp(a',list_mk_comb(ens,[step;p;q';f]))) in
  prove(goal,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th' ->
      ASSUME_TAC(CONJUNCT1 th') THEN
      MP_TAC(MP (SPECL vars th) (CONJUNCT2 th'))) THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ_ALT] ENSURES_POSTCONDITION_THM)) THEN
    X_GEN_TAC sv THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `h:H`] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[EVP_KEX_FRAME_REFL]);;

(* A pair of contradictory assumptions P and ~P closes the goal            *)

let s2n_tcss_contra_tac =
  FIRST_ASSUM(fun th ->
    if is_neg(concl th) then
      FIRST_ASSUM(fun th' ->
        if concl th' = dest_neg(concl th)
        then CONTR_TAC(MP (REWRITE_RULE[NOT_DEF] th) th') else NO_TAC)
    else NO_TAC);;

let S2N_TCSS_ECC_COR =
  s2n_tcss_cor S2N_TLS13_COMPUTE_ECC_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_TCSS_PQ_COR =
  s2n_tcss_cor S2N_TLS13_COMPUTE_PQ_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* ------------------------------------------------------------------------- *)
(* The execution, the calls of the image functions, and the set-up.          *)
(* ------------------------------------------------------------------------- *)

let s2n_tcss_ex = S2N_TLS13_COMPUTE_SHARED_SECRET_GCC13_O2_EXEC;;

let s2n_tcss_sim th =
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_tcss_ex, th);;

let s2n_tcss_cs_call k =
  s2n_tcss_sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`pc:num`; `read X30 s`] k;;

let s2n_tcss_sub th = S2N_TCSS_SUB_TAC (s2n_tcss_ex,th);;

let S2N_TCSS_NZ2 = prove
 (`!p:int64 n k. nonoverlapping (p,n) (word 0,1) /\ k < n
                 ==> ~(word_add p (word k) = word 0)`,
  REWRITE_TAC[NONOVERLAPPING] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `0`] THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let s2n_tcss_setup_tac =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `shared_secret:int64`; `blob:num`; `config:int64`;
    `override:int64`; `cpolicy:int64`; `prefs:int64`; `scurve:int64`;
    `spkey:int64`; `ccurve:int64`; `cpkey:int64`; `mode:int32`;
    `own:int64`; `peer:int64`; `iana:int16`; `g:num`; `k:num`;
    `pp:byte list`; `kssd:int64`; `kssz:int32`; `kss:byte list`;
    `kg:int64`; `kem:int64`; `curve:int64`; `kfirst:byte`; `ksl:int16`;
    `spcurve:int64`; `spk:int64`; `cpcurve:int64`; `cpk:int64`;
    `spiana:int16`; `cpiana:int16`; `pcurve:int64`; `hown:int64`;
    `qcurve:int64`; `hpeer:int64`; `piana:int16`; `qiana:int16`;
    `hg:num`; `hk:num`; `hpp:byte list`; `b1:num`; `b2:num`; `b3:num`;
    `b4:num`; `b5:num`; `b6:num`; `ad:int64`; `asz:int32`; `aal:int32`;
    `ag:byte`; `len:int32`; `es:int32`; `fips:byte`; `m:num`; `h:H`;
    `cont:int64#num->num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 32 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `gkf:int64`;
    `fcf:int64`; `kcf:int64`; `eff:int64`; `cxf:int64`; `dif:int64`;
    `spf:int64`; `dvf:int64`; `cff:int64`; `pff:int64`; `ka:int64`;
    `kl:num`; `kv:num->int64->kex_obj option`; `ko:num->K`;
    `dh:num->num->byte list->byte list`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ARITH_RULE `sk + 416 = (sk + 384) + 32`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(fun th ->
    let rec first k rest acc =
      if k = 0 then acc,rest else
      let c,rest' = CONJ_PAIR rest in first (k - 1) rest' (acc @ [c]) in
    let fs,rest = first 19 th [] in
    MAP_EVERY ASSUME_TAC fs THEN S2N_TLS_CONTRACTS_TAC (el 6 fs) THEN
    STRIP_ASSUME_TAC rest) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 32):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sk + 384) + 32 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_TCSS_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]);;

let s2n_tcss_resolve t =
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = t
    then STRIP_ASSUME_TAC(MP th (ASSUME t)) else NO_TAC);;

let s2n_tcss_split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[];;

let s2n_tcss_init =
  S2N_TCSS_VALS_TAC THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_TCSS_SNAPSHOT_TAC `s0:armstate`;;

let s2n_tcss_final_with pre =
  W(fun (asl,w) -> S2N_TCSS_FINAL_TAC (rand w)) THEN pre THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
              UNWIND_THM2] THEN
  REPEAT CONJ_TAC THEN
  TRY(W(fun (asl,w) ->
    let hr = `heap_repr:H->armstate->bool` in
    let v,bod = dest_exists w in
    let sv = rand(find_term (fun t -> is_comb t && is_comb(rator t) &&
                              rator(rator t) = hr && rand(rator t) = v)
                            bod) in
    let hh = find (fun hh -> exists (fun (_,th) ->
                     concl th = list_mk_comb(hr,[hh;sv])) asl)
                  (mapfilter (fun (_,th) -> match concl th with
                     Comb(Comb(hr',hh),s) when hr' = hr && s = sv -> hh
                   | _ -> fail()) asl) in
    EXISTS_TAC hh)) THEN
  ASM_REWRITE_TAC[EVP_KEX_FRAME_REFL] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  ASM_REWRITE_TAC[];;

let s2n_tcss_final = s2n_tcss_final_with ALL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The call of the function that computes the secret: its outcome, and on    *)
(* success the cases of the length of the secret, with the block of the      *)
(* secret (if any) recorded in front of the live blocks of h with its bytes, *)
(* under a contents function ccs that is a variable for the snapshot.        *)
(* ------------------------------------------------------------------------- *)

let s2n_tcss_ecc_args asl mv hh cc =
  [`conn:int64`; `shared_secret:int64`; `blob:num`; `config:int64`;
   `override:int64`; `cpolicy:int64`; `prefs:int64`; `scurve:int64`;
   `spkey:int64`; `ccurve:int64`; `cpkey:int64`; `mode:int32`; `own:int64`;
   `peer:int64`; `read (memory :> bytes16 scurve) s`; `g:num`; `k:num`;
   `pp:byte list`; `fips:byte`; mv; hh; cc; `pc:num`; `read X30 s`;
   `read SP s`;
   `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
   `fm:int64`; `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`;
   `gkf:int64`; `fcf:int64`; `kcf:int64`; `eff:int64`; `cxf:int64`;
   `dif:int64`; `spf:int64`; `dvf:int64`; `cff:int64`; `ka:int64`; `kl:num`;
   `kv:num->int64->kex_obj option`; `ko:num->K`;
   `dh:num->num->byte list->byte list`; `tlsb:int64`; `ea:int64`; `el:num`;
   `ev:num`];;

let s2n_tcss_pq_args asl mv hh cc =
  let has t = exists (fun (_,th) -> concl th = t) asl in
  let nokss = has `kssd:int64 = word 0`
  and noksl = has `kem:int64 = word 0` in
  let rc = `read (memory :> bytes16 cpcurve) s`
  and rs = `read (memory :> bytes16 spcurve) s` in
  let md a b = mk_cond(`mode:int32 = word 1`,a,b) in
  [`conn:int64`; `shared_secret:int64`; `blob:num`; `scurve:int64`;
   `spkey:int64`; `kssd:int64`; `kssz:int32`;
   (if nokss then `read (memory :> bytelist(kssd,val(kssz:int32))) s`
    else `kss:byte list`);
   `kg:int64`; `kem:int64`; `curve:int64`; `kfirst:byte`;
   (if noksl then `read (memory :> bytes16(word_add kem (word 18))) s`
    else `ksl:int16`);
   `mode:int32`; `spcurve:int64`; `spk:int64`; `cpcurve:int64`; `cpk:int64`;
   rs; rc; `pcurve:int64`; `hown:int64`; `qcurve:int64`; `hpeer:int64`;
   md rc rs; md rs rc; `hg:num`; `hk:num`; `hpp:byte list`; `fips:byte`;
   mv; hh; cc; `pc:num`; `read X30 s`; `read SP s`;
   `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
   `fm:int64`; `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`;
   `gkf:int64`; `fcf:int64`; `kcf:int64`; `eff:int64`; `cxf:int64`;
   `dif:int64`; `spf:int64`; `dvf:int64`; `cff:int64`; `ka:int64`; `kl:num`;
   `kv:num->int64->kex_obj option`; `ko:num->K`;
   `dh:num->num->byte list->byte list`; `tlsb:int64`; `ea:int64`; `el:num`;
   `ev:num`];;

let s2n_tcss_ccs sec =
  vsubst [sec,`sec:byte list`]
   `\b:int64#num. if b = (p:int64,LENGTH(sec:byte list))
                  then num_of_bytelist sec else (cont:int64#num->num) b`;;

let s2n_tcss_secret_call cor args sec k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let s' = mk_var("s"^string_of_int k,`:armstate`) in
  let x0 = mk_comb(`read X0:armstate->int64`,s') in
  let lt = mk_eq(mk_comb(`LENGTH:byte list->num`,sec),`0`) in
  W(fun (asl,w) ->
    let hh,cc = s2n_tcss_snapshot asl in
    let mv = s2n_tcss_value asl
               `read (memory :> bytes(ka:int64,kl:num))` s in
    s2n_tcss_sub cor (args asl mv hh cc) k) THEN
  ASM_CASES_TAC (mk_eq(x0,`word 0:int64`)) THEN
  FIRST_X_ASSUM(fun c -> FIRST_X_ASSUM(fun th ->
    if is_cond(concl th) &&
       fst(dest_cond(concl th)) = mk_eq(x0,`word 0:int64`)
    then STRIP_ASSUME_TAC(REWRITE_RULE[c] th) THEN ASSUME_TAC c
    else NO_TAC)) THEN
  W(fun (asl,w) ->
    if not(exists (fun (_,th) -> concl th = mk_eq(x0,`word 0:int64`)) asl)
    then ALL_TAC else
    RULE_ASSUM_TAC(REWRITE_RULE[GEN_ALL(CONJUNCT2(SPEC_ALL DE_MORGAN_THM))])
    THEN
    REPEAT(FIRST_X_ASSUM(fun th -> match concl th with
        Comb(Comb(Const("/\\",_),Comb(Const("~",_),_)),_) ->
          STRIP_ASSUME_TAC th
      | _ -> NO_TAC)) THEN
    TRY s2n_tcss_contra_tac THEN
    ASM_CASES_TAC lt THEN
    FIRST_X_ASSUM(fun c -> FIRST_X_ASSUM(fun th ->
      if is_cond(concl th) && fst(dest_cond(concl th)) = lt
      then STRIP_ASSUME_TAC(REWRITE_RULE[c] th) THEN ASSUME_TAC c
      else NO_TAC)) THEN
    W(fun (asl,w) ->
      let hth = snd(find (fun (_,th) -> match concl th with
          Comb(Comb(Var("heap_repr",_),_),sv) -> sv = s'
        | _ -> false) asl) in
      let hh = rand(rator(concl hth)) in
      let lhh = snd(find (fun (_,th) -> match concl th with
          Comb(Comb(Const("=",_),Comb(Var("live",_),h')),_) -> h' = hh
        | _ -> false) asl) in
      let mth = s2n_tcss_model_th asl in
      if exists (fun (_,th) -> concl th = lt) asl then
        (* an empty secret: the blocks of h, under cont *)
        FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
          concl th = `p:int64 = word 0`)) THEN
        FIRST_X_ASSUM(fun th ->
          match concl th with
            Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
                 Comb(Comb(Const("read",_),_),sv)),_))),l)
              when sv = s' && l = `(live:H->(int64#num)list) h` ->
              ASSUME_TAC(REWRITE_RULE[SYM lhh] th)
          | _ -> NO_TAC) THEN
        ASSUME_TAC(CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ mth hth)))
        THEN S2N_TCSS_SNAPSHOT_TAC s'
      else
        (* the block of the secret in front of the blocks of h *)
        let fl = vsubst [s',`s:armstate`]
          `read (memory :> bytes8(word_add shared_secret (word 16)))
                (s:armstate)` in
        ABBREV_TAC(mk_eq(`ssfl:byte`,fl)) THEN
        FIRST_X_ASSUM(STRIP_ASSUME_TAC o
          REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o
          check (fun th -> match concl th with
            Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
              Comb(Comb(Const(":>",_),_),Comb(Const("bytelist",_),_))),_)),
              _) -> true
          | _ -> false)) THEN
        STRIP_ASSUME_TAC(MATCH_MP S2N_TCSS_LIVE_CONS
          (CONJ mth (CONJ hth lhh))) THEN
        ABBREV_TAC(mk_eq(`ccs:int64#num->num`,s2n_tcss_ccs sec)) THEN
        SUBGOAL_THEN
         (vsubst [s',`s:armstate`]
           `ALL (\b. read (memory :> bytes b) (s:armstate) =
                     (ccs:int64#num->num) b)
                (live(h:H))`) ASSUME_TAC THENL
         [EXPAND_TAC "ccs" THEN MATCH_MP_TAC S2N_TCSS_ALL_COND THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         (vsubst [s',`s:armstate`; hh,`hh:H`]
           `ALL (\b. read (memory :> bytes b) (s:armstate) =
                     (ccs:int64#num->num) b)
                (live(hh:H))`) ASSUME_TAC THENL
         [REWRITE_TAC[lhh; ALL] THEN CONJ_TAC THENL
           [EXPAND_TAC "ccs" THEN ASM_REWRITE_TAC[]; FIRST_ASSUM ACCEPT_TAC];
          ALL_TAC] THEN
        ASSUME_TAC(CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ mth hth)))
        THEN S2N_TCSS_SNAPSHOT_TAC s'));;

(* ------------------------------------------------------------------------- *)
(* The wipes. Before each call the facts of the heap are normalised to the   *)
(* list of live blocks (rewriting live hh with its equation), as the         *)
(* simulation rewrites the callee's instance with it.                        *)
(* ------------------------------------------------------------------------- *)

let s2n_tcss_norm_live hh =
  W(fun (asl,w) ->
    try
      let lth = snd(find (fun (_,th) -> match concl th with
          Comb(Comb(Const("=",_),Comb(Var("live",_),h')),_) -> h' = hh
        | _ -> false) asl) in
      RULE_ASSUM_TAC(fun th -> if concl th = concl lth then th
                               else REWRITE_RULE[lth] th)
    with Failure _ -> ALL_TAC);;

(* The blocks of the snapshot                                                *)

let s2n_tcss_snap_blocks asl =
  match concl(snd(find (is_alloc_snapshot o concl o snd) asl)) with
    Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),_),l),_),_) -> l
  | _ -> failwith "s2n_tcss_snap_blocks";;

let s2n_tcss_wak_args mv hh cc =
  [`conn:int64`; `spkey:int64`; `cpkey:int64`; `spk:int64`; `cpk:int64`;
   `b1:num`; `b2:num`; `b3:num`; `b4:num`; `b5:num`; `b6:num`; mv; hh; cc;
   `pc:num`; `read X30 s`; `read SP s`; `regions:(int64#num)list`;
   `align:num`; `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
   `tga:int64`; `msf:int64`; `pff:int64`; `ka:int64`; `kl:num`;
   `kv:num->int64->kex_obj option`; `ko:num->K`; `tlsb:int64`; `ea:int64`;
   `el:num`; `ev:num`];;

let s2n_tcss_pw_args hh cc =
  [`word_add conn (word 1544):int64`; `ad:int64`; `asz:int32`; `aal:int32`;
   `ag:byte`; `len:int32`; `es:int32`; hh; cc; `pc:num`; `read X30 s`;
   `read SP s`; `regions:(int64#num)list`; `align:num`;
   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
   `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
   `ev:num`];;

(* The live blocks of the snapshot at the state s, and its contents there  *)

let s2n_tcss_snap_facts s =
  S2N_TCSS_SNAPSHOT_UPDATE_TAC s THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_alloc_snapshot(concl th) && rand(concl th) = s));;

let s2n_tcss_wak k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  W(fun (asl,w) ->
    let hh,cc = s2n_tcss_snapshot asl in
    s2n_tcss_norm_live hh THEN
    s2n_tcss_snap_facts s THEN
    W(fun (asl,w) ->
      let mv = s2n_tcss_value asl
                 `read (memory :> bytes(ka:int64,kl:num))` s in
      let fr = snd(find (fun (_,th) -> match concl th with
          Comb(Comb(Comb(Comb(Comb(Const("evp_kex_frame",_),_),_),_),_),m')
            -> m' = mv
        | _ -> false) asl) in
      let fk = snd(find (fun (_,th) -> match concl th with
          Comb(Comb(Comb(Const("s2n_evp_keys_freeable",_),_),_),_) -> true
        | _ -> false) asl) in
      let lv = s2n_tcss_snap_blocks asl in
      let mono = mk_forall(`x:int64#num`,
        mk_imp(`MEM (x:int64#num) (live(h:H))`,
               mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                               `x:int64#num`),lv))) in
      ASSUME_TAC(MATCH_MP S2N_TCSS_KEYS_FREEABLE_FRAME (CONJ fr fk)) THEN
      SUBGOAL_THEN mono ASSUME_TAC THENL
       [REWRITE_TAC[MEM] THEN MESON_TAC[]; ALL_TAC] THEN
      W(fun (asl,w) ->
        let mth = snd(find (fun (_,th) -> concl th = mono) asl) in
        MAP_EVERY (fun (_,th) -> match concl th with
            Comb(Comb(Const("s2n_blob_freeable",_),
                      Comb(Var("live",_),Var("h",_))),_) ->
              ASSUME_TAC(MATCH_MP S2N_TCSS_FREEABLE_MONO (CONJ mth th))
          | _ -> ALL_TAC) asl) THEN
      FIRST_ASSUM(fun ath -> match concl ath with
          Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
               Comb(Comb(Const("read",_),_),sv)),_))),l)
            when sv = s && l = s2n_tcss_snap_blocks asl ->
            ASSUME_TAC(ISPEC `\(q:int64,n:num). ~MEM q
                         (MAP s2n_blobv_data [b1; b2; b3; b4; b5; b6])`
                        (MATCH_MP S2N_TCSS_ALL_FILTER ath))
        | _ -> NO_TAC) THEN
      S2N_TCSS_WINDOWED `sk + 144`
        (s2n_tcss_sub
          S2N_CONNECTION_WIPE_ALL_KEYSHARES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
          (s2n_tcss_wak_args mv hh cc)) k));;

(* The snapshot after s2n_psk_parameters_wipe_secrets, whose contents are   *)
(* those of the array's block wiped: the contents function as a variable     *)

let s2n_tcss_pw_resnap k =
  let sv = mk_var("s"^string_of_int k,`:armstate`) in
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
             Comb(Comb(Const("read",_),_),s)),r))),_) -> s = sv && is_cond r
      | _ -> false) asl) in
    let pr,l = dest_comb(concl th) in
    let pr = rand pr in
    let b,bod = dest_abs pr in
    let f = mk_abs(b,rand bod) in
    let g = vsubst [sv,`s:armstate`; l,`l:(int64#num)list`]
      `ALL (\b. read (memory :> bytes b) (s:armstate) =
                (cpw:int64#num->num) b) (l:(int64#num)list)` in
    ABBREV_TAC(mk_eq(`cpw:int64#num->num`,f)) THEN
    SUBGOAL_THEN g ASSUME_TAC THENL
     [EXPAND_TAC "cpw" THEN ACCEPT_TAC th; ALL_TAC] THEN
    S2N_TCSS_SNAPSHOT_TAC sv);;

let s2n_tcss_pw k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let lz = `len:int32 = word 0` in
  let pb = `s2n_pw_blobs ((cont:int64#num->num)(ad:int64,val(aal:int32)))
                         (val(es:int32))
                         (val(len:int32))` in
  W(fun (asl,w) ->
    let hh,cc = s2n_tcss_snapshot asl in
    s2n_tcss_norm_live hh THEN
    s2n_tcss_snap_facts s THEN
    ASM_CASES_TAC lz THENL
     [ALL_TAC;
      REPEAT(FIRST_X_ASSUM(fun th ->
        if is_imp(concl th) && lhand(concl th) = mk_neg lz
        then STRIP_ASSUME_TAC(MP th (ASSUME(mk_neg lz))) else NO_TAC))] THEN
    W(fun (asl,w) ->
      let lv = s2n_tcss_snap_blocks asl in
      let nz = exists (fun (_,th) -> concl th = mk_neg lz) asl in
      (* the blobs of the keys under the contents function of the snapshot *)
      (if cc = `cont:int64#num->num` then ALL_TAC else
       SUBGOAL_THEN
        `s2n_pw_blobs ((ccs:int64#num->num)(ad,val(aal:int32)))
                      (val(es:int32)) (val(len:int32)) =
         s2n_pw_blobs ((cont:int64#num->num)(ad:int64,val aal)) (val es)
                      (val len)`
        ASSUME_TAC THENL
        [EXPAND_TAC "ccs" THEN
         (if nz then
            REWRITE_TAC[PAIR_EQ] THEN
            SUBGOAL_THEN `~(ad:int64 = p)` (fun th -> REWRITE_TAC[th]) THEN
            DISCH_THEN SUBST_ALL_TAC THEN
            FIRST_X_ASSUM(MP_TAC o check (fun th -> aconv (concl th)
              `ALL (\(q:int64,m:num). ~(q = p))
                   ((live:H->(int64#num)list) h)`)) THEN
            REWRITE_TAC[GSYM ALL_MEM] THEN
            DISCH_THEN(MP_TAC o SPEC `(p:int64,val(aal:int32))`) THEN
            CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[]
          else ASM_REWRITE_TAC[VAL_WORD_0; s2n_pw_blobs]);
         ALL_TAC]) THEN
      (* the conditions on the array and the blobs in the live blocks *)
      (if not nz then ALL_TAC else
       let mono = mk_forall(`x:int64#num`,
         mk_imp(`MEM (x:int64#num) (live(h:H))`,
                mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                                `x:int64#num`),
                        rand lv))) in
       SUBGOAL_THEN mono ASSUME_TAC THENL
        [REWRITE_TAC[MEM] THEN MESON_TAC[]; ALL_TAC] THEN
       SUBGOAL_THEN
        (mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                         `(ad:int64,val(aal:int32))`),lv)) ASSUME_TAC THENL
        [REWRITE_TAC[MEM_FILTER; MEM] THEN
         CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[];
         ALL_TAC] THEN
       SUBGOAL_THEN (mk_comb(mk_comb(`ALL:(num->bool)->num list->bool`,
                     `\v. ~(s2n_blobv_data v = ad)`),pb)) ASSUME_TAC THENL
        [FIRST_ASSUM(MP_TAC o check (fun th -> match concl th with
           Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("/\\",_),_),_))),
                l) -> l = pb
         | _ -> false)) THEN
         MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[];
         ALL_TAC] THEN
       SUBGOAL_THEN (mk_comb(mk_comb(`ALL:(num->bool)->num list->bool`,
         `\v. s2n_blobv_data v = word 0 \/
              ~MEM (s2n_blobv_data v)
                   (MAP s2n_blobv_data [b1; b2; b3; b4; b5; b6])`),pb))
         ASSUME_TAC THENL
        [FIRST_ASSUM(MP_TAC o check (fun th -> match concl th with
           Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("/\\",_),_),_))),
                l) -> l = pb
         | _ -> false)) THEN
         MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[];
         ALL_TAC] THEN
       W(fun (asl,w) ->
         let mth = snd(find (fun (_,th) -> concl th = mono) asl) in
         let ath = snd(find (fun (_,th) -> match concl th with
             Comb(Comb(Const("ALL",_),Comb(Const("s2n_blob_freeable",_),
                  Comb(Var("live",_),Var("h",_)))),l) -> l = pb
           | _ -> false) asl) in
         let dth = snd(find (fun (_,th) -> match concl th with
             Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("\\/",_),_),_))),
                  l) -> l = pb
           | _ -> false) asl) in
         ASSUME_TAC(MATCH_MP S2N_TCSS_ALL_FREEABLE_FILTER
                      (CONJ mth (CONJ ath dth))))) THEN
      (* the contents of the blocks that the wipe keeps *)
      FIRST_ASSUM(fun ath -> match concl ath with
          Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
               Comb(Comb(Const("read",_),_),sv)),_))),l)
            when sv = s && l = s2n_tcss_snap_blocks asl ->
            ASSUME_TAC(ISPEC (vsubst [pb,`pb:num list`]
                         `\(q:int64,n:num). ~MEM q
                            (MAP s2n_blobv_data (pb:num list))`)
                        (MATCH_MP S2N_TCSS_ALL_FILTER ath))
        | _ -> NO_TAC) THEN
      (* with an empty list, the facts in the form of the instance *)
      (if nz then ALL_TAC else
       RULE_ASSUM_TAC(fun th ->
         if concl th = lz then th
         else REWRITE_RULE[ASSUME lz; VAL_WORD_0] th)) THEN
      S2N_TCSS_WINDOWED `sk + 176`
        (s2n_tcss_sub
          S2N_PSK_PARAMETERS_WIPE_SECRETS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
          (s2n_tcss_pw_args hh cc)) k THEN
      s2n_tcss_pw_resnap k));;

(* ------------------------------------------------------------------------- *)
(* Facts about the connection: its parameters apart from the owned regions, *)
(* and the PSK parameters not at NULL.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_TCSS_NZ2' = REWRITE_RULE[NONOVERLAPPING_CLAUSES] S2N_TCSS_NZ2;;

let s2n_tcss_contained n k =
  let gl = vsubst [mk_small_numeral n,`n:num`; mk_small_numeral k,`k:num`]
   `contained (word_add conn (word n):int64,k) (conn,s2n_connection_size)` in
  prove(gl,
    MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add c x) c:int64 = x`] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

let s2n_tcss_conn_facts =
  FIRST_ASSUM(fun th ->
    if concl th = `ALL (nonoverlapping (conn:int64,s2n_connection_size))
                       regions`
    then MAP_EVERY (fun (n,k) ->
           ASSUME_TAC(MATCH_MP (CONJUNCT2 S2N_TCSS_SUB_NONOV)
             (CONJ (s2n_tcss_contained n k) th)))
         [592,440; 1544,64]
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `nonoverlapping_modulo (2 EXP 64)
                     (val(conn:int64),s2n_connection_size) (0,1)`
    then ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV S2N_TCSS_ADDR_NORM_CONV)
           (MATCH_MP S2N_TCSS_NZ2'
             (CONJ th (EQT_ELIM(NUM_LT_CONV
               (mk_binop `(<):num->num->bool` `1544`
                  (mk_small_numeral(layout "s2n_connection_size"))))))))
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The final state of a success: the secret's blob and block, the wiped key  *)
(* shares and the blocks that the wipes keep.                                *)
(* ------------------------------------------------------------------------- *)

let s2n_tcss_state_of w =
  let r = find_term (fun t -> match t with
      Comb(Comb(Const("read",_),_),Var(n,ty)) -> ty = `:armstate`
    | _ -> false) w in
  rand r;;

let s2n_tcss_final_cons =
  let nmk = `~MEM (p:int64) (MAP s2n_blobv_data [b1:num; b2; b3; b4; b5; b6])`
  and pb = `s2n_pw_blobs ((cont:int64#num->num)(ad:int64,val(aal:int32)))
                         (val(es:int32)) (val(len:int32))`
  and lh = `(live:H->(int64#num)list) h`
  and nep = `ALL (\(q:int64,m:num). ~(q = p)) ((live:H->(int64#num)list) h)` in
  let nmp = mk_neg(mk_comb(mk_comb(`MEM:int64->int64 list->bool`,`p:int64`),
                    mk_comb(`MAP s2n_blobv_data`,pb)))
  and memad = mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                       `(ad:int64,val(aal:int32))`),lh) in
  SUBGOAL_THEN nmk ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_TCSS_NOT_MEM_DATA THEN EXISTS_TAC lh THEN
    ASM_REWRITE_TAC[ALL];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let nz = exists (fun (_,th) -> concl th = `~(len:int32 = word 0)`) asl in
    (if nz then
       SUBGOAL_THEN nmp ASSUME_TAC THENL
        [MATCH_MP_TAC S2N_TCSS_NOT_MEM_DATA THEN EXISTS_TAC lh THEN
         ASM_REWRITE_TAC[];
         ALL_TAC] THEN
       ASSUME_TAC(MATCH_MP S2N_TCSS_NE_OF_MEM
                    (CONJ (ASSUME nep) (ASSUME memad))) THEN
       REWRITE_TAC[MATCH_MP S2N_TCSS_FILTER_CONS (ASSUME nmk)] THEN
       REWRITE_TAC[MATCH_MP S2N_TCSS_FILTER_CONS (ASSUME nmp)] THEN
       REWRITE_TAC[ALL; PAIR_EQ; ASSUME `~(p:int64 = ad)`]
     else
       REWRITE_TAC[MATCH_MP S2N_TCSS_FILTER_CONS (ASSUME nmk)] THEN
       REWRITE_TAC[ALL; PAIR_EQ]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    W(fun (asl,w) ->
      let l' = rand(lhand w) in
      let ne = mk_comb(`ALL (\(q:int64,m:num). ~(q = p))`, l') in
      SUBGOAL_THEN ne ASSUME_TAC THENL
       [REPEAT(MATCH_MP_TAC S2N_TCSS_ALL_FILTER) THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      DISCH_THEN(fun th ->
        ASSUME_TAC(MATCH_MP
          (if nz then S2N_TCSS_ALL_CCS_PW else S2N_TCSS_ALL_CC0)
          (CONJ (ASSUME ne) th)))) THEN
    REPEAT CONJ_TAC THEN TRY(EXISTS_TAC `p:int64`) THEN
    ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES;
                    ARITH_RULE `4294967296 = 2 EXP 32`]);;

let s2n_tcss_succ_final =
  s2n_tcss_final THEN
  REWRITE_TAC[s2n_tcss_secret_gcc13_O2; s2n_tcss_wiped_gcc13_O2;
              s2n_tcss_kept_gcc13_O2; s2n_tcss_blob_gcc13_O2] THEN
  ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    let sv = s2n_tcss_state_of w in
    (* the frame of AWS-LC's objects *)
    let fr = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Comb(Comb(Comb(Const("evp_kex_frame",_),_),_),m),_),_)
          -> m = `m:num`
      | _ -> false) asl)
    and kf = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Comb(Comb(Comb(Const("s2n_evp_keys_frame",_),_),_),_),
             _),_) -> true
      | _ -> false) asl) in
    ASSUME_TAC(MATCH_MP S2N_TCSS_KEYS_FRAME_TRANS (CONJ fr kf)) THEN
    (* the contents at the end, with the live blocks of the wipes *)
    let cth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
             Comb(Comb(Const("read",_),_),s)),Comb(Var("cpw",_),_)))),_) ->
          s = sv
      | _ -> false) asl) in
    let lv = rand(concl cth) in
    let lpw = snd(find (fun (_,th) -> is_eq(concl th) &&
        lhs(concl th) = lv) asl) in
    MP_TAC(REWRITE_RULE[lpw] cth)) THEN
  EXPAND_TAC "cpw" THEN TRY(EXPAND_TAC "ccs") THEN
  REWRITE_TAC[S2N_TCSS_PW_WIPED_0; S2N_TCSS_PW_BLOBS_0; CONJUNCT1 MAP;
              CONJUNCT1 MEM; COND_ID; S2N_TCSS_FILTER_T] THEN
  W(fun (asl,w) ->
    if not(exists (fun (_,th) -> concl th = `~(p:int64 = word 0)`) asl)
    then (* no block of the secret *)
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      TRY(EXISTS_TAC `word 0:int64`) THEN
      ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES; READ_MEMORY_BYTES_TRIVIAL] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
        Comb(Comb(Const("=",_),Comb(Const("LENGTH",_),_)),z) -> z = `0`
      | _ -> false)) THEN
      REWRITE_TAC[LENGTH_EQ_NIL] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[num_of_bytelist; LENGTH; UNWIND_THM1; UNWIND_THM2] THEN
      CONV_TAC(DEPTH_CONV NUM_LT_CONV) THEN REWRITE_TAC[]
    else s2n_tcss_final_cons);;

let s2n_tcss_fin =
  W(fun (asl,w) ->
    let x0 = mk_comb(`read X0:armstate->int64`,rand w) in
    if exists (fun (_,th) -> concl th = mk_eq(x0,`word 0:int64`)) asl
    then s2n_tcss_succ_final else s2n_tcss_final);;

(* The KEM's secret at s0 (a hybrid group with kssd not NULL): its bytes and *)
(* its length, the block apart from what the code writes, and at the call   *)
(* of s2n_tls13_compute_pq_shared_secret its bytelist again                  *)

let s2n_tcss_kss_tac =
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o
    check (fun th -> concl th =
      `read (memory :> bytelist(kssd,val(kssz:int32))) s0 = kss`)) THEN
  W(fun (asl,w) ->
    let eth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("EX",_),_),_))),
             Comb(Var("live",_),Var("h",_))) -> true
      | _ -> false) asl) in
    let mth = snd(find (fun (_,th) ->
      concl th = `MEM (kssd:int64,val(kssz:int32)) (live(h:H))`) asl) in
    ASSUME_TAC(BETA_RULE(MP (SPEC `(kssd:int64,val(kssz:int32))`
      (REWRITE_RULE[GSYM ALL_MEM] eth)) mth))) THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
   `EX (contained (kssd:int64,val(kssz:int32))) (regions:(int64#num)list)`;;

let s2n_tcss_kss_call_tac k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  W(fun (asl,w) ->
    if not(exists (fun (_,th) -> concl th = `~(kssd:int64 = word 0)`) asl)
    then ALL_TAC else
    SUBGOAL_THEN (vsubst [s,`s:armstate`]
      `read (memory :> bytelist(kssd,val(kssz:int32))) (s:armstate) = kss`)
     ASSUME_TAC THENL
     [ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES]; ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The run, with the handlers of the calls.                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_tcss_ecc_sec = `(dh:num->num->byte list->byte list) g k pp`;;
let s2n_tcss_pq_sec =
  `s2n_pqss_secret_gcc13_O2
    (curve = word(pc + data_s2n_ecc_curve_none):int64)
    (bit 0 (kfirst:byte)) kss
    ((dh:num->num->byte list->byte list) hg hk hpp)`;;

let s2n_tcss_run = S2N_TCSS_RUN_UNTIL_TAC (s2n_tcss_ex,
   [layout "s2n_calculate_stacktrace", s2n_tcss_cs_call;
    layout "s2n_tls13_compute_ecc_shared_secret",
    S2N_TCSS_WINDOWED `sk + 304`
     (s2n_tcss_secret_call S2N_TCSS_ECC_COR s2n_tcss_ecc_args
                           s2n_tcss_ecc_sec);
    layout "s2n_tls13_compute_pq_shared_secret",
    (fun k -> s2n_tcss_kss_call_tac k THEN
              S2N_TCSS_WINDOWED `sk + 384`
               (s2n_tcss_secret_call S2N_TCSS_PQ_COR s2n_tcss_pq_args
                                     s2n_tcss_pq_sec) k);
    layout "s2n_connection_wipe_all_keyshares", s2n_tcss_wak;
    layout "s2n_psk_parameters_wipe_secrets", s2n_tcss_pw], []);;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_COMPUTE_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_COMPUTE_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  s2n_tcss_setup_tac THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [s2n_tcss_init THEN s2n_tcss_run THEN s2n_tcss_final;
    s2n_tcss_resolve `~(conn:int64 = word 0)` THEN s2n_tcss_conn_facts THEN
    s2n_tcss_split `kg:int64 = word 0` THENL
     [(* the ECDHE secret *)
      s2n_tcss_split `config:int64 = word 0` THENL
       [s2n_tcss_init THEN s2n_tcss_run THEN s2n_tcss_fin;
        s2n_tcss_resolve `~(config:int64 = word 0)` THEN
        s2n_tcss_split `override:int64 = word 0 /\ cpolicy:int64 = word 0`
        THENL
         [s2n_tcss_init THEN s2n_tcss_run THEN s2n_tcss_fin;
          s2n_tcss_resolve
           `~(override:int64 = word 0 /\ cpolicy:int64 = word 0)` THEN
          ABBREV_TAC `policy = if override:int64 = word 0 then cpolicy
                               else override` THEN
          s2n_tcss_init THEN s2n_tcss_run THEN s2n_tcss_fin]];
      (* the secret of the KEM group *)
      s2n_tcss_resolve `~(kg:int64 = word 0)` THEN
      (s2n_tcss_split `kem:int64 = word 0` THENL
        [ALL_TAC; s2n_tcss_resolve `~(kem:int64 = word 0)`]) THEN
      (s2n_tcss_split `kssd:int64 = word 0` THENL
        [s2n_tcss_init THEN s2n_tcss_run THEN s2n_tcss_fin;
         s2n_tcss_resolve `~(kssd:int64 = word 0)` THEN
         s2n_tcss_init THEN s2n_tcss_kss_tac THEN s2n_tcss_run THEN
         s2n_tcss_fin])]]);;
