(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_extract_handshake_secret_spec.ml: for each of *)
(* the two PRFs (a case split, so that the digest length is a numeral) and   *)
(* the two cases of the type of the extract secret, one simulation with the  *)
(* heap tactics of utils/alloc_call.ml (the stack region as the frame of 176 *)
(* bytes with the window of sk + 1696 bytes below it, the snapshot of the    *)
(* allocator, and the frame of the goal restarted at each call through the   *)
(* heap), as in s2n_tls13_compute_shared_secret_proof.ml, whose helpers are  *)
(* copied here with the prefix S2N_EHS_. The facts about the window are kept *)
(* aside while simulating and given to each call for its own window          *)
(* (WIN_TAC); the conditional facts of the precondition (about the           *)
(* structures that s2n_tls13_compute_shared_secret reads) are kept aside at  *)
(* the initial state and rebuilt at its call from the frame of the steps     *)
(* (SAVE, RECOVER); the keys of AWS-LC are carried across the digest calls   *)
(* by the decoders (KV). The outcomes of the calls are split where they are  *)
(* returned: s2n_derive_secret_without_context,                              *)
(* s2n_tls13_compute_shared_secret (success with an empty or a nonempty      *)
(* secret, whose block is put in front of the snapshot's blocks, or failure  *)
(* with the blob zero) and s2n_extract_secret; s2n_free_or_wipe frees the    *)
(* block of a nonempty secret. At the end the frames of AWS-LC's region are  *)
(* composed into s2n_ehs_frame_gcc13_O2.                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extract_handshake_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_EXTRACT_HANDSHAKE_SECRET_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_extract_handshake_secret"];;

(* ------------------------------------------------------------------------- *)
(* The facts about the window of the callees, kept aside while simulating    *)
(* (S2N_EHS_HIDE_TAC below) and given to each call (S2N_EHS_WIN_TAC).        *)
(* ------------------------------------------------------------------------- *)

let s2n_ehs_hidden = ref ([]:thm list);;

(* ------------------------------------------------------------------------- *)
(* The heap tactics of s2n_tls13_compute_shared_secret_proof.ml (copies).    *)
(* Writes into part of a live block that the snapshot does not record (as    *)
(* in s2n_tls13_compute_pq_shared_secret_proof.ml): the snapshot stays       *)
(* (S2N_EHS_SNAPSHOT_ASSIGNS_SUB, the version of ALLOC_SNAPSHOT_ASSIGNS of   *)
(* utils/alloc_call.ml for a range inside a live block b), and the range is  *)
(* inside the owned regions (S2N_EHS_EX_CONTAINED_SUB).                      *)
(* ------------------------------------------------------------------------- *)

let S2N_EHS_SNAPSHOT_ASSIGNS_SUB = prove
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

let S2N_EHS_EX_CONTAINED_SUB = prove
 (`!b a k (l:(int64#num)list).
     EX (contained b) l /\ contained (a,k) b ==> EX (contained (a,k)) l`,
  REWRITE_TAC[FORALL_PAIR_THM; GSYM EX_MEM] THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN MESON_TAC[CONTAINED_TRANS]);;

(* Linear arithmetic on the values of 32-bit and 64-bit words, with their    *)
(* bounds and the bounds among the assumptions                               *)

let S2N_EHS_VAL_ARITH_TAC =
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

let S2N_EHS_SUBCONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),k)),
           Comb(Comb(Const(",",_),q),n)) ->
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN
        (if a = q then
           REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES]
         else
           REWRITE_TAC[WORD_RULE `word_sub (word_add q x) q:int64 = x`]) THEN
        S2N_EHS_VAL_ARITH_TAC
    | _ -> failwith "S2N_EHS_SUBCONTAINED_TAC");;

(* The blocks b with EX (contained b) regions among the assumptions          *)

let s2n_ehs_ex_blocks asl =
  mapfilter (fun (_,th) -> match concl th with
      Comb(Comb(Const("EX",_),Comb(Const("contained",_),b)),
           Var("regions",_)) -> b
    | _ -> fail()) asl;;

(* ALLOC_SNAPSHOT_FRAME_TAC of utils/alloc_call.ml, with writes into parts   *)
(* of the candidate blocks as a third case                                   *)

let S2N_EHS_SNAPSHOT_FRAME_TAC =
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
                  (SPEC_ALL S2N_EHS_SNAPSHOT_ASSIGNS_SUB)) in
      let th' = REWRITE_RULE[IMP_CONJ]
                 (INST [regions,`regions:(int64#num)list`] th) in
      GENL [bv; av; kv]
       (REWRITE_RULE[IMP_IMP] (MP (MP th' model_th) blocks_th)) in
    let cands = s2n_ehs_ex_blocks asl in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let sub_side_tac =
      MATCH_MP_TAC sub_th THEN
      FIRST(map (fun b ->
        EXISTS_TAC b THEN REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[MEM] THEN NO_TAC;
          S2N_EHS_SUBCONTAINED_TAC;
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
      | _ -> failwith "S2N_EHS_SNAPSHOT_FRAME_TAC: unexpected frame" in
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

let S2N_EHS_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_EHS_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

(* The contents of the live blocks with a new block in front                 *)

let S2N_EHS_ALL_COND = prove
 (`!(f:int64#num->num) g p n v l.
     ALL (\(q,m). ~(q = p)) l /\ ALL (\b. f b = g b) l
     ==> ALL (\b. f b = (if b = (p,n) then v else g b)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* The state of the allocator and the contents function of the snapshot      *)

let s2n_ehs_snapshot asl =
  match concl(snd(find (is_alloc_snapshot o concl o snd) asl)) with
    Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),c),_) ->
      hh,c
  | _ -> failwith "s2n_ehs_snapshot";;

(* ------------------------------------------------------------------------- *)
(* The windows of the callees below the stack pointer, inside the window of  *)
(* sk + 1696 bytes of the stack region: the facts about them from those      *)
(* about that window.                                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_EHS_WINDOW_CONTAINED = prove
 (`!(sp:int64) sk c.
     c <= sk + 1696 /\ (sk + 1696) + 176 <= 2 EXP 64
     ==> contained (word_sub sp (word c),c)
                   (word_sub sp (word(sk + 1696)),sk + 1696)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word c)) (word_sub sp (word(sk + 1696))):int64 =
    word((sk + 1696) - c)`
   SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word c)) (word_sub sp (word d)):int64 =
      word_sub (word d) (word c)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `((sk + 1696) - c) MOD 2 EXP 64 = (sk + 1696) - c`
     SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]]);;

let S2N_EHS_SUB_NONOV = prove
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
(* windows of fixed size of the callees inside the stack region              *)

let S2N_EHS_WCONTAINED = prove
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

let S2N_EHS_WCONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),
                Comb(Comb(Const(",",_),
                          Comb(Comb(Const("word_sub",_),sp),
                               Comb(Const("word",_),c))),m)),
           Comb(Comb(Const(",",_),
                     Comb(Comb(Const("word_sub",_),sp'),
                          Comb(Const("word",_),d))),n)) when sp = sp' ->
        MATCH_MP_TAC S2N_EHS_WCONTAINED THEN
        REPEAT CONJ_TAC THEN
        (ARITH_TAC ORELSE
         (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            let c = concl th in
            (is_binary "<" c || is_binary "<=" c) &&
            type_of(lhand c) = `:num` &&
            not(can (find_term (fun t -> is_const t &&
                       mem (fst(dest_const t)) ["read"; "val"])) c)))) THEN
          ARITH_TAC))
    | _ -> failwith "S2N_EHS_WCONTAINED_TAC");;

let s2n_ehs_value asl c s =
  let l = mk_comb(c,s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = l) asl)));;

(* ------------------------------------------------------------------------- *)
(* The frame with stack regions at symbolic offsets (as in                   *)
(* s2n_ecc_evp_generate_ephemeral_key_proof.ml), in the tactics of           *)
(* utils/alloc_call.ml for the subsumption of frames (ALLOC_SUBSUMED_TAC,    *)
(* ALLOC_REBASE_TAC and ALLOC_FINAL_STATE_TAC, copied with that leaf).       *)
(* ------------------------------------------------------------------------- *)

let S2N_EHS_CONTAINED_TAC =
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
    | _ -> failwith "S2N_EHS_CONTAINED_TAC");;

let S2N_EHS_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_EHS_CONTAINED_TAC ORELSE
     S2N_EHS_WCONTAINED_TAC) in
  let sub_tac (asl,w as g) =
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     MATCH_MP_TAC S2N_EHS_EX_CONTAINED_SUB THEN
     FIRST(map (fun b ->
       EXISTS_TAC b THEN CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; S2N_EHS_SUBCONTAINED_TAC])
       (s2n_ehs_ex_blocks asl))) g in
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

let S2N_EHS_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_EHS_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_EHS_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_EHS_ALLOC_SUBSUMED_TAC idem_th) in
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

let S2N_EHS_ALLOC_FINAL_STATE_TAC sv =
  S2N_EHS_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_EHS_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_stuffer_alloc_proof.ml (copies of its helpers).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_EHS_FRAME_SPLIT_CONV =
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

let S2N_EHS_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_EHS_FRAME_SPLIT_CONV tm in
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

let S2N_EHS_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_EHS_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_EHS_FINAL_TAC sv =
  S2N_EHS_IDEMPOT_TAC THEN S2N_EHS_ALLOC_FINAL_STATE_TAC sv;;

let S2N_EHS_STACK_BOUND = prove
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

let S2N_EHS_STACK_NORM_CONV =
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

let S2N_EHS_SNAPSHOT_TAC sv =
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

let S2N_EHS_SUB_NONOV_MOD = prove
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

(* A goal about the window of a callee, from a fact about the stack region   *)
(* (or its part below the stack pointer) by containment                      *)

let S2N_EHS_WINDOW_CONTAINED2 = prove
 (`!(sp:int64) sk c.
     c <= sk + 1696 /\ (sk + 1696) + 176 <= 2 EXP 64
     ==> contained (word_sub sp (word c),c)
                   (word_sub sp (word(sk + 1696)),(sk + 1696) + 176)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word c)) (word_sub sp (word(sk + 1696))):int64 =
    word((sk + 1696) - c)`
   SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word c)) (word_sub sp (word d)):int64 =
      word_sub (word d) (word c)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `((sk + 1696) - c) MOD 2 EXP 64 = (sk + 1696) - c`
     SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]]);;

let S2N_EHS_WIN_GOAL_TAC =
  let win t = match t with
      Comb(Comb(Const(",",_),Comb(Const("val",_),
           Comb(Comb(Const("word_sub",_),Var("stackpointer",_)),
                Comb(Const("word",_),c)))),c') when c = c' -> c
    | _ -> failwith "win" in
  W(fun (asl,w) ->
    let x,y = match w with
        Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),x),y) -> x,y
      | _ -> failwith "S2N_EHS_WIN_GOAL_TAC" in
    let left,c = try true,win x with Failure _ -> false,win y in
    let bth = snd(find (fun (_,th) ->
      concl th = `(sk + 1696) + 176 <= 2 EXP 64`) asl) in
    let cle = ARITH_RULE(mk_binop `(<=):num->num->bool` c `sk + 1696`) in
    let cths = map (fun th -> MATCH_MP (SPECL [`stackpointer:int64`; `sk:num`;
                                                c] th) (CONJ cle bth))
                   [S2N_EHS_WINDOW_CONTAINED; S2N_EHS_WINDOW_CONTAINED2] in
    let m = (if left then CONJUNCT1 else CONJUNCT2) S2N_EHS_SUB_NONOV_MOD in
    FIRST(map (fun cth -> FIRST_ASSUM(fun th ->
      ACCEPT_TAC(MATCH_MP m (CONJ cth th)))) cths));;

let S2N_EHS_RESOLVE_TAC =
  W(fun (asl,w) ->
    let cs = map (concl o snd) asl in
    MAP_EVERY (fun th ->
      if is_imp(concl th) && mem (lhand(concl th)) cs
      then STRIP_ASSUME_TAC(MP th (ASSUME(lhand(concl th))))
      else ALL_TAC) !s2n_ehs_hidden) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && not(is_forall(concl th)) then
      FIRST_ASSUM(fun ath ->
        if concl ath = lhand(concl th) then STRIP_ASSUME_TAC(MP th ath)
        else NO_TAC)
    else NO_TAC));;

let rec S2N_EHS_SIDE_TAC g =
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
    S2N_EHS_WIN_GOAL_TAC ORELSE
    NONOVERLAPPING_TAC ORELSE
    (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
    (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
    FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN
                          NO_TAC) ORELSE
    W(fun (asl,w) ->
      if is_imp w
      then DISCH_TAC THEN S2N_EHS_RESOLVE_TAC THEN S2N_EHS_SIDE_TAC
      else NO_TAC) ORELSE
    FAIL_TAC "SIDE_TAC")) g;;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

(* Writes of no bytes, in the frames of callees for empty blobs              *)

let S2N_EHS_ASSIGNS_EMPTY = prove
 (`!a:int64. ASSIGNS (memory :> bytes(a,0)) = (=)`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ASSIGNS_THM] THEN
  REWRITE_TAC[WRITE_COMPONENT_COMPOSE; bytes] THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  MP_TAC(EXTENSIONALLY_VALID_COMPONENT_CONV
   `extensionally_valid_component (memory:(armstate,int64->byte)component)`)
  THEN REWRITE_TAC[EXTENSIONALLY_VALID_COMPONENT] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]));;
let S2N_EHS_MAYCHANGE_EMPTY = prove
 (`!a:int64 l. MAYCHANGE (CONS (memory :> bytes(a,0)) l) = MAYCHANGE l`,
  REWRITE_TAC[MAYCHANGE; S2N_EHS_ASSIGNS_EMPTY; SEQ_ID]);;

(* word_add (word_add x (word a)) (word b) as word_add x (word(a + b)),      *)
(* the form of the simulation (the callee's fields at offsets of a struct    *)
(* inside the connection)                                                    *)

let S2N_EHS_ADDR_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b. word_add (word_add x (word a)) (word b) =
                   word_add x (word(a + b))`,
    REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]) in
  TOP_DEPTH_CONV
   (REWR_CONV lemma THENC RAND_CONV(RAND_CONV(TRY_CONV NUM_ADD_CONV)));;

let S2N_EHS_SUB_TAC (execth,subth) =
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
    S2N_EHS_IDEMPOT_TAC THEN
    S2N_EHS_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; VAL_WORD_0;
                   S2N_EHS_MAYCHANGE_EMPTY; READ_MEMORY_BYTES_TRIVIAL;
                   fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_EHS_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_EHS_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC S2N_EHS_ADDR_NORM_CONV THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
      TRY(MATCH_MP_TAC S2N_EHS_ALL_COND THEN ASM_REWRITE_TAC[] THEN
          NO_TAC) THEN
      FAIL_TAC "SUB_TAC: precondition";
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_EHS_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_EHS_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* Val forms of the facts that pointers are not NULL, and the implications   *)
(* of a postcondition resolved by the facts (as in                           *)
(* s2n_ecc_evp_compute_shared_secret_proof.ml).                              *)
(* ------------------------------------------------------------------------- *)

let S2N_EHS_VALS_TAC =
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
(* The windows of the callees below the stack pointer, added just before a   *)
(* call and removed after it (every store checks the memory facts against    *)
(* all the separation facts): their facts from those (in the modular form of *)
(* NONOVERLAPPING_CLAUSES) of the window of sk + 1696 bytes.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_EHS_WINDOW_MOD_TAC c =
  W(fun (asl,w) ->
    let bth = snd(find (fun (_,th) ->
      concl th = `(sk + 1696) + 176 <= 2 EXP 64`) asl) in
    let cle = ARITH_RULE(mk_binop `(<=):num->num->bool` c `sk + 1696`) in
    let cth = MATCH_MP (SPECL [`stackpointer:int64`; `sk:num`; c]
                         S2N_EHS_WINDOW_CONTAINED) (CONJ cle bth) in
    let m1,m2 = CONJ_PAIR S2N_EHS_SUB_NONOV_MOD in
    let r2 = CONJUNCT2 S2N_EHS_SUB_NONOV in
    let reg = `(word_sub stackpointer (word(sk + 1696)):int64,sk + 1696)` in
    let vreg =
      `(val(word_sub stackpointer (word(sk + 1696)):int64),sk + 1696)` in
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

let S2N_EHS_UNWINDOW_TAC c =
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

let S2N_EHS_WINDOWED c tac k =
  if c = `sk + 1696` then tac k else
  S2N_EHS_WINDOW_MOD_TAC c THEN tac k THEN S2N_EHS_UNWINDOW_TAC c;;
let S2N_EHS_RUN_UNTIL_TAC =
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

let s2n_ehs_model_th asl =
  snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Comb(Comb(Comb(Comb(Const("allocator_model",_),_),
           _),_),_),_),_) -> true | _ -> false) asl);;

(* ------------------------------------------------------------------------- *)
(* Callee theorems specialized                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_EHS_SPEC_RULE ilist th =
  let vs = fst(strip_forall(concl th)) in
  let pick (v,t) = (t, find (fun x -> fst(dest_var x) = v) vs) in
  let theta = map pick ilist in
  let vs' = filter (fun x -> not(mem x (map snd theta))) vs in
  let th1 = INST theta (SPEC_ALL th) in
  let th2 = CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) th1 in
  let th3 = REWRITE_RULE[s2n_hmac_digest_sizes_gcc13_O2;
                         s2n_hash_digest_sizes_gcc13_O2] th2 in
  let th4 = CONV_RULE(ONCE_DEPTH_CONV EL_CONV THENC
                      DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_LT_CONV ORELSEC
                                 NUM_LE_CONV ORELSEC NUM_EQ_CONV) THENC
                      DEPTH_CONV WORD_RED_CONV) th3 in
  GENL vs' (REWRITE_RULE[WORD_ADD_0] th4);;

let S2N_EHS_BI_TH =
  S2N_EHS_SPEC_RULE ["size",`word 48:int32`]
    S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_EHS_WD_TH a =
  CONV_RULE(ONCE_DEPTH_CONV LENGTH_CONV THENC ONCE_DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[s2n_tls13_empty_digests_gcc13_O2; s2n_tls13_label_gcc13_O2]
     (S2N_EHS_SPEC_RULE
       ["ist",`word 1:int32`; "olen",`48`;
        "alg",mk_comb(`word:num->int32`,mk_small_numeral a)]
       S2N_DERIVE_SECRET_WITHOUT_CONTEXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT));;

let S2N_EHS_HDS_TH a =
  S2N_EHS_SPEC_RULE ["alg",mk_comb(`word:num->int32`,mk_small_numeral a)]
    S2N_HMAC_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_EHS_ES_TH a hl =
  let w32 n = mk_comb(`word:num->int32`,mk_small_numeral n) in
  S2N_EHS_SPEC_RULE ["alg",w32 a; "ssize",w32 hl; "psize",w32 hl]
    S2N_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* s2n_tls13_compute_shared_secret for a connection that is not NULL         *)

let S2N_EHS_TCSS_COR =
  REWRITE_RULE[WORD_ADD_0] (CONV_RULE(DEPTH_CONV NUM_ADD_CONV) (
  let th = S2N_TLS13_COMPUTE_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vs = fst(strip_forall(concl th)) in
  let a = `~(conn:int64 = word 0)` in
  GENL vs (REWRITE_RULE[IMP_IMP]
   (DISCH a (REWRITE_RULE[ASSUME a] (SPEC_ALL th))))));;

let s2n_ehs_vars1 =
  [`conn:int64`; `sec:int64`; `cs:int64`; `alg:int32`; `est:int32`;
   `sb:byte list`; `config:int64`;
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
   `ag:byte`; `len:int32`; `es:int32`; `ss:byte list`; `fips:byte`;
   `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
   `m:num`; `h:H`; `cont:int64#num->num`; `pc:num`;
   `returnaddress:int64`];;

let s2n_ehs_vars2 =
  [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
   `sk:num`; `tga:int64`; `nwf:int64`; `fcf:int64`; `dif:int64`;
   `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`;
   `cpf:int64`; `mmf:int64`; `msf:int64`; `gkf:int64`; `kff:int64`;
   `kcf:int64`; `eff:int64`; `cxf:int64`; `kdf:int64`; `spf:int64`;
   `dvf:int64`; `cff:int64`; `pff:int64`; `ka:int64`; `kl:num`;
   `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
   `kv:num->int64->kex_obj option`; `ko2:num->K`; `rest:num->K`;
   `dh:num->num->byte list->byte list`; `tlsb:int64`; `ea:int64`;
   `el:num`; `ev:num`];;

let s2n_ehs_setup_tac =
  MAP_EVERY X_GEN_TAC s2n_ehs_vars1 THEN
  WORD_FORALL_OFFSET_TAC 176 THEN
  MAP_EVERY X_GEN_TAC s2n_ehs_vars2 THEN
  REWRITE_TAC[ARITH_RULE `sk + 1872 = (sk + 1696) + 176`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS; WORD_ADD_0] THEN
  REWRITE_TAC[s2n_tls13_empty_digests_gcc13_O2; s2n_tls13_label_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(fun th ->
    let rec first k rest acc =
      if k = 0 then acc,rest else
      let c,rest' = CONJ_PAIR rest in first (k - 1) rest' (acc @ [c]) in
    let fs,rest = first 29 th [] in
    MAP_EVERY ASSUME_TAC fs THEN S2N_TLS_CONTRACTS_TAC (el 6 fs) THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 176):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sk + 1696) + 176 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_EHS_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ABBREV_TAC `policy = if override:int64 = word 0 then cpolicy else override`;;

let s2n_ehs_alg_tac =
  CONV_TAC(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV)) THEN
  REWRITE_TAC[s2n_hmac_digest_sizes_gcc13_O2] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_hmac_digest_sizes_gcc13_O2;
                              s2n_hash_digest_sizes_gcc13_O2]) THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV EL_CONV));;

let s2n_ehs_drop_tail_tac =
  let t = `word_sub (word_add stackpointer (word 176)) (word(sk + 1696)):int64`
  in REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        free_in t (concl th))));;

let s2n_ehs_is_regions_fact tm =
  match tm with
    Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),
         Var("regions",_)) -> true
  | _ -> false;;

let S2N_EHS_HIDE_TAC =
  let t = `word_sub stackpointer (word(sk + 1696)):int64` in
  let hide th =
    free_in t (concl th) && not(s2n_ehs_is_regions_fact(concl th)) in
  W(fun (asl,w) ->
    let hs = filter (fun (_,th) -> hide th) asl in
    s2n_ehs_hidden := map snd hs;
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check hide)));;

let S2N_EHS_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_EHS_SPNONZERO_TAC ks =
  MAP_EVERY (fun k ->
    SUBGOAL_THEN (mk_neg(mk_eq(mk_comb(mk_comb(
        `word_add:int64->int64->int64`,`stackpointer:int64`),
        mk_comb(`word:num->int64`,mk_small_numeral k)),`word 0:int64`)))
     ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_EHS_NONZERO THEN EXISTS_TAC `176` THEN
      CONJ_TAC THENL [NONOVERLAPPING_TAC; CONV_TAC NUM_REDUCE_CONV];
      ALL_TAC]) ks;;

let s2n_ehs_init =
  S2N_EHS_VALS_TAC THEN
  S2N_EHS_SPNONZERO_TAC [55; 56; 80; 104; 128] THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN
  S2N_EHS_SNAPSHOT_TAC `s0:armstate` THEN
  S2N_EHS_HIDE_TAC;;

let S2N_EHS_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

let S2N_EHS_WIN_FACTS c =
  let reg = `(word_sub stackpointer (word(sk + 1696)):int64,sk + 1696)` in
  let vreg =
    `(val(word_sub stackpointer (word(sk + 1696)):int64),sk + 1696)` in
  let win th = match concl th with
      Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),r),r') ->
        r = vreg || r' = vreg
    | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_) -> r = reg
    | _ -> false in
  let ths = filter win !s2n_ehs_hidden in
  if c = `sk + 1696` then ths else
  let bth = ASSUME `(sk + 1696) + 176 <= 2 EXP 64` in
  let cle = ARITH_RULE(mk_binop `(<=):num->num->bool` c `sk + 1696`) in
  let cth = MATCH_MP (SPECL [`stackpointer:int64`; `sk:num`; c]
                       S2N_EHS_WINDOW_CONTAINED) (CONJ cle bth) in
  let m1,m2 = CONJ_PAIR S2N_EHS_SUB_NONOV_MOD in
  let r2 = CONJUNCT2 S2N_EHS_SUB_NONOV in
  map (fun th ->
    match concl th with
      Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),r),_)
        when r = vreg -> MATCH_MP m1 (CONJ cth th)
    | Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),_),r)
        when r = vreg -> MATCH_MP m2 (CONJ cth th)
    | _ -> MATCH_MP r2 (CONJ cth th)) ths;;

let S2N_EHS_WIN_TAC c tac k =
  W(fun (asl,w) ->
    let cs = map (concl o snd) asl in
    let added = filter (fun th -> not(mem (concl th) cs))
                       (S2N_EHS_WIN_FACTS c) in
    let acs = map concl added in
    MAP_EVERY ASSUME_TAC added THEN
    tac k THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> mem (concl th) acs))));;

let s2n_ehs_lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC;;
let s2n_ehs_ex = S2N_EXTRACT_HANDSHAKE_SECRET_GCC13_O2_EXEC;;

let s2n_ehs_value asl c s =
  let l = mk_comb(c,s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = l) asl)));;

let S2N_EHS_AWS =
  [`tga:int64`; `nwf:int64`; `fcf:int64`; `dif:int64`; `mdf:int64`;
   `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`; `cpf:int64`;
   `mmf:int64`; `msf:int64`; `sk:num`; `ka:int64`; `kl:num`;
   `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`];;

let S2N_EHS_SPLIT_OUTCOME_TAC sv =
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o check (fun th ->
    is_disj(concl th) && vfree_in sv (concl th)));;

let s2n_ehs_bi k =
  S2N_EHS_WREG_TAC `read W2` `word 48:int32` THEN
  S2N_EHS_WIN_TAC `16`
   (S2N_SUBROUTINE_SIM_TAC (s2n_ehs_lth,s2n_ehs_ex,S2N_EHS_BI_TH)
     [`word_add stackpointer (word 56):int64`;
      `word_add stackpointer (word 128):int64`; `pc:num`;
      `read X30 s`; `stackpointer:int64`;
      `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]) k;;

let s2n_ehs_wd a k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let s' = mk_var("s"^string_of_int k,`:armstate`) in
  W(fun (asl,w) ->
    let est = s2n_ehs_value asl
      `read (memory :> bytes32(word_add conn (word 572)))` s in
    let mv = s2n_ehs_value asl `read (memory :> bytes(ka:int64,kl:num))` s in
    S2N_EHS_WREG_TAC `read W1` `word 1:int32` THEN
    S2N_EHS_WIN_TAC `sk + 1696`
     (S2N_SUBROUTINE_SIM_TAC (s2n_ehs_lth,s2n_ehs_ex,S2N_EHS_WD_TH a)
       ([`conn:int64`; `word_add stackpointer (word 56):int64`;
         `sec:int64`; `cs:int64`; est; `sb:byte list`;
         `word_add stackpointer (word 128):int64`; `word 48:int32`;
         `fips:byte`; `mds:num->int64`; `H:num->byte list->byte list`;
         `HL:num->num`; mv; `pc:num`; `read X30 s`; `stackpointer:int64`] @
        S2N_EHS_AWS)) k) THEN
  TRY(S2N_EHS_SPLIT_OUTCOME_TAC s');;

(* ------------------------------------------------------------------------- *)
(* Facts about the initial state that are conditional (an implication whose  *)
(* conclusion reads the state): the simulation drops them at the first step, *)
(* so they are kept aside (SAVE) and rebuilt for a later state from the      *)
(* frame of the steps since the initial state (RECOVER), each read by a      *)
(* frame invariant proved component by component (READ_FRAME_TAC), with the  *)
(* separation facts that the conditions give.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EHS_READ_FRAME_TAC =
  let leaf_tac (asl,w as g) =
    match rator(rator(rand(lhand(snd(strip_forall w))))) with
      Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
    | Comb(Const("ASSIGNS",_),d) ->
        (CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
         REWRITE_TAC[ASSIGNS_THM] THEN REPEAT GEN_TAC THEN
         DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
           (CHOOSE_THEN (SUBST1_TAC o SYM))) THEN
         MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
         ORTHOGONAL_COMPONENTS_TAC) g
    | _ -> failwith "S2N_EHS_READ_FRAME_TAC: unexpected frame" in
  let rec tac (asl,w as g) =
    match rator(rator(rand(lhand(snd(strip_forall w))))) with
      Comb(Comb(Const(",,",_),_),_) ->
        (MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) g
    | _ -> leaf_tac g in
  CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
    (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
  tac;;

let s2n_ehs_cond0 = ref ([]:thm list);;

let S2N_EHS_SAVE_TAC =
  W(fun (asl,w) ->
    let s0 = `s0:armstate` in
    s2n_ehs_cond0 := mapfilter (fun (_,th) ->
      if is_imp(concl th) && vfree_in s0 (concl th) then th else fail()) asl;
    ALL_TAC);;

let s2n_ehs_is_read_of s tm =
  is_eq tm &&
  (match lhand tm with
     Comb(Comb(Const("read",_),_),s') -> s' = s
   | _ -> false);;

let rec S2N_EHS_KEEP_RULE asl tr_th th =
  let s0 = rand(rator(concl tr_th)) and sn = rand(concl tr_th) in
  let tm = concl th in
  if is_imp tm then
    let c = lhand tm in
    let cth = ASSUME c in
    let res = mapfilter (fun th' ->
      if is_imp(concl th') && lhand(concl th') = c then MP th' cth
      else fail()) (map snd asl @ !s2n_ehs_hidden) in
    let rths = flat(map CONJUNCTS res) in
    let blks = mapfilter (fun th' ->
      match concl th' with
        Comb(Comb(Const("MEM",_),b),Comb(Var("live",_),_)) ->
          let eth = snd(find (fun (_,t) -> match concl t with
              Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("EX",_),_),_))),
                   l) -> l = rand(concl th')
            | _ -> false) asl) in
          BETA_RULE(MP (SPEC b (REWRITE_RULE[GSYM ALL_MEM] eth)) th')
      | _ -> fail()) rths in
    let bnons = flat(map (fun eth ->
      let regions = rand(concl eth) in
      mapfilter (fun t ->
        match concl t with
          Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),l)
            when l = regions ->
            REWRITE_RULE[NONOVERLAPPING_CLAUSES]
              (MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ eth t))
        | _ -> fail()) (map snd asl @ !s2n_ehs_hidden)) blks) in
    let asl' = map (fun t -> ("",t)) (rths @ blks @ bnons) @ asl in
    DISCH c (S2N_EHS_KEEP_RULE asl' tr_th (MP th cth))
  else if is_conj tm then
    CONJ (S2N_EHS_KEEP_RULE asl tr_th (CONJUNCT1 th))
         (S2N_EHS_KEEP_RULE asl tr_th (CONJUNCT2 th))
  else if s2n_ehs_is_read_of s0 tm &&
          (match lhand tm with
             Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
                  Comb(Const("bytelist",_),_))),_) -> true
           | _ -> false) then
    let th' = REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th in
    let l1,l2 = CONJ_PAIR th' in
    REWRITE_RULE[GSYM READ_BYTELIST_EQ_BYTES]
     (CONJ l1 (S2N_EHS_KEEP_RULE asl tr_th l2))
  else if s2n_ehs_is_read_of s0 tm then
    let c = rator(lhand tm) and v = rand tm in
    let s = `s:armstate` and s' = `s':armstate` in
    let p = mk_abs(s,mk_eq(mk_comb(c,s),v)) in
    let t = rator(rator(concl tr_th)) in
    let g = list_mk_forall([s;s'],
      mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(t,[s;s'])),mk_comb(p,s'))) in
    let lth = TAC_PROOF((asl,g),S2N_EHS_READ_FRAME_TAC) in
    let th0 = EQ_MP (SYM(BETA_CONV(mk_comb(p,s0)))) th in
    BETA_RULE(MP (SPECL [s0; sn] lth) (CONJ th0 tr_th))
  else th;;

let S2N_EHS_RECOVER_TAC sn =
  W(fun (asl,w) ->
    let s0 = `s0:armstate` in
    let tr_th = snd(find (is_frame_between s0 sn o snd) asl) in
    MAP_EVERY (fun th -> ASSUME_TAC(S2N_EHS_KEEP_RULE asl tr_th th))
              !s2n_ehs_cond0);;

(* kv and rest after digest calls; the freeable keys at the new contents     *)

let S2N_EHS_KV_FRAME = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) kv ko2 rest m p m1.
     s2n_ehs_decoders_gcc13_O2 mdr ko kv ko2 rest /\
     evp_md_ctx_frame mdr ko m p m1
     ==> kv m1 = kv m /\ rest m1 = rest m`,
  REWRITE_TAC[s2n_ehs_decoders_gcc13_O2; evp_md_ctx_frame] THEN
  MESON_TAC[]);;

let S2N_EHS_FREEABLE_EQ = prove
 (`!(kv:num->int64->kex_obj option) m m1 ks.
     kv m1 = kv m
     ==> (s2n_evp_keys_freeable kv m ks <=> s2n_evp_keys_freeable kv m1 ks)`,
  SIMP_TAC[s2n_evp_keys_freeable]);;

(* At the state s, with the contents m1 of AWS-LC's region after the digest  *)
(* calls: the facts about kv m restated for kv m1                            *)

let S2N_EHS_KV_TAC =
  W(fun (asl,w) ->
    let fr = snd(find (fun (_,th) -> match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;m;_;_]) -> m = `m:num`
      | _ -> false) asl) in
    let dth = snd(find (fun (_,th) -> match strip_comb(concl th) with
        (Const("s2n_ehs_decoders_gcc13_O2",_),_) -> true
      | _ -> false) asl) in
    let kth = CONJUNCT1(MATCH_MP S2N_EHS_KV_FRAME (CONJ dth fr)) in
    let kvm = rhs(concl kth) in
    RULE_ASSUM_TAC(fun th ->
      if free_in kvm (concl th) then REWRITE_RULE[SYM kth] th else th) THEN
    RULE_ASSUM_TAC(fun th ->
      match strip_comb(concl th) with
        (Const("s2n_evp_keys_freeable",_),[_;m;ks]) when m = `m:num` ->
          EQ_MP (SPEC ks (MATCH_MP S2N_EHS_FREEABLE_EQ kth)) th
      | _ -> th));;

(* The 24 zero bytes of the blob at sp + 80                                  *)

let S2N_EHS_ZERO24_TAC sv =
  SUBGOAL_THEN (vsubst [sv,`s:armstate`]
   `read (memory :> bytes(word_add stackpointer (word 80),24)) (s:armstate) =
    0`) ASSUME_TAC THENL
   [REWRITE_TAC[S2N_READ_BYTES24] THEN
    REWRITE_TAC[WORD_RULE
     `word_add (word_add (x:int64) (word 80)) (word 8) =
      word_add x (word 88) /\
      word_add (word_add (x:int64) (word 80)) (word 16) =
      word_add x (word 96)`]
    THEN ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC];;

let s2n_ehs_snapshot asl =
  match concl(snd(find (is_alloc_snapshot o concl o snd) asl)) with
    Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),c),_) ->
      hh,c
  | _ -> failwith "s2n_ehs_snapshot";;

let s2n_ehs_tcss_args mv hh cc =
  [`conn:int64`; `word_add stackpointer (word 80):int64`; `0`;
   `config:int64`; `override:int64`; `cpolicy:int64`; `prefs:int64`;
   `scurve:int64`; `spkey:int64`; `ccurve:int64`; `cpkey:int64`;
   `mode:int32`; `own:int64`; `peer:int64`; `iana:int16`; `g:num`;
   `k:num`; `pp:byte list`; `kssd:int64`; `kssz:int32`; `kss:byte list`;
   `kg:int64`; `kem:int64`; `curve:int64`; `kfirst:byte`; `ksl:int16`;
   `spcurve:int64`; `spk:int64`; `cpcurve:int64`; `cpk:int64`;
   `spiana:int16`; `cpiana:int16`; `pcurve:int64`; `hown:int64`;
   `qcurve:int64`; `hpeer:int64`; `piana:int16`; `qiana:int16`;
   `hg:num`; `hk:num`; `hpp:byte list`; `b1:num`; `b2:num`; `b3:num`;
   `b4:num`; `b5:num`; `b6:num`; `ad:int64`; `asz:int32`; `aal:int32`;
   `ag:byte`; `len:int32`; `es:int32`; `fips:byte`; mv; hh; cc; `pc:num`;
   `read X30 s`; `read SP s`; `regions:(int64#num)list`; `align:num`;
   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
   `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `gkf:int64`;
   `kff:int64`; `kcf:int64`; `eff:int64`; `cxf:int64`; `kdf:int64`;
   `spf:int64`; `dvf:int64`; `cff:int64`; `pff:int64`; `ka:int64`;
   `kl:num`; `kv:num->int64->kex_obj option`; `ko2:num->K`;
   `dh:num->num->byte list->byte list`; `tlsb:int64`; `ea:int64`;
   `el:num`; `ev:num`];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: parts of zero memory, the frames of AWS-LC's region, the block of *)
(* the shared secret in front of the live blocks.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EHS_BYTES_ZERO_SUB = prove
 (`!(a:int64) k i n (m:int64->byte).
     read (bytes(a,k)) m = 0 /\ i + n <= k
     ==> read (bytes(word_add a (word i),n)) m = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `k:num`; `i:num`; `m:int64->byte`]
                READ_BYTES_DIV) THEN
  MP_TAC(ISPECL [`word_add a (word i):int64`; `k - i:num`; `n:num`;
                 `m:int64->byte`] READ_BYTES_MOD) THEN
  SUBGOAL_THEN `MIN (k - i) n = n` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[DIV_0; MOD_0] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[MOD_0]);;

let S2N_EHS_ZERO24_FIELDS = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,24)) s = 0
     ==> read (memory :> bytes64 a) s = word 0 /\
         read (memory :> bytes32(word_add a (word 8))) s = word 0 /\
         read (memory :> bytes32(word_add a (word 12))) s = word 0 /\
         read (memory :> bytes8(word_add a (word 16))) s = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN DISCH_TAC THEN
  REWRITE_TAC[bytes64; bytes32; bytes8; READ_COMPONENT_COMPOSE; asword;
              through; read] THEN
  MAP_EVERY (fun (i,n) ->
    MP_TAC(SPECL [`a:int64`; `24`; mk_small_numeral i; mk_small_numeral n;
                  `read memory s`] S2N_EHS_BYTES_ZERO_SUB) THEN
    ASM_REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_TAC) [0,8; 8,4; 12,4; 16,1] THEN
  ASM_REWRITE_TAC[]);;

let S2N_EHS_FRAME_MD = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) kv ko2 rest m m'.
     s2n_ehs_decoders_gcc13_O2 mdr ko kv ko2 rest /\
     evp_md_ctx_frame mdr ko m (word 0) m'
     ==> s2n_ehs_frame_gcc13_O2 mdr kv rest m [] m'`,
  REWRITE_TAC[s2n_ehs_decoders_gcc13_O2; evp_md_ctx_frame;
              s2n_ehs_frame_gcc13_O2; MEM; ALL] THEN
  MESON_TAC[]);;

let S2N_EHS_FRAME_KEX0 = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) kv ko2 rest m m'.
     s2n_ehs_decoders_gcc13_O2 mdr ko kv ko2 rest /\
     evp_kex_frame kv ko2 m (word 0) m'
     ==> s2n_ehs_frame_gcc13_O2 mdr kv rest m [] m'`,
  REWRITE_TAC[s2n_ehs_decoders_gcc13_O2; evp_kex_frame;
              s2n_ehs_frame_gcc13_O2; MEM; ALL] THEN
  MESON_TAC[]);;

let S2N_EHS_FRAME_KEYS = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K) kv ko2 rest m ks m'.
     s2n_ehs_decoders_gcc13_O2 mdr ko kv ko2 rest /\
     s2n_evp_keys_frame kv ko2 m ks m'
     ==> s2n_ehs_frame_gcc13_O2 mdr kv rest m ks m'`,
  REWRITE_TAC[s2n_ehs_decoders_gcc13_O2; s2n_evp_keys_frame;
              s2n_ehs_frame_gcc13_O2] THEN
  MESON_TAC[]);;

let S2N_EHS_FRAME_TRANS = prove
 (`!(mdr:num->int64->num->byte list->bool) kv (rest:num->K) m ks m1 ks' m2.
     s2n_ehs_frame_gcc13_O2 mdr kv rest m ks m1 /\
     s2n_ehs_frame_gcc13_O2 mdr kv rest m1 ks' m2
     ==> s2n_ehs_frame_gcc13_O2 mdr kv rest m (APPEND ks ks') m2`,
  REWRITE_TAC[s2n_ehs_frame_gcc13_O2; MEM_APPEND; ALL_APPEND;
              GSYM ALL_MEM] THEN
  MESON_TAC[]);;

let S2N_EHS_LIVE_CONS = prove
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

let S2N_EHS_FILTER_CONS_SELF = prove
 (`!(p:int64) n l.
     ALL (\(q,m). ~(q = p)) l
     ==> FILTER (\(q,m). ~(q = p)) (CONS (p,n) l) = l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC FILTER_ALL THEN ASM_REWRITE_TAC[]);;

(* The outcome of s2n_tls13_compute_shared_secret at state s_k: split on     *)
(* the result                                                                *)

let S2N_EHS_X0_SPLIT_TAC k =
  let s' = mk_var("s"^string_of_int k,`:armstate`) in
  let x0eq = mk_eq(mk_comb(`read X0:armstate->int64`,s'),`word 0:int64`) in
  ASM_CASES_TAC x0eq THEN
  FIRST_X_ASSUM(fun c -> FIRST_X_ASSUM(fun th ->
    if is_cond(concl th) && fst(dest_cond(concl th)) = x0eq
    then STRIP_ASSUME_TAC(REWRITE_RULE[c] th) THEN ASSUME_TAC c
    else NO_TAC));;

(* A failure: the blob of the secret is zero (either form)                   *)

let S2N_EHS_ZBLOB_TAC k =
  let s' = mk_var("s"^string_of_int k,`:armstate`) in
  let z = vsubst [s',`s:armstate`]
    `read (memory :> bytes(word_add stackpointer (word 80),24)) (s:armstate) =
     0` in
  W(fun (asl,w) ->
    if exists (fun (_,th) -> concl th = z) asl then
      FIRST_ASSUM(STRIP_ASSUME_TAC o
                  CONV_RULE(TRY_CONV S2N_EHS_ADDR_NORM_CONV) o
                  MATCH_MP S2N_EHS_ZERO24_FIELDS o
                  check (fun th -> concl th = z))
    else RULE_ASSUM_TAC(CONV_RULE(TRY_CONV S2N_EHS_ADDR_NORM_CONV))) THEN
  W(fun (asl,w) ->
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Var("heap_repr",_),_),sv) -> sv = s'
      | _ -> false) asl) in
    let hh = rand(rator(concl hth)) in
    let lhh = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),Comb(Var("live",_),h')),_) -> h' = hh
      | _ -> false) asl) in
    FIRST_X_ASSUM(fun th ->
      match concl th with
        Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
             Comb(Comb(Const("read",_),_),sv)),_))),l)
          when sv = s' && l = rand(concl lhh) ->
          ASSUME_TAC(REWRITE_RULE[SYM lhh] th)
      | _ -> NO_TAC) THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE
                (CONJ (s2n_ehs_model_th asl) hth))) THEN
    S2N_EHS_SNAPSHOT_TAC s');;

(* A success: the wiped key shares and the blob of the secret as facts, and  *)
(* the snapshot with the block of the secret (if any) in front of the kept   *)
(* blocks, under the contents function ccs (cw for the kept blocks)          *)

let S2N_EHS_SECRET_TAC k =
  let s' = mk_var("s"^string_of_int k,`:armstate`) in
  let lt = `LENGTH(ss:byte list) = 0` in
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_tcss_wiped_gcc13_O2;
                              s2n_tcss_blob_gcc13_O2]) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && vfree_in s' (concl th)
    then STRIP_ASSUME_TAC th else NO_TAC)) THEN
  RULE_ASSUM_TAC(CONV_RULE(TRY_CONV(DEPTH_CONV NUM_ADD_CONV) THENC
                           TRY_CONV S2N_EHS_ADDR_NORM_CONV)) THEN
  (* the contents of the kept blocks as cw *)
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
             Comb(Comb(Const("read",_),_),s)),r))),_) -> s = s' && is_cond r
      | _ -> false) asl) in
    let pr,l = dest_comb(concl th) in
    let pr = rand pr in
    let b,bod = dest_abs pr in
    let f = mk_abs(b,rand bod) in
    let g = vsubst [s',`s:armstate`; l,`l:(int64#num)list`]
      `ALL (\b. read (memory :> bytes b) (s:armstate) =
                (cw:int64#num->num) b) (l:(int64#num)list)` in
    ABBREV_TAC(mk_eq(`cw:int64#num->num`,f)) THEN
    SUBGOAL_THEN g ASSUME_TAC THENL
     [EXPAND_TAC "cw" THEN ACCEPT_TAC th; ALL_TAC]) THEN
  ASM_CASES_TAC lt THEN
  W(fun (asl,w) ->
    let c = snd(find (fun (_,th) -> concl th = lt || concl th = mk_neg lt)
                     asl) in
    REPEAT(FIRST_X_ASSUM(fun th ->
      if free_in lt (concl th) && not(concl th = lt) &&
         not(concl th = mk_neg lt)
      then STRIP_ASSUME_TAC(REWRITE_RULE[c] th) else NO_TAC))) THEN
  W(fun (asl,w) ->
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Var("heap_repr",_),_),sv) -> sv = s'
      | _ -> false) asl) in
    let hh = rand(rator(concl hth)) in
    let lhh = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),Comb(Var("live",_),h')),_) -> h' = hh
      | _ -> false) asl) in
    let mth = s2n_ehs_model_th asl in
    if exists (fun (_,th) -> concl th = lt) asl then
      (* an empty secret: the kept blocks, under cw *)
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        concl th = `p:int64 = word 0`)) THEN
      FIRST_X_ASSUM(fun th ->
        match concl th with
          Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
               Comb(Comb(Const("read",_),_),sv)),Comb(Var("cw",_),_)))),_)
            when sv = s' ->
            ASSUME_TAC(REWRITE_RULE[SYM lhh] th)
        | _ -> NO_TAC) THEN
      ASSUME_TAC(CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ mth hth)))
      THEN S2N_EHS_SNAPSHOT_TAC s'
    else
      (* the block of the secret in front of the kept blocks *)
      let fl = vsubst [s',`s:armstate`]
        `read (memory :> bytes8(word_add stackpointer (word 96)))
              (s:armstate)` in
      ABBREV_TAC(mk_eq(`ssfl:byte`,fl)) THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o
        REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o
        check (fun th -> match concl th with
          Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
            Comb(Comb(Const(":>",_),_),Comb(Const("bytelist",_),
              Comb(Comb(Const(",",_),Var("p",_)),_)))),_)),_) -> true
        | _ -> false)) THEN
      STRIP_ASSUME_TAC(MATCH_MP S2N_EHS_LIVE_CONS
        (CONJ mth (CONJ hth lhh))) THEN
      ABBREV_TAC `ccs = \b:int64#num. if b = (p:int64,LENGTH(ss:byte list))
                         then num_of_bytelist ss else (cw:int64#num->num) b`
      THEN
      SUBGOAL_THEN
       (vsubst [s',`s:armstate`; hh,`hh:H`]
         `ALL (\b. read (memory :> bytes b) (s:armstate) =
                   (ccs:int64#num->num) b)
              (live(hh:H))`) ASSUME_TAC THENL
       [REWRITE_TAC[lhh; ALL] THEN CONJ_TAC THENL
         [EXPAND_TAC "ccs" THEN ASM_REWRITE_TAC[];
          EXPAND_TAC "ccs" THEN MATCH_MP_TAC S2N_EHS_ALL_COND THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      ASSUME_TAC(CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ mth hth)))
      THEN S2N_EHS_SNAPSHOT_TAC s');;

let S2N_EHS_BYTELIST_0 = prove
 (`!(a:int64) s. read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH; num_of_bytelist;
              READ_MEMORY_BYTES_TRIVIAL]);;

let S2N_EHS_LIVE_FREE = prove
 (`!regions align heap_repr live alloc free (h:H) s p n.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h)
     ==> live(free h p) = FILTER (\(q,n). ~(q = p)) (live h)`,
  REWRITE_TAC[allocator_model] THEN MESON_TAC[]);;

let S2N_EHS_ALL_FILTER = prove
 (`!(P:A->bool) Q l. ALL P l ==> ALL P (FILTER Q l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; FILTER] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[ALL]);;

let s2n_ehs_hds a k =
  S2N_EHS_WREG_TAC `read W0` (mk_comb(`word:num->int32`,mk_small_numeral a))
  THEN
  S2N_EHS_WIN_TAC `32`
   (S2N_SUBROUTINE_SIM_TAC (s2n_ehs_lth,s2n_ehs_ex,S2N_EHS_HDS_TH a)
     [`read X1 s`; `pc:num`; `read X30 s`; `stackpointer:int64`;
      `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]) k;;

(* The secret's bytes for s2n_extract_secret, at the state s of the call     *)

let S2N_EHS_KB_TAC sv =
  W(fun (asl,w) ->
    if exists (fun (_,th) -> concl th = `ss:byte list = []`) asl ||
       not(exists (fun (_,th) -> concl th = `~(LENGTH(ss:byte list) = 0)`)
                  asl)
    then
      SUBGOAL_THEN (vsubst [sv,`s:armstate`]
        `read (memory :> bytelist(word 0,val(word 0:int32))) (s:armstate) =
         []`) ASSUME_TAC THENL
       [REWRITE_TAC[VAL_WORD_0; S2N_EHS_BYTELIST_0]; ALL_TAC]
    else
      S2N_EHS_SNAPSHOT_UPDATE_TAC sv THEN
      SUBGOAL_THEN `val(word(LENGTH(ss:byte list)):int32) = LENGTH ss`
       ASSUME_TAC THENL
       [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(word(LENGTH(ss:byte list)):int32 = word 0)`
       ASSUME_TAC THENL
       [REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN (vsubst [sv,`s:armstate`]
        `read (memory :> bytelist(p,LENGTH(ss:byte list)))
              (s:armstate) = ss`) ASSUME_TAC THENL
       [ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
          Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
               Comb(Comb(Const("read",_),_),s)),_))),_) -> s = sv
        | _ -> false)) THEN
        FIRST_ASSUM(fun th -> match concl th with
            Comb(Comb(Const("=",_),Comb(Var("live",_),_)),
                 Comb(Comb(Const("CONS",_),_),_)) -> REWRITE_TAC[th]
          | _ -> NO_TAC) THEN
        REWRITE_TAC[ALL] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        EXPAND_TAC "ccs" THEN REWRITE_TAC[];
        ALL_TAC] THEN
      ALLOC_BLOCK_NONOVERLAPPING_TAC
       `EX (contained (p:int64,LENGTH(ss:byte list)))
           (regions:(int64#num)list)` THEN
      RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_alloc_snapshot(concl th) && rand(concl th) = sv)));;

let S2N_EHS_NONOV_EMPTY = prove
 (`(!(b:int64) n. nonoverlapping (word 0:int64,0) (b,n) <=> T) /\
   (!(b:int64) n. nonoverlapping (b,n) (word 0:int64,0) <=> T)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN REWRITE_TAC[]);;

let S2N_EHS_ES0_TH a hl =
  let w32 n = mk_comb(`word:num->int32`,mk_small_numeral n) in
  REWRITE_RULE[VAL_WORD_0; S2N_EHS_NONOV_EMPTY; S2N_EHS_BYTELIST_0; ALL]
   (S2N_EHS_SPEC_RULE ["alg",w32 a; "ssize",w32 hl; "psize",w32 hl;
                       "kdata",`word 0:int64`; "ksize",`word 0:int32`;
                       "kb",`[]:byte list`]
     S2N_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let s2n_ehs_es a hl k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let s' = mk_var("s"^string_of_int k,`:armstate`) in
  let g = mk_comb(mk_comb(`s2n_hmac_hash_gcc13_O2`,
                          `H:num->byte list->byte list`),
                  mk_small_numeral a)
  and bb = mk_comb(`s2n_hmac_block_gcc13_O2`,mk_small_numeral a) in
  let derived = list_mk_comb(`tls_derive_secret`,
             [g; bb; mk_small_numeral hl; `sb:byte list`;
              `tls_ascii "derived"`; `[]:(byte list)list`]) in
  W(fun (asl,w) ->
    let mv = s2n_ehs_value asl `read (memory :> bytes(ka:int64,kl:num))` s in
    let kd = s2n_ehs_value asl
      `read (memory :> bytes64(word_add stackpointer (word 80)))` s in
    let ksz = s2n_ehs_value asl
      `read (memory :> bytes32(word_add stackpointer (word 88)))` s in
    let empty = (ksz = `word 0:int32`) in
    let th = if empty then S2N_EHS_ES0_TH a hl else S2N_EHS_ES_TH a hl in
    let kargs = if empty then [] else [kd; ksz; `ss:byte list`] in
    S2N_EHS_WREG_TAC `read W0`
      (mk_comb(`word:num->int32`,mk_small_numeral a)) THEN
    (if empty then ALL_TAC else S2N_EHS_KB_TAC s) THEN
    S2N_EHS_WIN_TAC `sk + 848`
     (S2N_SUBROUTINE_SIM_TAC (s2n_ehs_lth,s2n_ehs_ex,th)
       ([`word_add stackpointer (word 56):int64`;
         `word_add stackpointer (word 80):int64`;
         `word_add stackpointer (word 104):int64`;
         `word_add stackpointer (word 128):int64`; derived] @ kargs @
        [`word_add conn (word 184):int64`; `fips:byte`; `mds:num->int64`;
         `H:num->byte list->byte list`; `HL:num->num`; mv; `pc:num`;
         `read X30 s`; `stackpointer:int64`] @ S2N_EHS_AWS)) k) THEN
  TRY(S2N_EHS_SPLIT_OUTCOME_TAC s');;

let s2n_ehs_norm_live hh =
  W(fun (asl,w) ->
    try
      let lth = snd(find (fun (_,th) -> match concl th with
          Comb(Comb(Const("=",_),Comb(Var("live",_),h')),_) -> h' = hh
        | _ -> false) asl) in
      RULE_ASSUM_TAC(fun th -> if concl th = concl lth then th
                               else REWRITE_RULE[lth] th)
    with Failure _ -> ALL_TAC);;

let s2n_ehs_fow_args b data size alc g hh cc hnew =
  [b; data; size; alc; g; hh; cc; hnew; `pc:num`; `read X30 s`; `read SP s`;
   `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
   `free:H->int64->H`; `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let s2n_ehs_fow k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let b = `word_add stackpointer (word 80):int64` in
  W(fun (asl,w) ->
    let hh,cc = s2n_ehs_snapshot asl in
    let data = s2n_ehs_value asl
      `read (memory :> bytes64(word_add stackpointer (word 80)))` s in
    let size = s2n_ehs_value asl
      `read (memory :> bytes32(word_add stackpointer (word 88)))` s in
    let alc = s2n_ehs_value asl
      `read (memory :> bytes32(word_add stackpointer (word 92)))` s in
    let gr = mk_comb(`read (memory :> bytes8(word_add stackpointer
                                                    (word 96)))`,s) in
    let g = try s2n_ehs_value asl (rator gr) s with Failure _ -> gr in
    let freed = not(alc = `word 0:int32`) in
    let hnew = if freed then list_mk_comb(`free:H->int64->H`,[hh;data])
             else hh in
    (if not freed then ALL_TAC else
     S2N_EHS_SNAPSHOT_UPDATE_TAC s THEN
     W(fun (asl,w) ->
       let mth = s2n_ehs_model_th asl in
       let hth = snd(find (fun (_,th) -> match concl th with
           Comb(Comb(Var("heap_repr",_),hh'),sv) -> sv = s && hh' = hh
         | _ -> false) asl) in
       let lhh = snd(find (fun (_,th) -> match concl th with
           Comb(Comb(Const("=",_),Comb(Var("live",_),h')),
                Comb(Comb(Const("CONS",_),_),_)) -> h' = hh
         | _ -> false) asl) in
       let n = rand(rand(rator(rand(concl lhh)))) in
       let memth =
         prove(mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                                         mk_pair(data,n)),
                                 rand(concl lhh)),
                         REWRITE_TAC[MEM]) in
       let fth = MATCH_MP S2N_EHS_LIVE_FREE
                   (CONJ mth (CONJ hth (REWRITE_RULE[SYM lhh] memth))) in
       let ath = snd(find (fun (_,th) -> match concl th with
           Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
                Comb(Comb(Const("read",_),_),sv)),_))),l) ->
             sv = s && l = mk_comb(`live:H->(int64#num)list`,hh)
         | _ -> false) asl) in
       let qpred = rand(rator(rand(concl fth))) in
       let fath = SPEC qpred (MATCH_MP S2N_EHS_ALL_FILTER ath) in
       ASSUME_TAC(REWRITE_RULE[SYM fth] fath)) THEN
     FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
       is_alloc_snapshot(concl th) && rand(concl th) = s))) THEN
    s2n_ehs_norm_live hh THEN
    S2N_EHS_WIN_TAC `sk + 80`
     (S2N_EHS_SUB_TAC
       (s2n_ehs_ex,S2N_FREE_OR_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
       (s2n_ehs_fow_args b data size alc g hh cc hnew)) k);;

(* ------------------------------------------------------------------------- *)
(* The postcondition at the final state: the frames of AWS-LC's region       *)
(* composed into s2n_ehs_frame_gcc13_O2 from m, the contents of the region   *)
(* and the state of the allocator as the witnesses, and the facts.           *)
(* ------------------------------------------------------------------------- *)

let S2N_EHS_FRAMES_TAC =
  W(fun (asl,w) ->
    let dth = snd(find (fun (_,th) -> match strip_comb(concl th) with
        (Const("s2n_ehs_decoders_gcc13_O2",_),_) -> true
      | _ -> false) asl) in
    let conv th =
      match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;_;p;_]) when p = `word 0:int64` ->
          MATCH_MP S2N_EHS_FRAME_MD (CONJ dth th)
      | (Const("evp_kex_frame",_),[_;_;_;p;_]) when p = `word 0:int64` ->
          MATCH_MP S2N_EHS_FRAME_KEX0 (CONJ dth th)
      | (Const("s2n_evp_keys_frame",_),_) ->
          MATCH_MP S2N_EHS_FRAME_KEYS (CONJ dth th)
      | _ -> failwith "conv" in
    let fs = mapfilter (conv o snd) asl in
    let src th = match strip_comb(concl th) with
        (_,[_;_;_;m;_;_]) -> m | _ -> failwith "src"
    and dst th = rand(concl th) in
    let rec chain th =
      match filter (fun th' -> src th' = dst th) fs with
        th'::_ -> chain(REWRITE_RULE[APPEND; APPEND_NIL]
                         (MATCH_MP S2N_EHS_FRAME_TRANS (CONJ th th')))
      | [] -> th in
    let starts = filter (fun th -> src th = `m:num`) fs in
    if starts = [] then ALL_TAC else ASSUME_TAC(chain(hd starts)));;

let S2N_EHS_POST_TAC =
  S2N_EHS_FRAMES_TAC THEN
  W(fun (asl,w) ->
    let sv = rand(lhand(fst(dest_conj w))) in
    let mv = s2n_ehs_value asl `read (memory :> bytes(ka:int64,kl:num))` sv in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Var("heap_repr",_),_),s) -> s = sv
      | _ -> false) asl) in
    let hv = rand(rator(concl hth)) in
    REWRITE_TAC[s2n_tcss_wiped_gcc13_O2] THEN
    ASM_REWRITE_TAC[] THEN
    TRY(EXISTS_TAC mv) THEN TRY(EXISTS_TAC hv) THEN
    ASM_REWRITE_TAC[] THEN
    TRY(EXPAND_TAC "cw") THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ASM_REWRITE_TAC[]);;

let S2N_EHS_ALL_CC0 = prove
 (`!(f:int64#num->num) p n x c l.
     ALL (\(q,m). ~(q = p)) l /\
     ALL (\b. f b = (if b = (p,n) then x else c b)) l
     ==> ALL (\b. f b = c b) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p1:int64`; `p2:num`]) THEN
  ASM_SIMP_TAC[]);;

(* The shared secret ss of X25519 (kg NULL and the group g = 948) is not all *)
(* zero: s2n_tls13_compute_shared_secret states it for dh g k pp, which is   *)
(* ss for an ECDHE group (X25519_SS, used after a successful call)           *)

let S2N_EHS_X25519_SS = prove
 (`!e a h ss (g:num).
     s2n_tcss_secret_gcc13_O2 e a h = ss /\
     (e /\ g = 948 ==> ~ALL (\b:byte. b = word 0) a)
     ==> (e /\ g = 948 ==> ~ALL (\b:byte. b = word 0) ss)`,
  REWRITE_TAC[s2n_tcss_secret_gcc13_O2] THEN MESON_TAC[]);;

let S2N_EHS_X25519_TAC =
  W(fun (asl,w) ->
    let is_sec t = match strip_comb t with
        Const("s2n_tcss_secret_gcc13_O2",_),_ -> true
      | _ -> false in
    let eth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),l),Var("ss",_)) -> is_sec l
      | _ -> false) asl) in
    let a = rand(rator(lhs(concl eth))) in
    let ith = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("==>",_),_),
             Comb(Const("~",_),Comb(Comb(Const("ALL",_),_),r))) -> r = a
      | _ -> false) asl) in
    ASSUME_TAC(MATCH_MP S2N_EHS_X25519_SS (CONJ eth ith)));;

(* The call of s2n_tls13_compute_shared_secret: the conditional facts of     *)
(* the initial state rebuilt, the keys at the current contents of AWS-LC's   *)
(* region, the zero blob, the call, and its outcome                          *)

let s2n_ehs_tcss_call k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  W(fun (asl,w) ->
    let hh,cc = s2n_ehs_snapshot asl in
    let mv = s2n_ehs_value asl `read (memory :> bytes(ka:int64,kl:num))` s in
    S2N_EHS_WIN_TAC `sk + 416`
     (S2N_EHS_SUB_TAC (s2n_ehs_ex,S2N_EHS_TCSS_COR)
       (s2n_ehs_tcss_args mv hh cc)) k);;

let s2n_ehs_tcss k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  S2N_EHS_RECOVER_TAC s THEN S2N_EHS_KV_TAC THEN S2N_EHS_ZERO24_TAC s THEN
  s2n_ehs_tcss_call k THEN
  S2N_EHS_X0_SPLIT_TAC k THEN
  W(fun (asl,w) ->
    let s' = mk_var("s"^string_of_int k,`:armstate`) in
    let x0eq = mk_eq(mk_comb(`read X0:armstate->int64`,s'),`word 0:int64`) in
    if exists (fun (_,th) -> concl th = x0eq) asl then
      S2N_EHS_X25519_TAC THEN S2N_EHS_SECRET_TAC k THEN
      TRY(FIRST_ASSUM(fun th ->
            if concl th = `LENGTH(ss:byte list) = 0`
            then SUBST_ALL_TAC(REWRITE_RULE[LENGTH_EQ_NIL] th)
            else NO_TAC) THEN
          RULE_ASSUM_TAC(REWRITE_RULE[LENGTH]))
    else S2N_EHS_ZBLOB_TAC k);;

let S2N_EHS_RUN_TAC a hl =
  S2N_EHS_RUN_UNTIL_TAC (s2n_ehs_ex,
   [layout "s2n_blob_init", s2n_ehs_bi;
    layout "s2n_derive_secret_without_context", s2n_ehs_wd a;
    layout "s2n_tls13_compute_shared_secret", s2n_ehs_tcss;
    layout "s2n_hmac_digest_size_fn", s2n_ehs_hds a;
    layout "s2n_extract_secret", s2n_ehs_es a hl;
    layout "s2n_free_or_wipe", s2n_ehs_fow], []);;

(* The end of a path: the frame, the live blocks after the block of the      *)
(* secret is freed, the contents of the kept blocks, the postcondition       *)

let s2n_ehs_fin =
  W(fun (asl,w) -> S2N_EHS_FINAL_TAC (rand w)) THEN
  TRY(FIRST_X_ASSUM(fun lth -> match concl lth with
      Comb(Comb(Const("=",_),Comb(Var("live",_),_)),
           Comb(Comb(Const("FILTER",_),_),lst)) ->
        W(fun (asl,w) ->
          let lth' =
            match lst with
              Comb(Var("live",_),h1) ->
                let cth = snd(find (fun (_,th) -> match concl th with
                    Comb(Comb(Const("=",_),Comb(Var("live",_),h2)),
                         Comb(Comb(Const("CONS",_),_),_)) -> h2 = h1
                  | _ -> false) asl) in
                REWRITE_RULE[cth] lth
            | _ -> lth in
          let cl = rand(rand(concl lth')) in
          let l = rand cl and p = lhand(rand(rator cl)) in
          let pat = vsubst [p,`p:int64`; l,`l:(int64#num)list`]
            `ALL (\(q:int64,m:num). ~(q = p)) (l:(int64#num)list)` in
          let nth = snd(find (fun (_,th) -> aconv (concl th) pat) asl) in
          let n = rand(rand(rator cl)) in
          ASSUME_TAC(TRANS lth'
            (SPEC n (MATCH_MP S2N_EHS_FILTER_CONS_SELF nth))))
    | _ -> NO_TAC)) THEN
  TRY(FIRST_X_ASSUM(fun ath -> match concl ath with
      Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),_),
           Comb(Var("ccs",_),_)))),l) ->
        W(fun (asl,w) ->
          let eth = snd(find (fun (_,th) -> match concl th with
              Comb(Comb(Const("=",_),Comb(Var("live",_),_)),_) ->
                lhand(concl th) = l
            | _ -> false) asl) in
          let l' = rand(concl eth) in
          let pat = vsubst [l',`l:(int64#num)list`]
            `ALL (\(q:int64,m:num). ~(q = p)) (l:(int64#num)list)` in
          let nth = snd(find (fun (_,th) -> aconv (concl th) pat) asl) in
          MP_TAC(REWRITE_RULE[eth] ath) THEN EXPAND_TAC "ccs" THEN
          DISCH_THEN(fun th -> ASSUME_TAC
            (MATCH_MP S2N_EHS_ALL_CC0 (CONJ nth th))))
    | _ -> NO_TAC)) THEN
  S2N_EHS_POST_TAC THEN
  TRY(FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
        Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),_),
             Comb(Var("cw",_),_)))),_) -> true
      | _ -> false)) THEN
      EXPAND_TAC "cw" THEN REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN NO_TAC);;

let s2n_ehs_path a hl =
  s2n_ehs_init THEN S2N_EHS_SAVE_TAC THEN S2N_EHS_RUN_TAC a hl THEN
  s2n_ehs_fin;;

let S2N_EXTRACT_HANDSHAKE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EXTRACT_HANDSHAKE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  s2n_ehs_setup_tac THEN s2n_ehs_drop_tail_tac THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th ->
    concl th = `val(alg:int32) = 4 \/ val alg = 5`)) THEN
  FIRST_X_ASSUM(fun th -> SUBST_ALL_TAC
   (REWRITE_RULE[th] (ISPEC `alg:int32` (GSYM WORD_VAL)))) THEN
  s2n_ehs_alg_tac THEN
  ASM_CASES_TAC `est:int32 = word 1` THEN ASM_REWRITE_TAC[] THENL
   [s2n_ehs_path 4 32; s2n_ehs_path 4 32;
    s2n_ehs_path 5 48; s2n_ehs_path 5 48]);;
