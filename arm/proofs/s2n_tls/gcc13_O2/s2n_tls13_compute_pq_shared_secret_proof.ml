(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_compute_pq_shared_secret_spec.ml: the   *)
(* NULL and safety tests are split on first, and their error paths simulated *)
(* to the end. The rest is split (ENSURES_TRANS_SIMPLE) at 0x8c754, where    *)
(* the paths of the pure KEM groups and of the two modes of the hybrid       *)
(* groups meet, with an assertion that is either the state there (the ECDHE  *)
(* secret, empty for a pure KEM group, in its blob on the stack and its      *)
(* block live in the allocator) or the final state (for the failures of      *)
(* s2n_ecc_evp_compute_shared_secret_from_params). Before the merge point    *)
(* the cases are the group, the mode, NULL curves or keys and the curves'    *)
(* IANA values (which decide that callee's outcome); after it, the size      *)
(* test, whether the ECDHE secret is empty, the allocation, an empty KEM     *)
(* secret and the order of the two writes. The calls are simulated by        *)
(* S2N_RUN_TAC (copied with stop points), with handlers for the calls        *)
(* through the heap as in s2n_ecc_evp_compute_shared_secret_proof.ml,        *)
(* extended for writes into parts of a new block that the snapshot of the    *)
(* live blocks does not record, for empty frame regions of callees and for   *)
(* the stack windows of the callees added just before each call.             *)
(*                                                                           *)
(* The assertion at the merge point also has the fact (with no state) that   *)
(* for a hybrid group of X25519 (g = 948) the ECDHE secret is not all zero,  *)
(* from the postcondition of s2n_ecc_evp_compute_shared_secret_from_params   *)
(* on its success (and trivially for a pure KEM group); the second part      *)
(* keeps it as an assumption up to the postcondition.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_compute_pq_shared_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_TLS13_COMPUTE_PQ_SHARED_SECRET_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_tls13_compute_pq_shared_secret"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Writes into part of a live block that the snapshot does not record (the  *)
(* stuffer writes into the new block of the secret): the snapshot stays      *)
(* (S2N_PQSS_SNAPSHOT_ASSIGNS_SUB, the version of ALLOC_SNAPSHOT_ASSIGNS of  *)
(* utils/alloc_call.ml for a range inside a live block b), and the range is  *)
(* inside the owned regions (S2N_PQSS_EX_CONTAINED_SUB).                     *)
(* ------------------------------------------------------------------------- *)

let S2N_PQSS_SNAPSHOT_ASSIGNS_SUB = prove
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

let S2N_PQSS_EX_CONTAINED_SUB = prove
 (`!b a k (l:(int64#num)list).
     EX (contained b) l /\ contained (a,k) b ==> EX (contained (a,k)) l`,
  REWRITE_TAC[FORALL_PAIR_THM; GSYM EX_MEM] THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN MESON_TAC[CONTAINED_TRANS]);;

(* Linear arithmetic on the values of 32-bit and 64-bit words, with their   *)
(* bounds and the bounds among the assumptions                               *)

let S2N_PQSS_VAL_ARITH_TAC =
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

let S2N_PQSS_SUBCONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),k)),
           Comb(Comb(Const(",",_),q),n)) ->
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN
        (if a = q then
           REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES]
         else
           REWRITE_TAC[WORD_RULE `word_sub (word_add q x) q:int64 = x`]) THEN
        S2N_PQSS_VAL_ARITH_TAC
    | _ -> failwith "S2N_PQSS_SUBCONTAINED_TAC");;

(* The blocks b with EX (contained b) regions among the assumptions          *)

let s2n_pqss_ex_blocks asl =
  mapfilter (fun (_,th) -> match concl th with
      Comb(Comb(Const("EX",_),Comb(Const("contained",_),b)),
           Var("regions",_)) -> b
    | _ -> fail()) asl;;

(* ALLOC_SNAPSHOT_FRAME_TAC of utils/alloc_call.ml, with writes into parts   *)
(* of the candidate blocks as a third case                                   *)

let S2N_PQSS_SNAPSHOT_FRAME_TAC =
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
      let th = INSTANTIATE ins (SPEC_ALL S2N_PQSS_SNAPSHOT_ASSIGNS_SUB) in
      let th' = REWRITE_RULE[IMP_CONJ]
                 (INST [regions,`regions:(int64#num)list`] th) in
      GENL [`b:int64#num`; `a:int64`; `k:num`]
       (REWRITE_RULE[IMP_IMP] (MP (MP th' model_th) blocks_th)) in
    let cands = s2n_pqss_ex_blocks asl in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let sub_side_tac =
      MATCH_MP_TAC sub_th THEN
      FIRST(map (fun b ->
        EXISTS_TAC b THEN REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[MEM] THEN NO_TAC;
          S2N_PQSS_SUBCONTAINED_TAC;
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
      | _ -> failwith "S2N_PQSS_SNAPSHOT_FRAME_TAC: unexpected frame" in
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

let S2N_PQSS_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_PQSS_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

(* The contents of the live blocks with a new block in front                 *)

let S2N_PQSS_ALL_COND = prove
 (`!(f:int64#num->num) g p n v l.
     ALL (\(q,m). ~(q = p)) l /\ ALL (\b. f b = g b) l
     ==> ALL (\b. f b = (if b = (p,n) then v else g b)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The 24 bytes of a blob and its fields (as in s2n_async_pkey_sign_proof.ml *)
(* and s2n_ecc_evp_compute_shared_secret_proof.ml), and the fields of the    *)
(* blob on the stack in the form of the loads.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_PQSS_BYTES64 = prove
 (`!(b:int64) s. read (memory :> bytes64(word_add b (word 8))) s =
     word_join (read (memory :> bytes32(word_add b (word 12))) s)
               (read (memory :> bytes32(word_add b (word 8))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_add b (word 8)) (word 4):int64 = word_add b (word 12)`]);;

let S2N_PQSS_BYTES8_64 = prove
 (`!(a:int64) s.
     read (memory :> bytes8 a) s = word_zx (read (memory :> bytes64 a) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8] THEN
  REWRITE_TAC[GSYM READ_MEMORY_BYTES_BYTES8] THEN
  REWRITE_TAC[bytes64; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `256 = 2 EXP (8 * 1)`; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_PQSS_JOIN_0 = prove
 (`!(a:int32) (c:int32). word 0:int64 = word_join a c <=>
                         a = word 0 /\ c = word 0`,
  CONV_TAC WORD_BLAST);;

let S2N_PQSS_ZERO_BLOB = prove
 (`!(b:int64) s.
     read (memory :> bytes64 b) s = word 0 /\
     read (memory :> bytes64(word_add b (word 8))) s = word 0 /\
     read (memory :> bytes64(word_add b (word 16))) s = word 0
     ==> read (memory :> bytes32(word_add b (word 8))) s = word 0 /\
         read (memory :> bytes32(word_add b (word 12))) s = word 0 /\
         read (memory :> bytes8(word_add b (word 16))) s = word 0 /\
         read (memory :> bytes(b,24)) s = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:int64`; `s:armstate`] S2N_PQSS_BYTES64) THEN
  MP_TAC(SPECL [`word_add b (word 16):int64`; `s:armstate`]
               S2N_PQSS_BYTES8_64) THEN
  ASM_REWRITE_TAC[WORD_ZX_0; S2N_PQSS_JOIN_0; S2N_READ_BYTES24] THEN
  REWRITE_TAC[VAL_WORD_0; MULT_CLAUSES; ADD_CLAUSES] THEN MESON_TAC[]);;

let S2N_PQSS_BYTES24_0 = prove
 (`!(b:int64) s.
     read (memory :> bytes(b,24)) s = 0
     ==> read (memory :> bytes64 b) s = word 0 /\
         read (memory :> bytes32(word_add b (word 8))) s = word 0 /\
         read (memory :> bytes32(word_add b (word 12))) s = word 0 /\
         read (memory :> bytes8(word_add b (word 16))) s = word 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_READ_BYTES24] THEN
  REWRITE_TAC[ADD_EQ_0; MULT_EQ_0; EXP_EQ_0; ARITH_EQ; VAL_EQ_0] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`b:int64`; `s:armstate`] S2N_PQSS_BYTES64) THEN
  MP_TAC(SPECL [`word_add b (word 16):int64`; `s:armstate`]
               S2N_PQSS_BYTES8_64) THEN
  ASM_REWRITE_TAC[WORD_ZX_0; S2N_PQSS_JOIN_0] THEN MESON_TAC[]);;

let S2N_PQSS_SP_ADDR_CONV =
  let th = prove
   (`!x:int64 a b. word_add (word_add x (word a)) (word b) =
                   word_add x (word(a + b))`,
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_add",_),
                Comb(Comb(Const("word_add",_),(Var("stackpointer",_) as x)),
                     Comb(Const("word",_),a))),
           Comb(Const("word",_),b))
        when is_numeral a && is_numeral b ->
        CONV_RULE(RAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))
          (ISPECL [x;a;b] th)
    | _ -> failwith "S2N_PQSS_SP_ADDR_CONV";;

let S2N_PQSS_SP_NORM_TAC =
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV S2N_PQSS_SP_ADDR_CONV));;

let S2N_PQSS_ZX16 = prove
 (`!x:int16. word_zx(word_zx(word_zx x:int32):int64):int32 = word_zx x`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

(* The state of the allocator and the contents function of the snapshot     *)

let s2n_pqss_snapshot asl =
  match concl(snd(find (is_alloc_snapshot o concl o snd) asl)) with
    Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),c),_) ->
      hh,c
  | _ -> failwith "s2n_pqss_snapshot";;

let S2N_PQSS_JOIN_INJ = prove
 (`!(a:int32) (b:int32) (c:int32) (d:int32).
     (word_join a b:int64) = word_join c d <=> a = c /\ b = d`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(fun th ->
      MP_TAC(AP_TERM `\x:int64. word_subword x (32,32):int32` th) THEN
      MP_TAC(AP_TERM `\x:int64. word_subword x (0,32):int32` th)) THEN
    CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[WORD_SUBWORD_JOIN_UPPER; WORD_SUBWORD_JOIN_LOWER] THEN
    CONV_TAC WORD_BLAST;
    MESON_TAC[]]);;

let S2N_PQSS_DIGIT2 = prove
 (`!a b c d n. a < n /\ c < n /\ a + n * b = c + n * d ==> a = c /\ b = d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(b * n + a) MOD n = (d * n + c) MOD n /\
                (b * n + a) DIV n = (d * n + c) DIV n` MP_TAC THENL
   [CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `a + n * b = c + n * d` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[DIV_MULT_ADD; MOD_LT; DIV_LT; ADD_CLAUSES]);;

let S2N_PQSS_DIGITS3 = prove
 (`!x0 x1 x2 y0 y1 y2.
     x0 < 2 EXP 64 /\ x1 < 2 EXP 64 /\ x2 < 2 EXP 64 /\
     y0 < 2 EXP 64 /\ y1 < 2 EXP 64 /\ y2 < 2 EXP 64 /\
     x0 + 2 EXP 64 * x1 + 2 EXP 128 * x2 =
     y0 + 2 EXP 64 * y1 + 2 EXP 128 * y2
     ==> x0 = y0 /\ x1 = y1 /\ x2 = y2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`x0:num`; `x1 + 2 EXP 64 * x2`; `y0:num`;
                `y1 + 2 EXP 64 * y2`; `2 EXP 64`] S2N_PQSS_DIGIT2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `x0 + 2 EXP 64 * x1 + 2 EXP 128 * x2 =
                 y0 + 2 EXP 64 * y1 + 2 EXP 128 * y2` THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 128 = 2 EXP 64 * 2 EXP 64`] THEN
    ARITH_TAC;
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_PQSS_DIGIT2 THEN
  EXISTS_TAC `2 EXP 64` THEN ASM_REWRITE_TAC[]);;

let S2N_PQSS_BYTES24_EQ = prove
 (`!(a:int64) b s s'.
     read (memory :> bytes(a,24)) s = read (memory :> bytes(b,24)) s'
     ==> read (memory :> bytes64 a) s = read (memory :> bytes64 b) s' /\
         read (memory :> bytes32(word_add a (word 8))) s =
         read (memory :> bytes32(word_add b (word 8))) s' /\
         read (memory :> bytes32(word_add a (word 12))) s =
         read (memory :> bytes32(word_add b (word 12))) s' /\
         read (memory :> bytes8(word_add a (word 16))) s =
         read (memory :> bytes8(word_add b (word 16))) s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_READ_BYTES24] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`val(read (memory :> bytes64 a) s)`;
    `val(read (memory :> bytes64(word_add a (word 8))) s)`;
    `val(read (memory :> bytes64(word_add a (word 16))) s)`;
    `val(read (memory :> bytes64 b) s')`;
    `val(read (memory :> bytes64(word_add b (word 8))) s')`;
    `val(read (memory :> bytes64(word_add b (word 16))) s')`]
   S2N_PQSS_DIGITS3) THEN
  ASM_REWRITE_TAC[VAL_BOUND_64; VAL_EQ] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:int64`; `s:armstate`] S2N_PQSS_BYTES64) THEN
  MP_TAC(SPECL [`b:int64`; `s':armstate`] S2N_PQSS_BYTES64) THEN
  MP_TAC(SPECL [`word_add a (word 16):int64`; `s:armstate`]
               S2N_PQSS_BYTES8_64) THEN
  MP_TAC(SPECL [`word_add b (word 16):int64`; `s':armstate`]
               S2N_PQSS_BYTES8_64) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th1 -> FIRST_X_ASSUM(fun th2 ->
     if is_eq(concl th1) && is_eq(concl th2) &&
        lhs(concl th1) = lhs(concl th2) &&
        (match rhs(concl th1) with
           Comb(Comb(Const("word_join",_),_),_) -> true | _ -> false)
     then MP_TAC(TRANS (SYM th2) th1) else NO_TAC)) THEN
  REWRITE_TAC[S2N_PQSS_JOIN_INJ] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The windows of the callees below the stack pointer, inside the window of  *)
(* sk + 256 bytes of the stack region: the facts about them from those about *)
(* that window.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_PQSS_WINDOW_CONTAINED = prove
 (`!(sp:int64) sk c.
     c <= sk + 256 /\ (sk + 256) + 128 <= 2 EXP 64
     ==> contained (word_sub sp (word c),c)
                   (word_sub sp (word(sk + 256)),sk + 256)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word c)) (word_sub sp (word(sk + 256))):int64 =
    word((sk + 256) - c)`
   SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word c)) (word_sub sp (word d)):int64 =
      word_sub (word d) (word c)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `((sk + 256) - c) MOD 2 EXP 64 = (sk + 256) - c`
     SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]]);;

let S2N_PQSS_SUB_NONOV = prove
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

let S2N_PQSS_WCONTAINED = prove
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

let S2N_PQSS_WCONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),
                Comb(Comb(Const(",",_),
                          Comb(Comb(Const("word_sub",_),sp),
                               Comb(Const("word",_),c))),m)),
           Comb(Comb(Const(",",_),
                     Comb(Comb(Const("word_sub",_),sp'),
                          Comb(Const("word",_),d))),n)) when sp = sp' ->
        MATCH_MP_TAC S2N_PQSS_WCONTAINED THEN
        REPEAT CONJ_TAC THEN
        (ARITH_TAC ORELSE
         (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            let c = concl th in
            (is_binary "<" c || is_binary "<=" c) &&
            type_of(lhand c) = `:num` &&
            not(can (find_term (fun t -> is_const t &&
                       mem (fst(dest_const t)) ["read"; "val"])) c)))) THEN
          ARITH_TAC))
    | _ -> failwith "S2N_PQSS_WCONTAINED_TAC");;

(* The 32-bit arguments of a call from the 64-bit registers (as in           *)
(* s2n_ecc_evp_compute_shared_secret_proof.ml), with the zero extensions of  *)
(* the 16-bit KEM length removed                                             *)

let S2N_PQSS_WREGS_TAC sv =
  let regs = [`X0`,`W0`; `X1`,`W1`; `X2`,`W2`; `X3`,`W3`] in
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    try
      let l,r = dest_eq c in
      let rc,s = dest_comb l in
      if s <> sv then fail() else
      let x = rand rc in
      let w = assoc x regs in
      let t =
        match r with
          Comb(Const("word_zx",_),t) when type_of t = `:int32` -> t
        | Comb(Const("word",_),n) when is_numeral n ->
            mk_comb(`word:num->int32`,n)
        | _ -> fail() in
      let t = rhs(concl(REWRITE_CONV[WORD_ZX_ZX_32_64; S2N_PQSS_ZX16] t)) in
      let goal = mk_eq(list_mk_comb(`read:(armstate,int32)component->
                                     armstate->int32`,[w;sv]),t) in
      SUBGOAL_THEN goal ASSUME_TAC THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
        REWRITE_TAC[th; WORD_ZX_ZX_32_64; S2N_PQSS_ZX16] THEN
        CONV_TAC WORD_REDUCE_CONV;
        ALL_TAC]
    with Failure _ -> ALL_TAC) ths);;

let s2n_pqss_value asl c s =
  let l = mk_comb(c,s) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = l) asl)));;

(* ------------------------------------------------------------------------- *)
(* The frame with stack regions at symbolic offsets (as in                   *)
(* s2n_ecc_evp_generate_ephemeral_key_proof.ml), in the tactics of           *)
(* utils/alloc_call.ml for the subsumption of frames (ALLOC_SUBSUMED_TAC,    *)
(* ALLOC_REBASE_TAC and ALLOC_FINAL_STATE_TAC, copied with that leaf).       *)
(* ------------------------------------------------------------------------- *)

let S2N_PQSS_CONTAINED_TAC =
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
    | _ -> failwith "S2N_PQSS_CONTAINED_TAC");;

let S2N_PQSS_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_PQSS_CONTAINED_TAC ORELSE
     S2N_PQSS_WCONTAINED_TAC) in
  let sub_tac (asl,w as g) =
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     MATCH_MP_TAC S2N_PQSS_EX_CONTAINED_SUB THEN
     FIRST(map (fun b ->
       EXISTS_TAC b THEN CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; S2N_PQSS_SUBCONTAINED_TAC])
       (s2n_pqss_ex_blocks asl))) g in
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

let S2N_PQSS_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_PQSS_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_PQSS_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_PQSS_ALLOC_SUBSUMED_TAC idem_th) in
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

let S2N_PQSS_ALLOC_FINAL_STATE_TAC sv =
  S2N_PQSS_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_PQSS_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_stuffer_alloc_proof.ml (copies of its helpers).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_PQSS_FRAME_SPLIT_CONV =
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

let S2N_PQSS_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_PQSS_FRAME_SPLIT_CONV tm in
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

let S2N_PQSS_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_PQSS_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_PQSS_FINAL_TAC sv =
  S2N_PQSS_IDEMPOT_TAC THEN S2N_PQSS_ALLOC_FINAL_STATE_TAC sv;;

let S2N_PQSS_STACK_BOUND = prove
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

let S2N_PQSS_STACK_NORM_CONV =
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

let S2N_PQSS_SNAPSHOT_TAC sv =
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

let S2N_PQSS_SIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   (ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN
                         NO_TAC) ORELSE
   FAIL_TAC "SIDE_TAC");;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

(* Writes of no bytes, in the frames of callees for empty blobs             *)

let S2N_PQSS_ASSIGNS_EMPTY = prove
 (`!a:int64. ASSIGNS (memory :> bytes(a,0)) = (=)`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ASSIGNS_THM] THEN
  REWRITE_TAC[WRITE_COMPONENT_COMPOSE; bytes] THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  MP_TAC(EXTENSIONALLY_VALID_COMPONENT_CONV
   `extensionally_valid_component (memory:(armstate,int64->byte)component)`)
  THEN REWRITE_TAC[EXTENSIONALLY_VALID_COMPONENT] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]));;
let S2N_PQSS_MAYCHANGE_EMPTY = prove
 (`!a:int64 l. MAYCHANGE (CONS (memory :> bytes(a,0)) l) = MAYCHANGE l`,
  REWRITE_TAC[MAYCHANGE; S2N_PQSS_ASSIGNS_EMPTY; SEQ_ID]);;

(* word_add (word_add x (word a)) (word b) as word_add x (word(a + b)),      *)
(* the form of the simulation (the callee's fields at offsets of a struct    *)
(* inside the connection)                                                    *)

let S2N_PQSS_ADDR_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b. word_add (word_add x (word a)) (word b) =
                   word_add x (word(a + b))`,
    REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]) in
  TOP_DEPTH_CONV
   (REWR_CONV lemma THENC RAND_CONV(RAND_CONV(TRY_CONV NUM_ADD_CONV)));;

let S2N_PQSS_SUB_TAC (execth,subth) =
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
    S2N_PQSS_IDEMPOT_TAC THEN
    S2N_PQSS_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; VAL_WORD_0;
                   S2N_PQSS_MAYCHANGE_EMPTY; READ_MEMORY_BYTES_TRIVIAL;
                   fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_PQSS_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_PQSS_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC S2N_PQSS_ADDR_NORM_CONV THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC S2N_PQSS_ALL_COND THEN ASM_REWRITE_TAC[] THEN
          NO_TAC) THEN
      FAIL_TAC "SUB_TAC: precondition";
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_PQSS_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_PQSS_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* Val forms of the facts that pointers are not NULL, and the implications   *)
(* of a postcondition resolved by the facts (as in                           *)
(* s2n_ecc_evp_compute_shared_secret_proof.ml).                              *)
(* ------------------------------------------------------------------------- *)

let S2N_PQSS_VALS_TAC =
  ASSUM_LIST(fun ths ->
    let cs = map concl ths in
    MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then
        let th' = REWRITE_RULE[GSYM VAL_EQ_0] th in
        if mem (concl th') cs then ALL_TAC else ASSUME_TAC th'
      else ALL_TAC) ths);;

let S2N_PQSS_RESOLVE_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && not(is_forall(concl th)) then
      FIRST_ASSUM(fun ath ->
        if concl ath = lhand(concl th) then STRIP_ASSUME_TAC(MP th ath)
        else NO_TAC)
    else NO_TAC));;
(* A block that does not contain the address 0 does not wrap around          *)

let S2N_PQSS_NOWRAP = prove
 (`!a:int64 n.
     nonoverlapping_modulo (2 EXP 64) (val a,n) (0,1)
     ==> val a + n <= 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nonoverlapping_modulo] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_LE] THEN
  DISCH_TAC THEN MP_TAC(ISPEC `a:int64` VAL_BOUND_64) THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`2 EXP 64 - val(a:int64)`; `0`] THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[CONG; ADD_CLAUSES] THEN
  ASM_SIMP_TAC[ARITH_RULE `a < n ==> a + (n - a) = n`] THEN
  CONV_TAC NUM_REDUCE_CONV);;
(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_write of a nonempty blob whose bytes fit in the stuffer (the  *)
(* writes of the two secrets into the new blob): the outcome of success      *)
(* alone, as an unconditional statement.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_PQSS_WRITE_COR = prove
 (`!stuffer blob data size bdata bsize wc hwm fl x pc returnaddress
    stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ~(stuffer = word 0) /\ ~(blob = word 0) /\ ~(size = word 0) /\
     ~(data = word 0) /\ ~(bdata = word 0) /\
     val wc + val size <= val bsize /\ val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 128),128))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (blob,12))
         [word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size;
          ea,el; bdata,val bsize; data,val size] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word_sub stackpointer (word 128),128;
          ea,el] /\
     ALL (nonoverlapping (data,val size))
         [word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_write) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = blob /\
               read (memory :> bytes64 blob) s = data /\
               read (memory :> bytes32(word_add blob (word 8))) s = size /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes32(word_add stuffer (word 32))) s = hwm /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes(data,val size)) s = x /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes32(word_add stuffer (word 28))) s =
               word_add wc size /\
               read (memory :> bytes(word_add bdata (word(val wc)),val size))
                    s = x)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 128),128)] ,,
           MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),val size);
                      memory :> bytes(word_add stuffer (word 28),8);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`stuffer:int64`; `blob:int64`; `data:int64`; `size:int32`;
    `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `x:num`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] S2N_STUFFER_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(val(bsize:int32) < val(wc:int32) + val(size:int32))`
   ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ_ALT] ENSURES_POSTCONDITION_THM)) THEN
  GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_PQSS_ALL_COND_REV = prove
 (`!(f:int64#num->num) g p n v l.
     ALL (\(q,m). ~(q = p)) l /\
     ALL (\b. f b = (if b = (p,n) then v else g b)) l
     ==> ALL (\b. f b = g b) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p1:int64`; `p2:num`]) THEN
  ASM_SIMP_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The windows of the callees below the stack pointer, added just before a  *)
(* call and removed after it (every store checks the memory facts against    *)
(* all the separation facts): their facts from those (in the modular form of *)
(* NONOVERLAPPING_CLAUSES) of the window of sk + 256 bytes.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_PQSS_SUB_NONOV_MOD = prove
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

let S2N_PQSS_WINDOW_MOD_TAC c =
  W(fun (asl,w) ->
    let bth = snd(find (fun (_,th) ->
      concl th = `(sk + 256) + 128 <= 2 EXP 64`) asl) in
    let cle = ARITH_RULE(mk_binop `(<=):num->num->bool` c `sk + 256`) in
    let cth = MATCH_MP (SPECL [`stackpointer:int64`; `sk:num`; c]
                         S2N_PQSS_WINDOW_CONTAINED) (CONJ cle bth) in
    let m1,m2 = CONJ_PAIR S2N_PQSS_SUB_NONOV_MOD in
    let r2 = CONJUNCT2 S2N_PQSS_SUB_NONOV in
    let reg = `(word_sub stackpointer (word(sk + 256)):int64,sk + 256)` in
    let vreg =
      `(val(word_sub stackpointer (word(sk + 256)):int64),sk + 256)` in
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

let S2N_PQSS_UNWINDOW_TAC c =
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

let S2N_PQSS_WINDOWED c tac k =
  S2N_PQSS_WINDOW_MOD_TAC c THEN tac k THEN S2N_PQSS_UNWINDOW_TAC c;;

let S2N_PQSS_NZ2 = prove
 (`!p:int64 n k. nonoverlapping (p,n) (word 0,1) /\ k < n
                 ==> ~(word_add p (word k) = word 0)`,
  REWRITE_TAC[NONOVERLAPPING] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `0`] THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;
let S2N_PQSS_NZ2' = REWRITE_RULE[NONOVERLAPPING_CLAUSES] S2N_PQSS_NZ2;;
let s2n_pqss_nz_tac ks =
  FIRST_ASSUM(fun th ->
    if concl th = `nonoverlapping (stackpointer:int64,128) (word 0,1)`
    then MAP_EVERY (fun k ->
           ASSUME_TAC(MATCH_MP S2N_PQSS_NZ2 (CONJ th (EQT_ELIM(NUM_LT_CONV
             (mk_binop `(<):num->num->bool` (mk_small_numeral k) `128`))))))
         ks
    else NO_TAC);;
let s2n_pqss_cnz_tac ks =
  FIRST_ASSUM(fun th ->
    if concl th = `nonoverlapping_modulo (2 EXP 64)
                     (val(word_add conn (word 592):int64),440) (0,1)`
    then MAP_EVERY (fun k ->
           ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV S2N_PQSS_ADDR_NORM_CONV)
             (MATCH_MP S2N_PQSS_NZ2' (CONJ th (EQT_ELIM(NUM_LT_CONV
             (mk_binop `(<):num->num->bool` (mk_small_numeral k) `440`)))))))
         ks
    else NO_TAC);;
let s2n_pqss_ex = S2N_TLS13_COMPUTE_PQ_SHARED_SECRET_GCC13_O2_EXEC;;
let s2n_pqss_sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, s2n_pqss_ex, th);;
let s2n_pqss_cs =
  s2n_pqss_sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let s2n_pqss_si =
  s2n_pqss_sim S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let s2n_pqss_sw =
  s2n_pqss_sim S2N_STUFFER_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let s2n_pqss_fw = S2N_PQSS_SUB_TAC
  (s2n_pqss_ex, S2N_FREE_OR_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;
let s2n_pqss_al = S2N_PQSS_SUB_TAC
  (s2n_pqss_ex, S2N_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;
let s2n_pqss_fp = S2N_PQSS_SUB_TAC
  (s2n_pqss_ex,
   S2N_ECC_EVP_COMPUTE_SHARED_SECRET_FROM_PARAMS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;
let s2n_pqss_fw_common =
   [`pc:num`; `read X30 s`; `read SP s`; `regions:(int64#num)list`;
    `align:num`; `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`];;
let s2n_pqss_mem_value asl s tm =
  let l = mk_comb(tm,s) in
  try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                        lhs(concl th) = l) asl)))
  with Failure _ -> l;;
let s2n_pqss_rd8 a = vsubst [a,`a:int64`] `read (memory :> bytes8 a)`;;
let s2n_pqss_rd32 a = vsubst [a,`a:int64`] `read (memory :> bytes32 a)`;;
let s2n_pqss_rd64 a = vsubst [a,`a:int64`] `read (memory :> bytes64 a)`;;
let s2n_pqss_zero_blob_tac =
  W(fun (asl,w) ->
    let s = rand w in
    MP_TAC(SPECL [`word_add stackpointer (word 64):int64`; s]
                 S2N_PQSS_ZERO_BLOB) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      CONV_TAC(ONCE_DEPTH_CONV S2N_PQSS_SP_ADDR_CONV) THEN
      ASM_REWRITE_TAC[] THEN NO_TAC;
      STRIP_TAC] THEN
    S2N_PQSS_SP_NORM_TAC);;
let s2n_pqss_fw_zero k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  W(fun (asl,w) ->
    let hh,cc = s2n_pqss_snapshot asl in
    TRY(MP_TAC(SPECL [`word_add stackpointer (word 64):int64`; s]
                 S2N_PQSS_ZERO_BLOB) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN
          CONV_TAC(ONCE_DEPTH_CONV S2N_PQSS_SP_ADDR_CONV) THEN
          ASM_REWRITE_TAC[] THEN NO_TAC;
          STRIP_TAC]) THEN
    S2N_PQSS_SP_NORM_TAC THEN
    W(fun (asl,w) ->
      let g = s2n_pqss_mem_value asl s
                (s2n_pqss_rd8 `word_add stackpointer (word 80):int64`) in
      s2n_pqss_fw ([`word_add stackpointer (word 64):int64`; `word 0:int64`;
              `word 0:int32`; `word 0:int32`; g; hh; cc; hh] @
             s2n_pqss_fw_common) k));;
let s2n_pqss_al_args n hh cc =
   [`shared_secret:int64`; n; hh; cc; `q:int64`; `h2:H`; `pc:num`;
    `read X30 s`; `read SP s`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`];;
let s2n_pqss_addr b k =
  rhs(concl(S2N_PQSS_ADDR_NORM_CONV
   (mk_comb(mk_comb(`word_add:int64->int64->int64`,b),
            mk_comb(`word:num->int64`,mk_small_numeral k)))));;
let s2n_pqss_cs_call k = s2n_pqss_cs [`pc:num`; `read X30 s`] k;;
let S2N_PQSS_RUN_UNTIL_TAC =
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

(* ------------------------------------------------------------------------- *)
(* The KEM's secret at s0: its length and its bytes, which are also the      *)
(* contents of its live block.                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_pqss_kss_tac =
  W(fun (asl,w) ->
    if not(exists (fun (_,th) -> concl th = `~(kssd:int64 = word 0)`) asl)
    then ALL_TAC else
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o
      check (fun th -> concl th =
        `read (memory :> bytelist(kssd,val(kssz:int32))) s0 = kss`)) THEN
    FIRST_ASSUM(fun ath ->
      match concl ath with
        Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
             Comb(Comb(Const("read",_),_),Var("s0",_))),_))),l) ->
          FIRST_ASSUM(fun mth ->
            if concl mth = `MEM (kssd:int64,val(kssz:int32)) (live(h:H))`
            then ASSUME_TAC(BETA_RULE(MP (SPEC `(kssd:int64,val(kssz:int32))`
                   (REWRITE_RULE[GSYM ALL_MEM] ath)) mth))
            else NO_TAC)
      | _ -> NO_TAC) THEN
    W(fun (asl,w) ->
      let l = `read (memory :> bytes(kssd,val(kssz:int32))) s0` in
      let a = snd(find (fun (_,th) -> concl th =
                mk_eq(l,`num_of_bytelist(kss:byte list)`)) asl)
      and b = snd(find (fun (_,th) -> concl th =
                mk_eq(l,`(cont:int64#num->num)(kssd,val(kssz:int32))`)) asl) in
      ASSUME_TAC(TRANS (SYM a) b)) THEN
    (* the block of the KEM's secret is inside the owned regions *)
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
     `EX (contained (kssd:int64,val(kssz:int32))) (regions:(int64#num)list)`);;

(* The facts of the heap with h1 for h, after a call on h1                  *)

let s2n_pqss_tail_norm_live =
  W(fun (asl,w) ->
    try
      let lth = snd(find (fun (_,th) -> match concl th with
          Comb(Comb(Const("=",_),Comb(Var("live",_),Var("h1",_))),_) -> true
        | _ -> false) asl) in
      RULE_ASSUM_TAC(fun th -> if concl th = concl lth then th
                               else REWRITE_RULE[lth] th)
    with Failure _ -> ALL_TAC);;

(* The flag byte of the new blob after s2n_alloc, as an abbreviation (the   *)
(* fact bit 0 (read ...) is not kept by the simulation)                      *)

let s2n_pqss_flag_tac k =
  let s' = mk_var("s"^string_of_int k,`:armstate`) in
  let t = vsubst [s',`s:armstate`]
    `read (memory :> bytes8 (word_add shared_secret (word 16)))
          (s:armstate)` in
  let bt = mk_comb(`bit 0:byte->bool`,t) in
  W(fun (asl,w) ->
    if exists (fun (_,th) -> concl th = bt) asl
    then ABBREV_TAC (mk_eq(`ssfl:byte`,t)) else ALL_TAC);;

(* s2n_alloc, with the cases of the size and of the allocation split before  *)
(* the call (and what the model says about the new block)                    *)

let s2n_pqss_al_call k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  S2N_PQSS_WREGS_TAC s THEN
  W(fun (asl,w) ->
    let hh,cc = s2n_pqss_snapshot asl in
    let n = s2n_pqss_value asl `read W1:armstate->int32` s in
    let nv = mk_comb(`val:int32->num`,n) in
    let aeq = mk_eq(list_mk_comb(`alloc:H->num->int64#H`,[hh;nv]),
                    `(q:int64,h2:H)`) in
    let ex = list_mk_exists([`q:int64`; `h2:H`],aeq) in
    SUBGOAL_THEN ex STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR]; ALL_TAC] THEN
    ALLOC_RESULT_TAC aeq THEN s2n_pqss_tail_norm_live THEN
    ASM_CASES_TAC (mk_eq(n,`word 0:int32`)) THENL
     [(if is_var n then
         FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
           concl th = mk_eq(n,`word 0:int32`)))
       else ALL_TAC) THEN
      s2n_pqss_al (s2n_pqss_al_args `word 0:int32` hh cc) k THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_PQSS_BYTES24_0 o
        check (fun th -> concl th = vsubst
          [mk_var("s"^string_of_int k,`:armstate`),`s:armstate`]
          `read (memory :> bytes(shared_secret:int64,24)) s = 0`));
      ASM_CASES_TAC `q:int64 = word 0` THEN
      s2n_pqss_al (s2n_pqss_al_args n hh cc) k THEN
      S2N_PQSS_RESOLVE_TAC THEN
      s2n_pqss_flag_tac k THEN
      TRY(ALLOC_BLOCK_NONOVERLAPPING_TAC
           (mk_icomb(mk_icomb(`EX:(int64#num->bool)->(int64#num)list->bool`,
              mk_comb(`contained:int64#num->int64#num->bool`,
                      mk_pair(`q:int64`,nv))),
                     `regions:(int64#num)list`)))]);;

(* The bytes at the KEM's secret from the snapshot at the state s           *)

let s2n_pqss_kss_bytes_tac s =
  S2N_PQSS_SNAPSHOT_UPDATE_TAC s THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_alloc_snapshot(concl th) && rand(concl th) = s)) THEN
  W(fun (asl,w) ->
    let lives = mapfilter (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),Comb(Var("live",_),_)),_) -> th
      | _ -> fail()) asl in
    let ath = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
             Comb(Comb(Const("read",_),_),s')),_))),_) -> s' = s
      | _ -> false) asl) in
    let ath' = REWRITE_RULE(ALL::lives) ath in
    let mth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("MEM",_),Comb(Comb(Const(",",_),Var("kssd",_)),_)),_)
          -> true
      | _ -> false) asl) in
    let alls = filter (fun th -> match concl th with
        Comb(Comb(Const("ALL",_),_),l) -> l = rand(concl mth)
      | _ -> false) (CONJUNCTS ath') in
    let negs = mapfilter (fun (_,th) -> match concl th with
        Comb(Const("~",_),Comb(Comb(Const("=",_),Var("kssd",_)),_)) -> th
      | _ -> fail()) asl in
    MAP_EVERY (fun th ->
      ASSUME_TAC(REWRITE_RULE(PAIR_EQ::negs)
        (BETA_RULE(MP (SPEC (rand(rator(concl mth)))
                   (REWRITE_RULE[GSYM ALL_MEM] th)) mth)))) alls);;

let s2n_pqss_setup_tac =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `shared_secret:int64`; `blob:num`; `scurve:int64`;
    `spkey:int64`; `kssd:int64`; `kssz:int32`; `kss:byte list`; `kg:int64`;
    `kem:int64`; `curve:int64`; `kfirst:byte`; `ksl:int16`; `mode:int32`;
    `spcurve:int64`; `spk:int64`; `cpcurve:int64`; `cpk:int64`;
    `spiana:int16`; `cpiana:int16`; `pcurve:int64`; `own:int64`;
    `qcurve:int64`; `peer:int64`; `piana:int16`; `qiana:int16`; `g:num`;
    `k:num`; `pp:byte list`; `fips:byte`; `m:num`; `h:H`;
    `cont:int64#num->num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 128 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `gkf:int64`;
    `fcf:int64`; `kcf:int64`; `eff:int64`; `cxf:int64`; `dif:int64`;
    `spf:int64`; `dvf:int64`; `cff:int64`; `ka:int64`; `kl:num`;
    `kv:num->int64->kex_obj option`; `ko:num->K`;
    `dh:num->num->byte list->byte list`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ARITH_RULE `sk + 384 = (sk + 256) + 128`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let rec first k rest acc =
      if k = 0 then acc,rest else
      let c,rest' = CONJ_PAIR rest in first (k - 1) rest' (acc @ [c]) in
    let fs,rest = first 18 th [] in
    MAP_EVERY ASSUME_TAC fs THEN S2N_TLS_CONTRACTS_TAC (el 6 fs) THEN
    STRIP_ASSUME_TAC rest) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 128):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sk + 256) + 128 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PQSS_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  s2n_pqss_nz_tac [64; 88] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]);;

let s2n_pqss_init =
    S2N_PQSS_VALS_TAC THEN
    ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
    ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
    ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
    ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
    ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
    ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
    ALLOC_PRESERVED_TAC "x23_init" `X23` THEN
    ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_PQSS_SNAPSHOT_TAC `s0:armstate` THEN s2n_pqss_kss_tac;;
let s2n_pqss_resolve t =
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = t
      then STRIP_ASSUME_TAC(MP th (ASSUME t)) else NO_TAC);;
let s2n_pqss_split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[];;
let s2n_pqss_pc_tac = S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64;
                           S2N_PQSS_ZX16; BIT_WORD_ZX; DIMINDEX_8;
                           DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; ARITH];;
let s2n_pqss_branch_tac =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let pth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhs(concl th) = pct) asl) in
    if not(is_cond(rhs(concl pth))) then failwith "s2n_pqss_branch_tac" else
    s2n_pqss_pc_tac THEN
    W(fun (asl,w) ->
      let pth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                        lhs(concl th) = pct) asl) in
      if is_cond(rhs(concl pth)) then
        let c,_ = dest_cond(rhs(concl pth)) in
        ASM_CASES_TAC c THEN s2n_pqss_pc_tac
      else ALL_TAC));;
let s2n_pqss_final_common =
    W(fun (asl,w) -> S2N_PQSS_FINAL_TAC (rand w)) THEN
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

(* ------------------------------------------------------------------------- *)
(* The writes of the secrets: the stuffer's fields from those of the blob    *)
(* after s2n_stuffer_init, and the arithmetic facts for the corollary of a   *)
(* nonempty write.                                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_pqss_swc = s2n_pqss_sim S2N_PQSS_WRITE_COR;;

let s2n_pqss_si_call k =
  let s' = mk_var("s"^string_of_int k,`:armstate`) in
  s2n_pqss_si [`word_add stackpointer (word 88):int64`; `shared_secret:int64`;
         `read (memory :> bytes(shared_secret,24)) s`; `pc:num`;
         `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
         `el:num`; `ev:num`] k THEN
  FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && lhs c = vsubst [s',`s:armstate`]
         `read (memory :> bytes(word_add stackpointer (word 88),24)) s`
    then
      if rhs c = `0` then STRIP_ASSUME_TAC(MATCH_MP S2N_PQSS_BYTES24_0 th)
      else STRIP_ASSUME_TAC(MATCH_MP S2N_PQSS_BYTES24_EQ th)
    else NO_TAC) THEN
  S2N_PQSS_SP_NORM_TAC THEN
  W(fun (asl,w) ->
    let ssf = mapfilter (fun (_,th) ->
      let c = concl th in
      if is_eq c && rand(lhs c) = s' &&
         free_in `shared_secret:int64` (lhs c) &&
         not(free_in `stackpointer:int64` (rhs c)) &&
         not(is_comb(rhs c) && is_comb(rator(rhs c)) &&
             fst(strip_comb(rhs c)) =
             `read:(armstate,int64)component->armstate->int64`)
      then th else fail()) asl in
    RULE_ASSUM_TAC(fun th ->
      if free_in `stackpointer:int64` (concl th) &&
         free_in `shared_secret:int64` (concl th)
      then REWRITE_RULE ssf th else th));;

let s2n_pqss_num_fact c =
  let ok t = not(can (find_term (fun t -> is_const t &&
                        fst(dest_const t) = "read")) t) in
  ok c &&
  (((is_binary "<" c || is_binary "<=" c) && type_of(lhand c) = `:num`) ||
   (is_eq c && type_of(lhand c) = `:num` &&
    not(can (find_term is_abs) c)) ||
   (is_neg c && is_eq(dest_neg c) && type_of(lhand(dest_neg c)) = `:num`));;

let s2n_pqss_arith_tac =
  REWRITE_TAC[VAL_WORD_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_32; DIMINDEX_64;
              ADD_CLAUSES; LE_REFL] THEN
  W(fun (asl,w) ->
    let bnds = mapfilter (fun (_,th) ->
      if s2n_pqss_num_fact(concl th) then th else fail()) asl in
    let vb = map (fun v -> ISPEC (rand v) VAL_BOUND)
      (setify(find_terms (fun t -> match t with
          Comb(Const("val",_),v) -> type_of v = `:int32` && is_var v
        | _ -> false) w)) in
    let vb' = map (REWRITE_RULE[DIMINDEX_32] o
                   CONV_RULE(ONCE_DEPTH_CONV DIMINDEX_CONV)) vb in
    let facts = map (CONV_RULE NUM_REDUCE_CONV) (bnds @ vb') in
    POP_ASSUM_LIST(K ALL_TAC) THEN MAP_EVERY ASSUME_TAC facts THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT] THEN
    ASM_ARITH_TAC);;

let s2n_pqss_sw_call3 xf k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  W(fun (asl,w) ->
    let blob = s2n_pqss_value asl `read X1:armstate->int64` s in
    let stf = `word_add stackpointer (word 88):int64` in
    let mv t = s2n_pqss_mem_value asl s t in
    let data = mv (s2n_pqss_rd64 blob)
    and size = mv (s2n_pqss_rd32 (s2n_pqss_addr blob 8))
    and bdata = mv (s2n_pqss_rd64 stf)
    and bsize = mv (s2n_pqss_rd32 (s2n_pqss_addr stf 8))
    and wc = mv (s2n_pqss_rd32 (s2n_pqss_addr stf 28))
    and hwm = mv (s2n_pqss_rd32 (s2n_pqss_addr stf 32))
    and fl = mv (s2n_pqss_rd8 (s2n_pqss_addr stf 36)) in
    let has t = exists (fun (_,th) -> concl th = t) asl in
    let nonempty = has (mk_neg(mk_eq(size,`word 0:int32`))) in
    let args = [stf; blob; data; size; bdata; bsize; wc; hwm; fl;
                xf (blob,data,size); `pc:num`; `read X30 s`; `read SP s`;
                `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                `ev:num`] in
    (if blob = `word_add conn (word 832):int64`
     then TRY(s2n_pqss_kss_bytes_tac s) else ALL_TAC) THEN
    if nonempty then
      let vths = mapfilter (fun (_,th) -> match concl th with
          Comb(Comb(Const("=",_),Comb(Const("val",_),t)),r)
            when type_of t = `:int32` && not(is_var t) &&
                 not(can (find_term (fun u -> is_const u &&
                            fst(dest_const u) = "read")) r) -> th
        | _ -> fail()) asl in
      let vl t = rhs(concl(PURE_REWRITE_CONV vths
                             (mk_comb(`val:int32->num`,t)))) in
      let fit = mk_binop `(<=):num->num->bool`
                  (mk_binop `(+):num->num->num` (vl wc) (vl size)) (vl bsize)
      and nowrap = mk_binop `(<=):num->num->bool`
                  (mk_binop `(+):num->num->num`
                     (mk_comb(`val:int64->num`,bdata)) (vl bsize))
                  `2 EXP 64` in
      SUBGOAL_THEN fit ASSUME_TAC THENL [s2n_pqss_arith_tac; ALL_TAC] THEN
      SUBGOAL_THEN nowrap ASSUME_TAC THENL
       [FIRST_ASSUM(fun th ->
          match concl th with
            Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),
                      Comb(Comb(Const(",",_),Comb(Const("val",_),a)),n)),
                 Comb(Comb(Const(",",_),z),o1))
              when a = bdata && n = vl bsize && z = `0` && o1 = `1` ->
              ACCEPT_TAC(MATCH_MP S2N_PQSS_NOWRAP th)
          | _ -> NO_TAC);
        ALL_TAC] THEN
      s2n_pqss_swc args k
    else
      s2n_pqss_sw args k THEN
      TRY(REWRITE_TAC[VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL] THEN NO_TAC));;

(* The snapshot after a call that leaves the contents of the old blocks in  *)
(* the conditional form of the new block: back to the plain form             *)

let s2n_pqss_resnap k =
  let sv = mk_var("s"^string_of_int k,`:armstate`) in
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
           Comb(Comb(Const("read",_),_),s)),c))),_)
        when s = sv && is_cond c ->
        MP_TAC(MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
                           S2N_PQSS_ALL_COND_REV) th)
    | _ -> NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; DISCH_TAC] THEN
  S2N_PQSS_SNAPSHOT_TAC sv;;

(* s2n_free_or_wipe of the empty blob of the ECDHE secret when the block of *)
(* the shared secret is live: its contents xv are given by the contents      *)
(* function of the call                                                      *)

let s2n_pqss_fw_new xv k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  W(fun (asl,w) ->
    let hh,cc = s2n_pqss_snapshot asl in
    let lth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),Comb(Var("live",_),h')),
             Comb(Comb(Const("CONS",_),_),_)) -> h' = hh
      | _ -> false) asl) in
    let blk = rand(rator(rhs(concl lth))) in
    let bq,bn = dest_pair blk in
    let c2 = vsubst [bq,`qq:int64`; bn,`nn:num`; xv,`xv:num`;
                     cc,`cc:int64#num->num`]
              `\b:int64#num. if b = (qq:int64,nn:num) then (xv:num)
                                   else (cc:int64#num->num) b` in
    let allgoal = vsubst [s,`s:armstate`; bq,`qq:int64`; bn,`nn:num`;
                          xv,`xv:num`; cc,`cc:int64#num->num`;
                          lhs(concl lth),`ll:(int64#num)list`]
      `ALL (\b. read (memory :> bytes b) (s:armstate) =
                (if b = (qq:int64,nn:num) then (xv:num)
                 else (cc:int64#num->num) b)) (ll:(int64#num)list)` in
    S2N_PQSS_SNAPSHOT_UPDATE_TAC s THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_alloc_snapshot(concl th) && rand(concl th) = s)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; WORD_ADD_0]) THEN
    SUBGOAL_THEN allgoal ASSUME_TAC THENL
     [REWRITE_TAC[lth; ALL] THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        MATCH_MP_TAC S2N_PQSS_ALL_COND THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    TRY(MP_TAC(SPECL [`word_add stackpointer (word 64):int64`; s]
                 S2N_PQSS_ZERO_BLOB) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN
          CONV_TAC(ONCE_DEPTH_CONV S2N_PQSS_SP_ADDR_CONV) THEN
          ASM_REWRITE_TAC[] THEN NO_TAC;
          STRIP_TAC]) THEN
    S2N_PQSS_SP_NORM_TAC THEN
    W(fun (asl,w) ->
      let g = s2n_pqss_mem_value asl s
                (s2n_pqss_rd8 `word_add stackpointer (word 80):int64`) in
      s2n_pqss_fw ([`word_add stackpointer (word 64):int64`; `word 0:int64`;
              `word 0:int32`; `word 0:int32`; g; hh; c2; hh] @
             s2n_pqss_fw_common) k) THEN
    s2n_pqss_resnap k);;

let s2n_pqss_fw_none k =
  W(fun (asl,w) ->
    let has t = exists (fun (_,th) -> concl th = t) asl in
    if has `~(q:int64 = word 0)` &&
       exists (fun (_,th) -> match concl th with
           Comb(Comb(Const("=",_),Comb(Var("live",_),Var("h2",_))),
                Comb(Comb(Const("CONS",_),_),_)) -> true
         | _ -> false) asl
    then s2n_pqss_fw_new `num_of_bytelist(kss:byte list)` k
    else s2n_pqss_fw_zero k);;

let s2n_pqss_none_xf (blob,data,size) =
  if blob = `word_add conn (word 832):int64`
  then mk_comb(`cont:int64#num->num`,
               mk_pair(data,mk_comb(`val:int32->num`,size)))
  else `0`;;

(* The handlers with the windows of their callees                           *)

let s2n_pqss_si_w = S2N_PQSS_WINDOWED `48` s2n_pqss_si_call;;
let s2n_pqss_sw_w xf = S2N_PQSS_WINDOWED `128` (s2n_pqss_sw_call3 xf);;
let s2n_pqss_al_w = S2N_PQSS_WINDOWED `sk + 176` s2n_pqss_al_call;;
let s2n_pqss_fw_none_w = S2N_PQSS_WINDOWED `sk + 80` s2n_pqss_fw_none;;

let s2n_pqss_run_none stops = S2N_PQSS_RUN_UNTIL_TAC (s2n_pqss_ex,
   [layout "s2n_calculate_stacktrace", s2n_pqss_cs_call;
    layout "s2n_stuffer_init", s2n_pqss_si_w;
    layout "s2n_stuffer_write", s2n_pqss_sw_w s2n_pqss_none_xf;
    layout "s2n_alloc", s2n_pqss_al_w;
    layout "s2n_free_or_wipe", s2n_pqss_fw_none_w], stops);;

(* The error paths before the computation: run to the return               *)

let rec s2n_pqss_more n = if n = 0 then ALL_TAC
                    else TRY(s2n_pqss_pc_tac THEN s2n_pqss_run_none [] THEN
                             s2n_pqss_more (n - 1));;
let s2n_pqss_epath =
  s2n_pqss_init THEN s2n_pqss_run_none [] THEN s2n_pqss_more 4 THEN
  s2n_pqss_final_common;;

(* The empty KEM secret (n = 0)                                              *)

let s2n_pqss_empty_kss_tac =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
    `LENGTH(kss:byte list) = val(word 0:int32)`)) THEN
  REWRITE_TAC[VAL_WORD_0; LENGTH_EQ_NIL] THEN DISCH_THEN SUBST_ALL_TAC THEN
  REWRITE_TAC[LENGTH; ARITH; READ_BYTELIST_EQ_BYTES;
              READ_MEMORY_BYTES_TRIVIAL; num_of_bytelist];;

(* ------------------------------------------------------------------------- *)
(* The merge point 0x8c754 of the paths (after the ECDHE secret, if any):    *)
(* the proof is split there (ENSURES_TRANS_SIMPLE) with an intermediate      *)
(* assertion that is either the state at the merge point or the final state  *)
(* (for the paths that end before it).                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_PQSS_SECRET_ECC = prove
 (`!c b kss d. s2n_pqss_secret_gcc13_O2 c b kss d =
     (if b then APPEND kss (if c then [] else d)
      else APPEND (if c then [] else d) kss)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_pqss_secret_gcc13_O2] THEN
  BOOL_CASES_TAC `c:bool` THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[APPEND; APPEND_NIL]);;

let s2n_pqss_preserve =
    S2N_PQSS_VALS_TAC THEN
    ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
    ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
    ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
    ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
    ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
    ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
    ALLOC_PRESERVED_TAC "x23_init" `X23` THEN
    ALLOC_PRESERVED_TAC "x29_init" `X29`;;

let s2n_pqss_start =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_PQSS_SNAPSHOT_TAC `s0:armstate` THEN s2n_pqss_kss_tac;;

let s2n_pqss_ecc_term =
  `(if curve = word(pc + data_s2n_ecc_curve_none):int64 then []
    else (dh:num->num->byte list->byte list) g k pp)`;;

let s2n_pqss_f754 = vsubst [s2n_pqss_ecc_term,`ee:byte list`]
 `\s:armstate.
   aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
   read PC s = word(pc + 575316) /\
   read SP s = stackpointer /\ read X29 s = stackpointer /\
   read X1 s = kem /\ read X19 s = conn /\ read X20 s = shared_secret /\
   read X21 s = kg /\ read X22 s = word_add stackpointer (word 64) /\
   read X23 s = (x23_init:int64) /\
   read (memory :> bytes64 stackpointer) s = (x29_init:int64) /\
   read (memory :> bytes64 (word_add stackpointer (word 8))) s =
   returnaddress /\
   read (memory :> bytes64 (word_add stackpointer (word 16))) s =
   (x19_init:int64) /\
   read (memory :> bytes64 (word_add stackpointer (word 24))) s =
   (x20_init:int64) /\
   read (memory :> bytes64 (word_add stackpointer (word 32))) s =
   (x21_init:int64) /\
   read (memory :> bytes64 (word_add stackpointer (word 40))) s =
   (x22_init:int64) /\
   read (memory :> bytes(shared_secret,24)) s = blob /\
   read (memory :> bytes64(word_add conn (word s2n_pqss_ckss))) s = kssd /\
   read (memory :> bytes32(word_add conn (word s2n_pqss_ckss_sz))) s =
   kssz /\
   LENGTH(kss:byte list) = val(kssz:int32) /\
   num_of_bytelist kss = (cont:int64#num->num)(kssd,val kssz) /\
   read (memory :> bytes8(word_add kg (word s2n_kem_group__send_kem_first)))
        s = kfirst /\
   read (memory :> bytes16(word_add kem
          (word s2n_kem__shared_secret_key_length))) s = ksl /\
   read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
   read (memory :> bytes64(word(pc + got_free))) s = ff /\
   read (memory :> bytes64(word(pc + got_memset))) s = msf /\
   read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
   read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
   read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled))) s =
   word 0 /\
   read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
   word(pc + s2n_mem_malloc_no_mlock_impl) /\
   read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
   word(pc + s2n_mem_free_no_mlock_impl) /\
   read (memory :> bytes8(word(pc + data_initialized))) s = word 1 /\
   read (memory :> bytes(ea,el)) s = ev /\
   (~(curve = word(pc + data_s2n_ecc_curve_none):int64) /\ g = 948
    ==> ~ALL (\b:byte. b = word 0)
             ((dh:num->num->byte list->byte list) g k pp)) /\
   ?m1 h1 ep efl.
     read (memory :> bytes(ka,kl)) s = m1 /\
     evp_kex_frame (kv:num->int64->kex_obj option) (ko:num->K) m (word 0)
                   m1 /\
     (heap_repr:H->armstate->bool) h1 s /\
     ALL (\b. read (memory :> bytes b) s = cont b)
         ((live:H->(int64#num)list) h) /\
     read (memory :> bytes64 (word_add stackpointer (word 64))) s = ep /\
     read (memory :> bytes32 (word_add stackpointer (word 72))) s =
     word(LENGTH(ee:byte list)) /\
     read (memory :> bytes32 (word_add stackpointer (word 76))) s =
     word(LENGTH ee) /\
     read (memory :> bytes8 (word_add stackpointer (word 80))) s = efl /\
     (if LENGTH ee = 0 then ep = word 0 /\ live h1 = live h
      else bit 0 efl /\ live h1 = CONS (ep,LENGTH ee) (live h) /\
           read (memory :> bytes(ep,LENGTH ee)) s = num_of_bytelist ee)`;;

let s2n_pqss_mid_split =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Comb(Comb(Const("ensures",_),_),_),r),c) ->
        let sv = `s:armstate` in
        let f = rhs(concl(BETA_CONV(mk_comb(s2n_pqss_f754,sv)))) in
        let rr = rhs(concl(BETA_CONV(mk_comb(r,sv)))) in
        let mid = mk_abs(sv,mk_disj(f,rr)) in
        MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC mid THEN
        CONJ_TAC THENL
         [MATCH_ACCEPT_TAC(S2N_PQSS_FRAME_IDEMPOT_RULE c); CONJ_TAC]
    | _ -> failwith "s2n_pqss_mid_split");;

(* The final tactic, with a step to choose the disjunct of the assertion    *)

let s2n_pqss_final_with pre =
    W(fun (asl,w) -> S2N_PQSS_FINAL_TAC (rand w)) THEN pre THEN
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

let s2n_pqss_mid_ok = s2n_pqss_final_with DISJ1_TAC THEN REWRITE_TAC[LENGTH];;
let s2n_pqss_mid_err = s2n_pqss_final_with DISJ2_TAC;;

(* The second part: from the merge point, or already at the end            *)

let s2n_pqss_tail_init =
  REWRITE_TAC[S2N_PQSS_SECRET_ECC] THEN
  ABBREV_TAC (mk_eq(`ecc:byte list`,s2n_pqss_ecc_term)) THEN
  GEN_REWRITE_TAC I [ensures] THEN BETA_TAC THEN
  X_GEN_TAC `s0:armstate` THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  ASSUME_TAC(ISPEC `s0:armstate` MAYCHANGE_STARTER) THENL
   [ALL_TAC;
    ONCE_REWRITE_TAC[eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      W(fun (asl,w) ->
        let c = rator(rator w) in
        let th = prove(list_mk_icomb "subsumed"
                         [`(=):armstate->armstate->bool`; c],
                       CONV_TAC(RAND_CONV ALLOC_FRAME_CANON_CONV) THEN
                       ALLOC_SUBSUMED_ID_TAC) in
        MATCH_MP_TAC(REWRITE_RULE[subsumed] th) THEN REFL_TAC)]];;

(* The run of the first part, to the merge point or the end                 *)

let s2n_pqss_run1 subs = S2N_PQSS_RUN_UNTIL_TAC (s2n_pqss_ex,
   [layout "s2n_calculate_stacktrace", s2n_pqss_cs_call;
    layout "s2n_stuffer_init", s2n_pqss_si_w;
    layout "s2n_stuffer_write", s2n_pqss_sw_w s2n_pqss_none_xf;
    layout "s2n_alloc", s2n_pqss_al_w;
    layout "s2n_free_or_wipe", s2n_pqss_fw_none_w] @ subs, [575316]);;

let rec s2n_pqss_more1 subs n =
  if n = 0 then ALL_TAC
  else TRY(s2n_pqss_pc_tac THEN s2n_pqss_run1 subs THEN
           s2n_pqss_more1 subs (n - 1));;

(* The bound on the lengths of the two secrets, before the split           *)

let s2n_pqss_len_tac =
  SUBGOAL_THEN (vsubst [s2n_pqss_ecc_term,`ee:byte list`]
     `LENGTH(ee:byte list) + val(kssz:int32) < 2 EXP 32`) ASSUME_TAC THENL
   [COND_CASES_TAC THENL
     [REWRITE_TAC[LENGTH; ADD_CLAUSES] THEN
      MP_TAC(ISPEC `kssz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32];
      FIRST_ASSUM(fun th ->
        if is_imp(concl th) &&
           lhand(concl th) = `~(curve = word(pc + data_s2n_ecc_curve_none):
                                        int64)`
        then MATCH_MP_TAC th else NO_TAC) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC];;

(* The block of the KEM's secret is inside the owned regions                *)

let s2n_pqss_kss_region_tac =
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

let s2n_pqss_model_th asl =
  snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Comb(Comb(Comb(Comb(Const("allocator_model",_),_),
           _),_),_),_),_) -> true | _ -> false) asl);;

let s2n_pqss_hrepr_th asl hh sv =
  snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Var("heap_repr",_),h'),s) -> h' = hh && s = sv
    | _ -> false) asl);;

(* The tail with an empty ECDHE secret (a pure KEM group, or an empty secret *)
(* of the curve)                                                             *)

let s2n_pqss_tail_empty =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `ep:int64 = word 0`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    concl th = `LENGTH(ecc:byte list) = 0`)) THEN
  REWRITE_TAC[LENGTH_EQ_NIL] THEN DISCH_THEN SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH]) THEN
  REWRITE_TAC[APPEND; APPEND_NIL; COND_ID; LENGTH] THEN
  W(fun (asl,w) ->
    let lth = snd(find (fun (_,th) -> concl th =
                `(live:H->(int64#num)list) h1 = live h`) asl) in
    let mth = s2n_pqss_model_th asl
    and hth = s2n_pqss_hrepr_th asl `h1:H` `s0:armstate` in
    ASSUME_TAC(REWRITE_RULE[lth]
      (CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ mth hth))))) THEN
  S2N_PQSS_SNAPSHOT_TAC `s0:armstate` THEN
  s2n_pqss_kss_region_tac;;

let s2n_pqss_tail_start =
  S2N_PCREL_MEMORY_TAC THEN
  ASM_CASES_TAC `LENGTH(ecc:byte list) = 0` THEN
  FIRST_X_ASSUM(fun c -> FIRST_X_ASSUM(fun th ->
    if is_cond(concl th) &&
       fst(dest_cond(concl th)) = `LENGTH(ecc:byte list) = 0`
    then STRIP_ASSUME_TAC(REWRITE_RULE[c] th) THEN ASSUME_TAC c
    else NO_TAC));;

(* The success at the end with an empty ECDHE secret                         *)

let s2n_pqss_succ_empty =
  SUBGOAL_THEN `~(kss:byte list = [])` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_REWRITE_TAC[VAL_EQ_0];
    ALL_TAC] THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; WORD_VAL] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `kssz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* The tail with a nonempty ECDHE secret: its block (ep,LENGTH ecc) is live  *)
(* in front of the live blocks of h until s2n_free_or_wipe frees it.        *)
(* ------------------------------------------------------------------------- *)

let S2N_PQSS_LIVE_CONS = prove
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

let s2n_pqss_vth = `val(word(LENGTH(ecc:byte list)):int32) = LENGTH ecc`;;

let s2n_pqss_wl_tac =
  SUBGOAL_THEN `~(word(LENGTH(ecc:byte list)):int32 = word 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_32] THEN
    FIRST_ASSUM(fun th ->
      if concl th = `LENGTH(ecc:byte list) < 2 EXP 32`
      then REWRITE_TAC[MATCH_MP MOD_LT th] else NO_TAC) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

let s2n_pqss_tail_full =
  W(fun (asl,w) ->
    let lth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),Comb(Var("live",_),Var("h1",_))),
             Comb(Comb(Const("CONS",_),_),_)) -> true
      | _ -> false) asl) in
    let mth = s2n_pqss_model_th asl
    and hth = s2n_pqss_hrepr_th asl `h1:H` `s0:armstate` in
    let th = MATCH_MP S2N_PQSS_LIVE_CONS (CONJ mth (CONJ hth lth)) in
    let notin = el 2 (CONJUNCTS th) in
    let mem = snd(find (fun (_,th) ->
      concl th = `MEM (kssd:int64,val(kssz:int32)) (live(h:H))`) asl) in
    let kd = CONV_RULE(TOP_DEPTH_CONV GEN_BETA_CONV)
      (MP (SPEC `(kssd:int64,val(kssz:int32))`
            (REWRITE_RULE[GSYM ALL_MEM] notin)) mem) in
    STRIP_ASSUME_TAC th THEN ASSUME_TAC kd) THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
   `EX (contained (ep:int64,LENGTH(ecc:byte list)))
       (regions:(int64#num)list)` THEN
  S2N_PQSS_SNAPSHOT_TAC `s0:armstate` THEN
  s2n_pqss_kss_region_tac THEN
  FIRST_ASSUM(fun th ->
    if concl th = `LENGTH(ecc:byte list) + val(kssz:int32) < 2 EXP 32`
    then ASSUME_TAC(MATCH_MP (ARITH_RULE
           `a + b < 2 EXP 32 ==> a < 2 EXP 32 /\ b + a < 2 EXP 32`) th)
    else NO_TAC) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> match concl th with
      Comb(Comb(Const("/\\",_),_),_) -> free_in `ecc:byte list` (concl th)
    | _ -> false)) THEN
  s2n_pqss_wl_tac;;

(* Freeing a block in front of the live blocks, or behind one other          *)

let S2N_PQSS_FREE_FIRST = prove
 (`!regions align heap_repr live alloc free (h:H) s p m l.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ live h = CONS (p,m) l /\ ALL (\(q,n). ~(q = p)) l
     ==> live(free h p) = l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o SPECL [`h:H`; `s:armstate`; `p:int64`] o
     CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[MEM] THEN ANTS_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC FILTER_ALL THEN ASM_REWRITE_TAC[]);;

let S2N_PQSS_FREE_SECOND = prove
 (`!regions align heap_repr live alloc free (h:H) s q n p m l.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ live h = CONS (q,n) (CONS (p,m) l) /\ ~(q = p) /\
     ALL (\(q',n'). ~(q' = p)) l
     ==> live(free h p) = CONS (q,n) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o SPECL [`h:H`; `s:armstate`; `p:int64`] o
     CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[MEM] THEN ANTS_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[CONS_11] THEN
  MATCH_MP_TAC FILTER_ALL THEN ASM_REWRITE_TAC[]);;

(* The bytes of the two writes together: the concatenation of the secrets   *)

let S2N_PQSS_NUM_OF_BYTELIST_APPEND = prove
 (`!l1 l2. num_of_bytelist (APPEND l1 l2) =
           num_of_bytelist l1 + 2 EXP (8 * LENGTH l1) * num_of_bytelist l2`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; LENGTH; num_of_bytelist; MULT_CLAUSES; EXP;
                  ADD_CLAUSES] THEN
  REWRITE_TAC[MULT_SUC; EXP_ADD] THEN ARITH_TAC);;

let S2N_PQSS_COMBINE = prove
 (`!(q:int64) n1 n2 l1 l2 s.
     LENGTH l1 = n1 /\
     read (memory :> bytes(q,n1)) s = num_of_bytelist l1 /\
     read (memory :> bytes(word_add q (word n1),n2)) s = num_of_bytelist l2
     ==> read (memory :> bytes(q,n1 + n2)) s =
         num_of_bytelist (APPEND l1 l2)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[S2N_PQSS_NUM_OF_BYTELIST_APPEND]);;

(* The contents function of the live blocks with the block of the ECDHE     *)
(* secret, and the facts for the call of s2n_alloc with it                  *)

let s2n_pqss_cont1 cc =
  vsubst [cc,`cc:int64#num->num`]
   `\b. if b = (ep:int64,LENGTH(ecc:byte list)) then num_of_bytelist ecc
        else (cc:int64#num->num) b`;;

let s2n_pqss_cont1_tac s lth cc =
  let f2 = vsubst [s,`s:armstate`; cc,`cc:int64#num->num`]
   `ALL (\b. read (memory :> bytes b) s =
             (if b = (ep:int64,LENGTH(ecc:byte list))
              then num_of_bytelist ecc else (cc:int64#num->num) b))
        (live(h:H))`
  and f3 = vsubst [s,`s:armstate`; cc,`cc:int64#num->num`]
   `ALL (\b. read (memory :> bytes b) s =
             (if b = (ep:int64,LENGTH(ecc:byte list))
              then num_of_bytelist ecc else (cc:int64#num->num) b))
        (live(h1:H))` in
  S2N_PQSS_SNAPSHOT_UPDATE_TAC s THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_alloc_snapshot(concl th) && rand(concl th) = s)) THEN
  SUBGOAL_THEN f2 ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PQSS_ALL_COND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN f3 ASSUME_TAC THENL
   [REWRITE_TAC[lth; ALL] THEN ASM_REWRITE_TAC[]; ALL_TAC];;

let s2n_pqss_lth1 asl =
  snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Const("=",_),Comb(Var("live",_),Var("h1",_))),
           Comb(Comb(Const("CONS",_),_),_)) -> true
    | _ -> false) asl);;

(* The values of the sizes: val(word(LENGTH ecc)) = LENGTH ecc, and for the  *)
(* size of the new block (with a nonempty KEM secret) its value as a sum     *)

let s2n_pqss_vsum =
  `val(word_add (kssz:int32) (word(LENGTH(ecc:byte list)))) =
   val kssz + LENGTH ecc`;;

let s2n_pqss_vns_proof =
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_32] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `LENGTH(ecc:byte list) < 2 EXP 32`
    then REWRITE_TAC[MATCH_MP MOD_LT th] else NO_TAC) THEN
  TRY(FIRST_ASSUM(fun th ->
    if concl th = `val(kssz:int32) + LENGTH(ecc:byte list) < 2 EXP 32`
    then REWRITE_TAC[MATCH_MP MOD_LT th] else NO_TAC));;

let s2n_pqss_vns_tac =
  W(fun (asl,w) ->
    let n0 = `word_add (kssz:int32) (word(LENGTH(ecc:byte list)))` in
    let has_sum = exists (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),_),_)),r) -> r = n0
      | _ -> false) asl in
    let eqs = s2n_pqss_vth :: (if has_sum then [s2n_pqss_vsum] else []) in
    MAP_EVERY (fun e -> SUBGOAL_THEN e ASSUME_TAC THENL
                          [s2n_pqss_vns_proof; ALL_TAC]) eqs);;

let s2n_pqss_vth_tac = s2n_pqss_vns_tac;;

let s2n_pqss_unvth_tac =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = s2n_pqss_vth || concl th = s2n_pqss_vsum)));;

let s2n_pqss_vth_norm_tac =
  s2n_pqss_vns_tac THEN
  W(fun (asl,w) ->
    let eqs = mapfilter (fun (_,th) ->
      if concl th = s2n_pqss_vth || concl th = s2n_pqss_vsum then th
      else fail()) asl in
    RULE_ASSUM_TAC(fun th -> if mem (concl th) (map concl eqs) then th
                             else REWRITE_RULE eqs th)) THEN
  s2n_pqss_unvth_tac;;

(* Facts ALL P (CONS (ep,n) l) as P (ep,n) and ALL P l                       *)

let s2n_pqss_split_ep_tac =
  REPEAT(FIRST_X_ASSUM(fun th -> match concl th with
      Comb(Comb(Const("ALL",_),_),
           Comb(Comb(Const("CONS",_),
                     Comb(Comb(Const(",",_),Var("ep",_)),_)),_)) ->
        STRIP_ASSUME_TAC(CONV_RULE(TOP_DEPTH_CONV GEN_BETA_CONV)
                           (REWRITE_RULE[ALL] th))
    | _ -> NO_TAC));;

(* s2n_alloc with the block of the ECDHE secret live: the size is not 0     *)

let s2n_pqss_al_ecc k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  S2N_PQSS_WREGS_TAC s THEN
  W(fun (asl,w) ->
    let hh,cc = s2n_pqss_snapshot asl in
    let n = s2n_pqss_value asl `read W1:armstate->int32` s in
    let nv = mk_comb(`val:int32->num`,n) in
    let aeq = mk_eq(list_mk_comb(`alloc:H->num->int64#H`,[hh;nv]),
                    `(q:int64,h2:H)`) in
    let ex = list_mk_exists([`q:int64`; `h2:H`],aeq) in
    let lth = s2n_pqss_lth1 asl in
    s2n_pqss_cont1_tac s lth cc THEN
    SUBGOAL_THEN (mk_neg(mk_eq(n,`word 0:int32`))) ASSUME_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ_0] THEN s2n_pqss_arith_tac; ALL_TAC] THEN
    SUBGOAL_THEN ex STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR]; ALL_TAC] THEN
    ALLOC_RESULT_TAC aeq THEN s2n_pqss_tail_norm_live THEN
    ASM_CASES_TAC `q:int64 = word 0` THEN
    s2n_pqss_al (s2n_pqss_al_args n hh (s2n_pqss_cont1 cc)) k THEN
    S2N_PQSS_RESOLVE_TAC THEN s2n_pqss_split_ep_tac THEN
    s2n_pqss_flag_tac k THEN
    s2n_pqss_resnap k THEN
    TRY(ALLOC_BLOCK_NONOVERLAPPING_TAC
         (mk_icomb(mk_icomb(`EX:(int64#num->bool)->(int64#num)list->bool`,
            mk_comb(`contained:int64#num->int64#num->bool`,
                    mk_pair(`q:int64`,nv))),
                   `regions:(int64#num)list`))) THEN
    s2n_pqss_vth_norm_tac);;

(* The bytes written: the KEM's secret, or the ECDHE secret                  *)

let s2n_pqss_tail_xf (blob,data,size) =
  if blob = `word_add conn (word 832):int64`
  then mk_comb(`cont:int64#num->num`,
               mk_pair(data,mk_comb(`val:int32->num`,size)))
  else if size = `word 0:int32` then `0`
  else `num_of_bytelist(ecc:byte list)`;;

let s2n_pqss_sw_tail k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  W(fun (asl,w) ->
    let blob = s2n_pqss_value asl `read X1:armstate->int64` s in
    if exists (fun (_,th) -> concl th = `~(LENGTH(ecc:byte list) = 0)`) asl
    then s2n_pqss_vth_tac THEN s2n_pqss_sw_w s2n_pqss_tail_xf k THEN
         s2n_pqss_unvth_tac THEN RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0])
    else s2n_pqss_sw_w s2n_pqss_tail_xf k);;

(* The bytes of the new block after the two writes, in the order of the     *)
(* group's flag (only the ECDHE secret if the KEM's secret is empty)         *)

let s2n_pqss_has_kss asl =
  exists (fun (_,th) -> free_in `kss:byte list` (concl th)) asl;;

let s2n_pqss_secret asl =
  if not(s2n_pqss_has_kss asl) then `ecc:byte list`
  else if exists (fun (_,th) -> concl th = `bit 0 (kfirst:byte)`) asl
  then `APPEND kss (ecc:byte list)` else `APPEND (ecc:byte list) kss`;;

let s2n_pqss_combine_tac s nq =
  s2n_pqss_vth_norm_tac THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; WORD_ADD_0]) THEN
  W(fun (asl,w) ->
    let kf = exists (fun (_,th) -> concl th = `bit 0 (kfirst:byte)`) asl in
    let kssn = `val(kssz:int32)` and eln = `LENGTH(ecc:byte list)` in
    let gl = vsubst [s,`s:armstate`; nq,`nq:num`; s2n_pqss_secret asl,
                     `ll:byte list`]
      `read (memory :> bytes(q:int64,nq)) (s:armstate) = num_of_bytelist ll` in
    if not(s2n_pqss_has_kss asl) then
      SUBGOAL_THEN gl ASSUME_TAC THENL
       [SUBGOAL_THEN (mk_eq(nq,eln)) SUBST1_TAC THENL
         [s2n_pqss_arith_tac; ASM_REWRITE_TAC[]];
        ALL_TAC]
    else
    let n1,n2 = if kf then kssn,eln else eln,kssn in
    let sumt = mk_binop `(+):num->num->num` n1 n2 in
    SUBGOAL_THEN gl ASSUME_TAC THENL
     [SUBGOAL_THEN (mk_eq(nq,sumt)) SUBST1_TAC THENL
       [s2n_pqss_arith_tac; ALL_TAC] THEN
      MATCH_MP_TAC S2N_PQSS_COMBINE THEN
      FIRST_ASSUM(fun th -> if concl th =
          `num_of_bytelist kss = (cont:int64#num->num)(kssd,val(kssz:int32))`
        then REWRITE_TAC[th] else NO_TAC) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]);;

(* The empty KEM secret with a nonempty ECDHE secret                         *)

let s2n_pqss_kss0_tac =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `kssz:int32 = word 0`)) THEN
  FIRST_ASSUM(MP_TAC o check (fun th ->
    concl th = `LENGTH(kss:byte list) = val(word 0:int32)`)) THEN
  REWRITE_TAC[VAL_WORD_0; LENGTH_EQ_NIL] THEN DISCH_THEN SUBST_ALL_TAC THEN
  REWRITE_TAC[APPEND; APPEND_NIL; COND_ID];;

(* s2n_free_or_wipe of the blob of the ECDHE secret when its block is live: *)
(* the block is freed; the block of the shared secret, if it is live, has   *)
(* the bytes of the two secrets                                             *)

let s2n_pqss_fw_ecc k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  W(fun (asl,w) ->
    if not(exists (fun (_,th) ->
             concl th = `~(LENGTH(ecc:byte list) = 0)`) asl)
    then s2n_pqss_fw_none k else
    let hh,cc = s2n_pqss_snapshot asl in
    let lhh = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),Comb(Var("live",_),h')),
             Comb(Comb(Const("CONS",_),_),_)) -> h' = hh
      | _ -> false) asl) in
    let blk,rest = dest_cons(rhs(concl lhh)) in
    let fh = list_mk_comb(`free:H->int64->H`,[hh;`ep:int64`]) in
    let wl = `word(LENGTH(ecc:byte list)):int32` in
    let mth = s2n_pqss_model_th asl in
    let notin = snd(find (fun (_,th) -> aconv (concl th)
                  `ALL (\(q:int64,m:num). ~(q = ep))
                       ((live:H->(int64#num)list) h)`) asl) in
    let g = s2n_pqss_mem_value asl s
              (s2n_pqss_rd8 `word_add stackpointer (word 80):int64`) in
    let common c =
      s2n_pqss_vth_tac THEN
      s2n_pqss_fw ([`word_add stackpointer (word 64):int64`; `ep:int64`;
                    wl; wl; g; hh; c; fh] @ s2n_pqss_fw_common) k THEN
      s2n_pqss_unvth_tac in
    if fst(dest_pair blk) = `ep:int64` then
      (* no new block: the ECDHE block is in front *)
      S2N_PQSS_SNAPSHOT_UPDATE_TAC s THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_alloc_snapshot(concl th) && rand(concl th) = s)) THEN
      W(fun (asl,w) ->
        let hth = s2n_pqss_hrepr_th asl hh s in
        ASSUME_TAC(MATCH_MP S2N_PQSS_FREE_FIRST
          (CONJ mth (CONJ hth (CONJ lhh notin))))) THEN
      common cc
    else
      let bq,bn = dest_pair blk in
      let c2 = vsubst [bq,`qq:int64`; bn,`nn:num`;
                       cc,`cc:int64#num->num`;
                       s2n_pqss_secret asl,`ll:byte list`]
        `\b:int64#num. if b = (qq:int64,nn:num)
                       then num_of_bytelist(ll:byte list)
                       else (cc:int64#num->num) b` in
      s2n_pqss_combine_tac s bn THEN
      S2N_PQSS_SNAPSHOT_UPDATE_TAC s THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        is_alloc_snapshot(concl th) && rand(concl th) = s)) THEN
      W(fun (asl,w) ->
        let hth = s2n_pqss_hrepr_th asl hh s in
        let qne = snd(find (fun (_,th) ->
                    concl th = `~(ep:int64 = q)`) asl) in
        let qne' = MATCH_MP (MESON[] `~(a:int64 = b) ==> ~(b = a)`) qne in
        ASSUME_TAC(MATCH_MP S2N_PQSS_FREE_SECOND
          (CONJ mth (CONJ hth (CONJ lhh (CONJ qne' notin)))))) THEN
      common c2 THEN
      s2n_pqss_resnap k);;

(* The run of the tail with a nonempty ECDHE secret                          *)

let s2n_pqss_run_tail stops = S2N_PQSS_RUN_UNTIL_TAC (s2n_pqss_ex,
   [layout "s2n_calculate_stacktrace", s2n_pqss_cs_call;
    layout "s2n_stuffer_init", s2n_pqss_si_w;
    layout "s2n_stuffer_write", s2n_pqss_sw_tail;
    layout "s2n_alloc", S2N_PQSS_WINDOWED `sk + 176` s2n_pqss_al_ecc;
    layout "s2n_free_or_wipe", S2N_PQSS_WINDOWED `sk + 80` s2n_pqss_fw_ecc],
   stops);;

(* The success at the end with a nonempty ECDHE secret                       *)

let s2n_pqss_succ_full =
  W(fun (asl,w) ->
    let sec = s2n_pqss_secret asl in
    let nq = if s2n_pqss_has_kss asl
             then `val(kssz:int32) + LENGTH(ecc:byte list)`
             else `LENGTH(ecc:byte list)` in
    let lt = mk_eq(mk_comb(`LENGTH:byte list->num`,sec),nq) in
    SUBGOAL_THEN lt ASSUME_TAC THENL
     [REWRITE_TAC[LENGTH_APPEND] THEN
      TRY(FIRST_ASSUM(fun th ->
        if concl th = `LENGTH(kss:byte list) = val(kssz:int32)`
        then REWRITE_TAC[th] else NO_TAC)) THEN
      ARITH_TAC;
      ALL_TAC]) THEN
  SUBGOAL_THEN `~(ecc:byte list = [])` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  TRY(FIRST_ASSUM(fun th ->
    if concl th = `~(ep:int64 = q)`
    then ASSUME_TAC(MATCH_MP (MESON[] `~(a:int64 = b) ==> ~(b = a)`) th)
    else NO_TAC)) THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; APPEND_EQ_NIL; FILTER] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_SIMP_TAC[FILTER_ALL] THEN
  REWRITE_TAC[WORD_ADD; WORD_VAL] THEN
  W(fun (asl,w) ->
    let nf = mapfilter (fun (_,th) ->
      if s2n_pqss_num_fact(concl th) then th else fail()) asl in
    MAP_EVERY MP_TAC nf THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The hybrid groups up to the merge point: the parameters of the own and    *)
(* the peer's ECDHE keys by the mode, and the call of                        *)
(* s2n_ecc_evp_compute_shared_secret_from_params with its outcomes.          *)
(* ------------------------------------------------------------------------- *)

(* The equations of the parameters of the keys, by the case of the mode     *)

let s2n_pqss_mode_tac =
  W(fun (asl,w) ->
    let c = snd(find (fun (_,th) ->
              concl th = `mode:int32 = word 1` ||
              concl th = `~(mode:int32 = word 1)`) asl) in
    REPEAT(FIRST_X_ASSUM(fun th ->
      match concl th with
        Comb(Comb(Const("=",_),Var(_,_)),r)
          when is_cond r && fst(dest_cond r) = `mode:int32 = word 1` ->
          SUBST_ALL_TAC(REWRITE_RULE[c] th)
      | _ -> NO_TAC)));;

(* A blob all of whose fields are zero, from either form                     *)

let S2N_PQSS_ZERO_OR = prove
 (`!(b:int64) s.
     read (memory :> bytes(b,24)) s = 0 \/
     read (memory :> bytes64 b) s = word 0 /\
     read (memory :> bytes32(word_add b (word 8))) s = word 0 /\
     read (memory :> bytes32(word_add b (word 12))) s = word 0 /\
     read (memory :> bytes8(word_add b (word 16))) s = word 0
     ==> read (memory :> bytes64 b) s = word 0 /\
         read (memory :> bytes32(word_add b (word 8))) s = word 0 /\
         read (memory :> bytes32(word_add b (word 12))) s = word 0 /\
         read (memory :> bytes8(word_add b (word 16))) s = word 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_PQSS_BYTES24_0 THEN ASM_REWRITE_TAC[]);;

(* The curves of the keys against the stack window of the callee            *)

let s2n_pqss_win_impl_tac cvs =
  MAP_EVERY (fun cv ->
    let ant = mk_neg(mk_eq(cv,`word 0:int64`)) in
    let gl = mk_imp(ant,
      vsubst [cv,`cv:int64`]
       `nonoverlapping_modulo (2 EXP 64) (val(cv:int64),2)
          (val(word_sub stackpointer (word 16):int64),16)`) in
    SUBGOAL_THEN gl ASSUME_TAC THENL
     [DISCH_TAC THEN
      FIRST_ASSUM(fun th ->
        if is_imp(concl th) && lhand(concl th) = ant &&
           not(is_imp(rand(concl th)))
        then ASSUME_TAC(MP th (ASSUME ant)) else NO_TAC) THEN
      NONOVERLAPPING_TAC;
      ALL_TAC]) cvs;;

(* The arguments of the call                                                *)

let s2n_pqss_fp_args (pcv,ownv,qcv,peerv,pia,qia) mv hh cc =
  [`read X0 s`; `read X1 s`; `word_add stackpointer (word 64):int64`; `0`;
   pcv; ownv; qcv; peerv; pia; qia; `g:num`; `k:num`; `pp:byte list`;
   `fips:byte`; mv; hh; cc; `pc:num`; `read X30 s`; `read SP s`;
   `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
   `fm:int64`; `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`;
   `gkf:int64`; `fcf:int64`; `kcf:int64`; `eff:int64`; `cxf:int64`;
   `dif:int64`; `spf:int64`; `dvf:int64`; `cff:int64`; `ka:int64`; `kl:num`;
   `kv:num->int64->kex_obj option`; `ko:num->K`;
   `dh:num->num->byte list->byte list`; `tlsb:int64`; `ea:int64`; `el:num`;
   `ev:num`];;

let s2n_pqss_dhlen = `LENGTH((dh:num->num->byte list->byte list) g k pp)`;;

(* The call, and its outcomes split and resolved                            *)

let s2n_pqss_fp_h vars null k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let s' = mk_var("s"^string_of_int k,`:armstate`) in
  let x0 = mk_comb(`read X0:armstate->int64`,s') in
  let pcv,ownv,qcv,peerv,pia,qia = vars in
  let rd16 c =
    vsubst [c,`c:int64`] `read (memory :> bytes16 c) (s:armstate)` in
  let vars' = if null then pcv,ownv,qcv,peerv,rd16 pcv,rd16 qcv else vars in
  s2n_pqss_zero_blob_tac THEN
  W(fun (asl,w) ->
    let hh,cc = s2n_pqss_snapshot asl in
    let mv = s2n_pqss_value asl `read (memory :> bytes(ka:int64,kl:num))` s in
    s2n_pqss_fp (s2n_pqss_fp_args vars' mv hh cc) k) THEN
  S2N_PQSS_SP_NORM_TAC THEN
  (* the errors before the computation: the blob is unchanged *)
  TRY(FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_PQSS_BYTES24_0 o
        check (fun th -> concl th = vsubst [s',`s:armstate`]
          `read (memory :> bytes(word_add stackpointer (word 64),24))
                (s:armstate) = 0`))) THEN
  W(fun (asl,w) ->
    if not(exists (fun (_,th) -> is_cond(concl th) &&
                    fst(dest_cond(concl th)) = mk_eq(x0,`word 0:int64`)) asl)
    then ALL_TAC else
    ASM_CASES_TAC (mk_eq(x0,`word 0:int64`)) THEN
    FIRST_X_ASSUM(fun c -> FIRST_X_ASSUM(fun th ->
      if is_cond(concl th) &&
         fst(dest_cond(concl th)) = mk_eq(x0,`word 0:int64`)
      then
        let th' = REWRITE_RULE[c] th in
        let th'' =
          try let a,rest = CONJ_PAIR th' in
              let b,d = CONJ_PAIR rest in
              if is_disj(concl d)
              then CONJ a (CONJ b (MATCH_MP S2N_PQSS_ZERO_OR d))
              else th'
          with Failure _ -> th' in
        STRIP_ASSUME_TAC th'' THEN ASSUME_TAC c
      else NO_TAC)) THEN
    W(fun (asl,w) ->
      if exists (fun (_,th) -> concl th = mk_eq(x0,`word 0:int64`)) asl then
        (* the success: the cases of the length of the secret *)
        ASM_CASES_TAC (mk_eq(s2n_pqss_dhlen,`0`)) THEN
        FIRST_X_ASSUM(fun c -> FIRST_X_ASSUM(fun th ->
          if is_cond(concl th) &&
             fst(dest_cond(concl th)) = mk_eq(s2n_pqss_dhlen,`0`)
          then STRIP_ASSUME_TAC(REWRITE_RULE[c] th) THEN ASSUME_TAC c
          else NO_TAC)) THEN
        W(fun (asl,w) ->
          if exists (fun (_,th) ->
                       concl th = mk_eq(s2n_pqss_dhlen,`0`)) asl then
            FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
              concl th = `p:int64 = word 0`)) THEN
            RULE_ASSUM_TAC(fun th ->
              if concl th = mk_eq(s2n_pqss_dhlen,`0`) then th
              else REWRITE_RULE[ASSUME(mk_eq(s2n_pqss_dhlen,`0`))] th)
          else
            let fl = vsubst [s',`s:armstate`]
              `read (memory :> bytes8(word_add stackpointer (word 80)))
                    (s:armstate)` in
            ABBREV_TAC(mk_eq(`efl:byte`,fl)) THEN
            FIRST_X_ASSUM(STRIP_ASSUME_TAC o
              REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o
              check (fun th -> match concl th with
                Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
                  Comb(Comb(Const(":>",_),_),Comb(Const("bytelist",_),_))),_)),
                  _) -> true
              | _ -> false)))
      else ALL_TAC)) THEN
  TRY(FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_PQSS_BYTES24_0 o
        check (fun th -> concl th = vsubst [s',`s:armstate`]
          `read (memory :> bytes(word_add stackpointer (word 64),24))
                (s:armstate) = 0`))) THEN
  S2N_PQSS_SP_NORM_TAC;;

(* The first part for the hybrid groups, in one case of the mode           *)

let s2n_pqss_run1h vars null =
  s2n_pqss_run1 [layout "s2n_ecc_evp_compute_shared_secret_from_params",
           s2n_pqss_fp_h vars null];;

let rec s2n_pqss_more1h vars null n =
  if n = 0 then ALL_TAC
  else TRY(s2n_pqss_pc_tac THEN s2n_pqss_run1h vars null THEN
           s2n_pqss_more1h vars null (n - 1));;

let s2n_pqss_fin1 =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let pth = snd(find (fun (_,th) -> is_eq(concl th) &&
                                      lhs(concl th) = pct) asl) in
    if rhs(concl pth) = `word(pc + 575316):int64`
    then s2n_pqss_mid_ok else s2n_pqss_mid_err);;

let s2n_pqss_hyb_mode vars =
  let pcv,ownv,qcv,peerv,pia,qia = vars in
  let z v = mk_eq(v,`word 0:int64`) in
  let d = list_mk_disj [z pcv; z ownv; z qcv; z peerv] in
  ASM_CASES_TAC d THENL
   [s2n_pqss_win_impl_tac [pcv; qcv] THEN s2n_pqss_start THEN
    s2n_pqss_run1h vars true THEN s2n_pqss_more1h vars true 4 THEN
    s2n_pqss_mid_err;
    RULE_ASSUM_TAC(REWRITE_RULE[DE_MORGAN_THM]) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th ->
      concl th =
      mk_conj(mk_neg(z pcv),
              mk_conj(mk_neg(z ownv),
                      mk_conj(mk_neg(z qcv),mk_neg(z peerv)))))) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && not(is_forall(concl th)) then
        FIRST_ASSUM(fun ath ->
          if concl ath = lhand(concl th) then STRIP_ASSUME_TAC(MP th ath)
          else NO_TAC)
      else NO_TAC)) THEN
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && is_conj(lhand(concl th)) &&
         lhand(concl th) = mk_conj(mk_neg(z ownv),mk_neg(z peerv))
      then STRIP_ASSUME_TAC(MP th (CONJ (ASSUME(mk_neg(z ownv)))
                                        (ASSUME(mk_neg(z peerv)))))
      else NO_TAC) THEN
    ASM_CASES_TAC (mk_eq(qia,pia)) THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN s2n_pqss_start THEN
      s2n_pqss_run1h (pcv,ownv,qcv,peerv,pia,pia) false THEN
      s2n_pqss_more1h (pcv,ownv,qcv,peerv,pia,pia) false 4 THEN s2n_pqss_fin1;
      s2n_pqss_start THEN s2n_pqss_run1h vars false THEN
      s2n_pqss_more1h vars false 4 THEN s2n_pqss_mid_err]];;

let s2n_pqss_part1_hyb =
  ASM_CASES_TAC `mode:int32 = word 1` THEN s2n_pqss_mode_tac THENL
   [s2n_pqss_hyb_mode (`cpcurve:int64`,`cpk:int64`,`spcurve:int64`,`spk:int64`,
                 `cpiana:int16`,`spiana:int16`);
    s2n_pqss_hyb_mode (`spcurve:int64`,`spk:int64`,`cpcurve:int64`,`cpk:int64`,
                 `spiana:int16`,`cpiana:int16`)];;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_COMPUTE_PQ_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_COMPUTE_PQ_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  s2n_pqss_setup_tac THEN
  (* the NULL and safety checks *)
  s2n_pqss_split `conn:int64 = word 0` THENL [s2n_pqss_epath; ALL_TAC] THEN
  s2n_pqss_resolve `~(conn:int64 = word 0)` THEN
  s2n_pqss_cnz_tac [240; 160; 264] THEN
  s2n_pqss_split `scurve:int64 = word 0` THENL [ALL_TAC; s2n_pqss_epath] THEN
  s2n_pqss_split `spkey:int64 = word 0` THENL [ALL_TAC; s2n_pqss_epath] THEN
  s2n_pqss_split `kssd:int64 = word 0` THENL [s2n_pqss_epath; ALL_TAC] THEN
  s2n_pqss_resolve `~(kssd:int64 = word 0)` THEN
  s2n_pqss_split `kg:int64 = word 0` THENL [s2n_pqss_epath; ALL_TAC] THEN
  s2n_pqss_resolve `~(kg:int64 = word 0)` THEN
  s2n_pqss_split `kem:int64 = word 0` THENL [s2n_pqss_epath; ALL_TAC] THEN
  s2n_pqss_resolve `~(kem:int64 = word 0)` THEN
  (* the split at the merge point *)
  s2n_pqss_preserve THEN s2n_pqss_len_tac THEN s2n_pqss_mid_split THENL
   [(* up to the merge point: a pure KEM group, or a hybrid group *)
    s2n_pqss_split `curve:int64 = word(pc + data_s2n_ecc_curve_none)` THENL
     [s2n_pqss_start THEN s2n_pqss_run1 [] THEN s2n_pqss_more1 [] 3 THEN
      s2n_pqss_zero_blob_tac THEN s2n_pqss_mid_ok;
      s2n_pqss_part1_hyb];
    (* from the merge point: an empty ECDHE secret, or not *)
    s2n_pqss_tail_init THEN s2n_pqss_tail_start THENL
     [s2n_pqss_tail_empty THEN s2n_pqss_run_none [] THEN
      TRY s2n_pqss_zero_blob_tac THEN
      ASM_CASES_TAC `kssz:int32 = word_zx(ksl:int16)` THENL
       [s2n_pqss_pc_tac THEN
        FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> concl th =
          `kssz:int32 = word_zx(ksl:int16)`)) THEN
        s2n_pqss_run_none [] THENL
         [s2n_pqss_branch_tac THEN s2n_pqss_run_none [] THEN
          s2n_pqss_final_common THEN s2n_pqss_empty_kss_tac;
          s2n_pqss_run_none [] THEN s2n_pqss_final_common;
          s2n_pqss_branch_tac THEN s2n_pqss_run_none [] THEN
          s2n_pqss_final_common THEN s2n_pqss_succ_empty];
        s2n_pqss_pc_tac THEN s2n_pqss_run_none [] THEN
        s2n_pqss_final_common];
      s2n_pqss_tail_full THEN s2n_pqss_run_tail [] THEN
      ASM_CASES_TAC `kssz:int32 = word_zx(ksl:int16)` THENL
       [s2n_pqss_pc_tac THEN
        FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> concl th =
          `kssz:int32 = word_zx(ksl:int16)`)) THEN
        ASM_CASES_TAC `kssz:int32 = word 0` THENL
         [s2n_pqss_kss0_tac THEN s2n_pqss_run_tail [] THENL
           [s2n_pqss_final_common;
            s2n_pqss_branch_tac THEN s2n_pqss_run_tail [] THEN
            s2n_pqss_final_common THEN s2n_pqss_succ_full];
          s2n_pqss_run_tail [] THENL
           [s2n_pqss_final_common;
            s2n_pqss_branch_tac THEN s2n_pqss_run_tail [] THEN
            s2n_pqss_final_common THEN s2n_pqss_succ_full]];
        s2n_pqss_pc_tac THEN s2n_pqss_run_tail [] THEN
        s2n_pqss_final_common]]]);;
