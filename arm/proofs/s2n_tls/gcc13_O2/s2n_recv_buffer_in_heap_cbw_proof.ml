(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_recv_buffer_in_heap_cbw_spec.ml: the          *)
(* statement of s2n_recv_buffer_in_heap_spec.ml for a receive callback whose *)
(* contract is at a stack window cbw of at least 256 bytes (the environments *)
(* of the callers give such windows), with the stack window skh + 192 + cbw  *)
(* in place of skh + 448. The case cbw = 256 is the committed statement.     *)
(*                                                                           *)
(* The proof is that of s2n_recv_buffer_in_heap_proof.ml, whose helpers (the *)
(* prefix S2N_RBH_ there) are copied here with the prefix S2N_RBC_. The      *)
(* paths are split before the simulation by the shape of buffer_in and by    *)
(* the tests of the code:                                                    *)
(*                                                                           *)
(*  - shape A (no data), the allocation fails: the call of                   *)
(*    s2n_stuffer_resize_if_empty gives S2N_ERR_ALLOC and the function       *)
(*    returns -1;                                                            *)
(*  - shape A, the allocation gives the block p: msz = 0 (returns 0 at once) *)
(*    or msz <> 0, when the 16384 bytes of the new block have the room and   *)
(*    s2n_read_in_bytes receives into it;                                    *)
(*  - shape B (an owned block), msz <= wc - rc (returns 0), or msz > wc - rc *)
(*    and the bytes fit after the read cursor (s2n_read_in_bytes), or they   *)
(*    do not and s2n_stuffer_shift moves the unread bytes first.             *)
(*                                                                           *)
(* The call of s2n_stuffer_resize_if_empty goes through the heap tactics of  *)
(* utils/alloc_call.ml, as in the committed proof (the snapshot of the       *)
(* allocator survives the writes of the callees to the block of buffer_in by *)
(* ASSIGNS_IN_BLOCK; in shape B the unread bytes of the block are carried in *)
(* the guard form of their contents).                                        *)
(*                                                                           *)
(* The window cbw is written 256 + d (from 256 <= cbw), so that the numerals *)
(* of the committed proof stay. S2N_RBC_CORE_STMT is the committed statement *)
(* with the contract of the callback at 256 + d, the variable d and the      *)
(* hypothesis d <= skh, and S2N_RBC_CORE its theorem, in which skh is the    *)
(* window of the allocator and the region of the stack is (word_sub          *)
(* stackpointer (word skh),skh + 448), with the frame of 48 bytes of the     *)
(* function and the window of 400 bytes of the committed callee at its top   *)
(* (the proof addresses it from the stack pointer of the call minus 448, as  *)
(* the committed one). The window 144 + (256 + d) of s2n_read_in_bytes (the  *)
(* statement of s2n_read_in_bytes_fair_cbw_spec.ml), below the frame, is the *)
(* part (word_sub stackpointer (word d),d + 400) of the region, as d <= skh: *)
(* S2N_RBC_SIM_TAC writes the window of the callee in that form,             *)
(* NONOVERLAPPING_TAC compares it with the other regions using d <= skh      *)
(* among the assumptions, and S2N_RBC_CONT gives the containment in the      *)
(* region that the subsumption of its frame needs (S2N_RBC_SUBSUMED_TAC is   *)
(* ALLOC_SUBSUMED_TAC with it). Those are the only changes in the paths.     *)
(*                                                                           *)
(* The theorem of the statement follows from the core with skh + d in place  *)
(* of skh: the contracts of malloc and free for skh give those for skh + d   *)
(* (S2N_SKM_MALLOC and S2N_SKM_FREE of s2n_skmono_proof.ml), and (skh + d) + *)
(* 448 = skh + 192 + (256 + d).                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_buffer_in_heap_cbw_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_in_bytes_fair_cbw_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_skmono_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_RBC_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_recv_buffer_in"];;

(* ------------------------------------------------------------------------- *)
(* The statement for the window cbw = 256 + d of the callback and the        *)
(* allocator window skh (that of the statement of the file                   *)
(* s2n_recv_buffer_in_heap_spec.ml, with 256 + d in place of 256 in the      *)
(* contract of the callback and the hypothesis d <= skh).                    *)
(* ------------------------------------------------------------------------- *)

let S2N_RBC_CORE_STMT =
  let stmt = S2N_RECV_BUFFER_IN_HEAP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let vs,bod = strip_forall stmt in
  let hyp,ens = dest_imp bod in
  let hcs = map (fun t ->
    if is_imp t && lhand t = `~(recvf:int64 = word 0)` then
      rfc_map (fun u -> u = `256`) (fun _ -> `256 + d`) t
    else t) (conjuncts hyp) in
  list_mk_forall(vs @ [`d:num`],
    mk_imp(list_mk_conj (hcs @ [`d <= skh`]),ens));;

let () =
  if frees S2N_RBC_CORE_STMT <> [] then failwith "S2N_RBC_CORE_STMT";;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_quic_write_handshake_message_proof.ml. SUB_TAC_H takes a hook,  *)
(* a tactic run after the call on its final state, before the snapshot of    *)
(* the allocator is taken.                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_RBC_FRAME_SPLIT_CONV =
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
    let is_mc c = match c with
        Comb(Const("MAYCHANGE",_),_) -> true | _ -> false in
    let m = match suf with
        [d] -> d
      | _ ->
        (match rev suf with
           (Comb(Const("MAYCHANGE",_) as mc,
                 Comb(Comb(Const("MAP",_),_) as mf,rl)))::rest_rev
             when rest_rev <> [] && forall is_mc rest_rev ->
             let bs = flat(map (fun c ->
                        map (fun c' -> rand(rand c')) (dest_list(rand c)))
                        (rev rest_rev)) in
             mk_comb(mc,mk_comb(mf,itlist mk_cons bs rl))
         | _ -> failwith "FRAME_SPLIT_CONV: unexpected memory part") in
    let th_m = if m = s then REFL s else TRANS (canon s) (SYM(canon m)) in
    TRANS th_split (AP_TERM (rator(rhs(concl th_split))) th_m);;

let S2N_RBC_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_RBC_FRAME_SPLIT_CONV tm in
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

let S2N_RBC_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_RBC_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_RBC_STACK_BOUND = prove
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

let S2N_RBC_STACK_NORM_CONV =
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

(* ------------------------------------------------------------------------- *)
(* Writes inside a live block. ALLOC_SNAPSHOT_ASSIGNS keeps a snapshot over  *)
(* a write of a whole live block, or of a range outside the owned regions;   *)
(* the copy of the bytes of the stuffer into the blob after s2n_realloc      *)
(* writes a part of a live block. ASSIGNS_IN_BLOCK keeps the snapshot over a *)
(* write of a range contained in some live block of its state and disjoint   *)
(* from its blocks, and SNAPSHOT_FRAME_TAC, SNAPSHOT_UPDATE_TAC and          *)
(* FINAL_STATE_TAC are ALLOC_SNAPSHOT_FRAME_TAC, ALLOC_SNAPSHOT_UPDATE_TAC   *)
(* and ALLOC_FINAL_STATE_TAC with that case added; it needs the facts        *)
(* EX (contained (a,k)) (live h) and ALL (nonoverlapping (a,k)) blocks among *)
(* the assumptions, for the range (a,k) of the frame.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_RBC_ASSIGNS_IN_BLOCK = prove
 (`!regions align heap_repr live alloc free (h:H) blocks cont.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\b. EX (contained b) regions) blocks
     ==> !a k. EX (contained (a,k)) (live h) /\
               ALL (nonoverlapping (a,k)) blocks
               ==> !s s'. alloc_snapshot heap_repr h blocks cont s /\
                          ASSIGNS (memory :> bytes(a,k)) s s'
                          ==> alloc_snapshot heap_repr h blocks cont s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN
  DISCH_THEN(CHOOSE_THEN (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC ALLOC_SNAPSHOT_FRAME THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
  MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
  REWRITE_TAC[bytes8] THEN MATCH_MP_TAC ORTHOGONAL_MEMORY_BYTES THEN
  ASM_MESON_TAC[EX_CONTAINED_NONOVERLAPPING; NONOVERLAPPING_SYM]);;

let S2N_RBC_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and th0' = SPEC_ALL S2N_RBC_ASSIGNS_IN_BLOCK
  and bytes_comp rg =
    mk_binop `(:>):(armstate,int64->byte)component->
                   ((int64->byte),num)component->(armstate,num)component`
             `memory:(armstate,int64->byte)component`
             (mk_comb(`bytes:int64#num->((int64->byte),num)component`,rg)) in
  W(fun (asl,w) ->
    let s,bod = dest_forall w in
    let s',bod' = dest_forall bod in
    let snap = lhand(lhand bod') in
    let inst = term_match [] pat snap in
    let th1 = INSTANTIATE inst th0 and th1' = INSTANTIATE inst th0' in
    let hr = rand(rator(rator(rator(rator snap)))) in
    let model_th = snd(find (is_allocator_model hr o concl o snd) asl) in
    let regions = rand(rator(rator(rator(rator(rator(concl model_th)))))) in
    let ant2 = vsubst [regions,`regions:(int64#num)list`]
                      (rand(lhand(concl th1))) in
    let blocks_th = snd(find (fun (_,th) -> aconv (concl th) ant2) asl) in
    let sth = MATCH_MP th1 (CONJ model_th blocks_th) in
    let orth_th = CONJUNCT1 sth and mem_th = CONJUNCT2 sth in
    let mem_th' = MATCH_MP th1' (CONJ model_th blocks_th) in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let mem_side_tac' =
      CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE (ASM_REWRITE_TAC[EX] THEN NO_TAC) ORELSE
       ALL_NONOVERLAPPING_TAC) in
    let mem_tac =
      (MATCH_MP_TAC mem_th THEN mem_side_tac) ORELSE
      (MATCH_MP_TAC mem_th' THEN mem_side_tac') in
    let leaf_tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
      | Comb(Const("ASSIGNS",_),c) ->
          (match (try Some(memory_range_of c) with Failure _ -> None) with
             Some rg ->
               (if c = bytes_comp rg
                then mem_tac
                else MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
                     EXISTS_TAC
                      (mk_icomb(`ASSIGNS:(armstate,num)component->
                                         armstate->armstate->bool`,
                                bytes_comp rg)) THEN
                     REWRITE_TAC[ETA_AX] THEN
                     CONJ_TAC THENL [SUBSUMED_ASSIGNS_TAC; mem_tac]) g
           | None ->
             (MATCH_MP_TAC orth_th THEN
              CONV_TAC ORTHOGONAL_COMPONENTS_CONV) g)
      | _ -> failwith "SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_RBC_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_RBC_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

(* ------------------------------------------------------------------------- *)
(* The window of s2n_read_in_bytes below the frame, 144 + (256 + d) bytes    *)
(* below the stack pointer of the call, is the part                          *)
(* (word_sub sp (word d),d + 400) of the region (word_sub sp (word skh),     *)
(* skh + 448) of the caller when d <= skh and the region does not wrap       *)
(* around the address space. S2N_RBC_SUBSUMED_TAC is ALLOC_SUBSUMED_TAC of   *)
(* utils/alloc_call.ml with that containment added (ALLOC_CONTAINED_TAC does *)
(* not compare windows of two sizes).                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_RBC_ARITH144 = prove
 (`!d. 144 + (256 + d) = d + 400`, ARITH_TAC);;

let S2N_RBC_WORD_SUB = prove
 (`!sp:int64 d skh.
     d <= skh
     ==> word_sub (word_sub sp (word d)) (word_sub sp (word skh)) =
         word(skh - d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word(skh - d):int64 = word_sub (word skh) (word d)`
  SUBST1_TAC THENL
   [REWRITE_TAC[WORD_SUB] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC WORD_RULE);;

let S2N_RBC_CONT = prove
 (`!sp:int64 d skh.
     d <= skh /\ skh + 448 <= 2 EXP 64
     ==> contained (word_sub sp (word d),d + 400)
                   (word_sub sp (word skh),skh + 448)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  ASM_SIMP_TAC[S2N_RBC_WORD_SUB; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(skh - d) MOD 2 EXP 64 = skh - d` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_RBC_CONTAINED_TAC =
  MATCH_MP_TAC S2N_RBC_CONT THEN ASM_REWRITE_TAC[] THEN NO_TAC;;

(* ALLOC_SUBSUMED_LEAF_TAC and ALLOC_SUBSUMED_TAC of alloc_call.ml, with the *)
(* containment of the window of the callee added                             *)

let S2N_RBC_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (S2N_RBC_CONTAINED_TAC ORELSE ALLOC_CONTAINED_TAC) in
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

let S2N_RBC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_RBC_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;


let S2N_RBC_FINAL_STATE_TAC sv =
  S2N_RBC_IDEMPOT_TAC THEN
  S2N_RBC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_RBC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_RBC_SNAPSHOT_TAC sv =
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

let S2N_RBC_SIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_RBC_SUB_TAC_H (hook:term->tactic) (execth,subth) =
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
    let th0 = CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
                (SPECL ilist subth) in
    S2N_RBC_IDEMPOT_TAC THEN
    S2N_RBC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_RBC_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_RBC_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    hook sv' THEN
    TRY(S2N_RBC_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_RBC_SUB_TAC = S2N_RBC_SUB_TAC_H (fun (_:term) -> ALL_TAC);;


(* A range contained in a block contained in the owned regions               *)

let S2N_RBC_EX_CONTAINED = prove
 (`!(r:int64#num) l regions.
     EX (contained r) l /\ ALL (\b. EX (contained b) regions) l
     ==> EX (contained r) regions`,
  REWRITE_TAC[GSYM EX_MEM; GSYM ALL_MEM; FORALL_PAIR_THM; EXISTS_PAIR_THM]
  THEN MESON_TAC[CONTAINED_TRANS]);;

(* A range disjoint from 0 does not wrap around the address space           *)

let S2N_RBC_NOWRAP = prove
 (`!(p:int64) n. nonoverlapping (p,n) (word 0,1) ==> val p + n <= 2 EXP 64`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[nonoverlapping; nonoverlapping_modulo; DIMINDEX_64;
              VAL_WORD_0] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_LE] THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`2 EXP 64 - val(p:int64)`; `0`] THEN
  MP_TAC(ISPEC `p:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ARITH_TAC;
    SUBGOAL_THEN `val(p:int64) + (2 EXP 64 - val p) = 2 EXP 64` SUBST1_TAC
    THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[CONG; ADD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV]);;


(* ------------------------------------------------------------------------- *)
(* The theorem of s2n_stuffer_resize_if_empty for n = 16384, the register W1 *)
(* of a call, and the introduction of the variables and the hypotheses.      *)
(* ------------------------------------------------------------------------- *)

let S2N_RBC_RESIZE =
  let th = INST [`word 16384:int32`,`n:int32`]
    (SPEC_ALL S2N_STUFFER_RESIZE_IF_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and nth = prove
   (`(word 16384:int32 = word 0 <=> F) /\ val(word 16384:int32) = 16384`,
    CONV_TAC(DEPTH_CONV WORD_RED_CONV)) in
  GENL [`stuffer:int64`; `data:int64`; `size:int32`; `allocated:int32`;
        `g:byte`; `fl:byte`; `h:H`; `cont:int64#num->num`; `p:int64`;
        `h1:H`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
        `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`;
        `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   (REWRITE_RULE[nth] th);;

let S2N_RBC_WREG_TAC tm k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (vsubst [s,`s:armstate`] tm) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC];;

let S2N_RBC_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `msz:int64`; `bdata:int64`; `bsize:int32`; `brc:int32`;
    `bwc:int32`; `bhwm:int32`; `bfl:byte`; `ball:int32`; `bg:byte`;
    `ub:byte list`; `cfl:int32`; `recvf:int64`; `ctx:int64`; `wb:int64`;
    `rcl:int32`; `st:num`; `bd:int64`; `bsize1:int32`; `brc1:int32`;
    `bwc1:int32`; `sh:bool`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
    `cont:int64#num->num`; `p:int64`; `h1:H`; `fm:int64`; `ff:int64`;
    `msf:int64`; `mmf:int64`; `skh:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 448 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `errf:int64`; `eloc:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `io:int64`; `iol:num`;
    `inp:num->byte list`; `intr:num->num`; `outp:num->byte list`;
    `fair:bool`; `d:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS];;

let S2N_RBC_SPLIT_TAC =
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let mc,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC model THEN ASSUME_TAC mc THEN ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC msc THEN ASSUME_TAC mmc THEN ASSUME_TAC errc THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;


(* ------------------------------------------------------------------------- *)
(* The shapes of buffer_in. In shape A (no data) the size and the cursors    *)
(* are 0; the equations of the variables bd, bsize1, brc1 and bwc1 and the   *)
(* test sh of the shift are substituted.                                     *)
(* ------------------------------------------------------------------------- *)

(* substitute the equations v = t of the assumptions for the variables vs *)
let S2N_RBC_SUBST_TAC (vs:term list) =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    let c = concl th in is_eq c && mem (lhand c) vs));;

(* shape A: bdata = word 0 (the case assumption is the first one) *)
let S2N_RBC_SHAPE_A_TAC =
  FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && can (find_term ((=) `bsize:int32`)) (concl th) &&
       can (find_term ((=) `ball:int32`)) (concl th)
    then STRIP_ASSUME_TAC th else NO_TAC) THEN
  S2N_RBC_SUBST_TAC [`bsize:int32`] THEN
  S2N_RBC_SUBST_TAC [`ball:int32`] THEN
  SUBGOAL_THEN `brc:int32 = word 0 /\ bwc:int32 = word 0 /\
                bhwm:int32 = word 0` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0]) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(S2N_RBC_SUBST_TAC [`brc:int32`; `bwc:int32`; `bhwm:int32`]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; SUB_0; ADD_CLAUSES; LE_0]) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `T`))) THEN
  SUBGOAL_THEN `~sh` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_iff(concl th) && lhand(concl th) = `sh:bool`)) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_iff(concl th) && lhand(concl th) = `sh:bool`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~sh`]) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `T`))) THEN
  REPEAT(S2N_RBC_SUBST_TAC [`bd:int64`; `bsize1:int32`; `brc1:int32`;
                            `bwc1:int32`]);;

let S2N_RBC_START =
  S2N_RBC_INTRO_TAC THEN S2N_RBC_SPLIT_TAC;;


(* ------------------------------------------------------------------------- *)
(* The final state, the call of s2n_stuffer_resize_if_empty, the drive of    *)
(* the paths that return after it, and the start of the simulation.          *)
(* ------------------------------------------------------------------------- *)

let S2N_RBC_FINAL_TAC =
  W(fun (asl,w) -> S2N_RBC_FINAL_STATE_TAC (rand w)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

(* the ilist of the call of s2n_stuffer_resize_if_empty(&buffer_in, 16384) *)
let S2N_RBC_RESIZE_ARGS (od,os,oa,op) =
  [`word_add conn (word 1672):int64`; od; os; oa; `bg:byte`; `bfl:byte`;
   `h:H`; `cont:int64#num->num`; op; `h1:H`; `pc:num`;
   `read X30 s`; `read SP s`; `regions:(int64#num)list`; `align:num`;
   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
   `skh:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`];;

let S2N_RBC_DRIVE_TAC (od,os,oa,op) =
  let ex = S2N_RBC_EXEC in
  let rz = S2N_RBC_SUB_TAC (ex, S2N_RBC_RESIZE) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_stuffer_resize_if_empty",
    (fun k -> S2N_RBC_WREG_TAC `read W1 s = word 16384:int32` k THEN
              rz (S2N_RBC_RESIZE_ARGS (od,os,oa,op)) k)]) in
  let rec loop k =
    if k = 0 then ALL_TAC else
    run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl))) in
      if v = `returnaddress:int64` then ALL_TAC
      else S2N_PC_TAC[BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
                      ARITH; VAL_EQ_0; WORD_ZX_ZX_32_64] THEN
           loop (k - 1)) in
  loop 8;;

let S2N_RBC_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 448):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `skh + 448 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RBC_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29`;;

let S2N_RBC_INIT_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_RBC_SNAPSHOT_TAC `s0:armstate`;;


(* ------------------------------------------------------------------------- *)
(* Shape A: the unread bytes are empty, the live blocks are at nonzero       *)
(* addresses, the new block p, and the receive into it.                      *)
(* ------------------------------------------------------------------------- *)

(* lemmas *)
let S2N_RBC_FILTER_ZERO = prove
 (`!l:(int64#num)list.
     ALL (\(q,m). ~(q = word 0)) l
     ==> FILTER (\b. ~(b = (word 0:int64,0))) l = l`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FILTER_ALL THEN
  UNDISCH_TAC `ALL (\(q,m). ~(q = word 0)) (l:(int64#num)list)` THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
  SIMP_TAC[]);;

(* ub = [] when the unread region is empty *)
let S2N_RBC_UB_NIL_TAC =
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> try fst(dest_const t) = "bytelist"
                             with Failure _ -> false)) (concl th) &&
    is_eq(concl th) && rand(concl th) = `ub:byte list`)) THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; VAL_WORD_0; SUB_0; LENGTH_EQ_NIL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC (K ALL_TAC));;

(* the live blocks are at nonzero addresses, FILTER of the zero block *)
let S2N_RBC_FILTER_TAC =
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP S2N_RBC_FILTER_ZERO
    (ASSUME `ALL (\(p,n). ~(p = word 0)) ((live:H->(int64#num)list) h)`));;

let S2N_RBC_BLOCK_TAC =
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                `s0:armstate`; `16384`; `p:int64`; `h1:H`]
               ALLOCATOR_MODEL_ALLOC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC `EX (contained (p:int64,16384)) regions` THEN
  SUBGOAL_THEN `val(p:int64) + 16384 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_RBC_NOWRAP THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* the carry flag of a 32-bit CMP *)
let S2N_RBC_CS = prove
 (`!a b:int32.
     &(val a) - &(val b):int = &(val(word_sub a b)) <=> val b <= val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD; LT_IMP_LE] THEN
  ASM_ARITH_TAC);;

let S2N_RBC_CS_16384 =
  GEN `b:int32`
   (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
      (ISPECL [`word 16384:int32`; `b:int32`] S2N_RBC_CS));;

(* val(word_zx msz:int32) = val msz when val msz < 2 EXP 32 *)
let S2N_RBC_VAL_ZX_MSZ = prove
 (`!msz:int64. val msz < 2 EXP 32 ==> val(word_zx msz:int32) = val msz`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RBC_V16384 = prove
 (`val(word 16384:int32) = 16384`, CONV_TAC(DEPTH_CONV WORD_RED_CONV));;

(* the rewrites that normalise the closed numerals of shape A *)
let S2N_RBC_NORM_A =
  [VAL_WORD_0; S2N_RBC_V16384; WORD_ADD_0; SUB_0; ADD_CLAUSES; CONJUNCT1 LE;
   LE_REFL; LE_0; MAX; COND_CLAUSES];;

(* s2n_read_in_bytes (fair) for an empty buffer of 16384 bytes (shape A):
   rc = wc = hwm = 0, size = 16384, and len <> 0 (as an antecedent)         *)
let S2N_RBC_RIB_A =
  let th = INST [`256 + d`,`cbw:num`]
    (SPEC_ALL S2N_READ_IN_BYTES_FAIR_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let th1 = INST [`word 16384:int32`,`size:int32`; `word 0:int32`,`rc:int32`;
                  `word 0:int32`,`wc:int32`; `word 0:int32`,`hwm:int32`] th in
  let nz = `~(val(len:int32) = 0)` in
  let th2 = REWRITE_RULE (EQT_INTRO(ARITH_RULE `256 <= 256 + d`) ::
                          ASSUME nz :: S2N_RBC_NORM_A) th1 in
  GENL [`conn:int64`; `stuffer:int64`; `len:int32`; `bdata:int64`; `fl:byte`;
        `cfl:int32`; `recvf:int64`; `ctx:int64`; `wb:int64`; `rcl:int32`;
        `st:num`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
        `tga:int64`; `errf:int64`; `eloc:int64`; `tlsb:int64`; `ea:int64`;
        `el:num`; `ev:num`; `io:int64`; `iol:num`; `inp:num->byte list`;
        `intr:num->num`; `outp:num->byte list`; `fair:bool`; `d:num`]
       (DISCH nz th2);;

(* closers for the leftovers of the final state in the paths that call
   s2n_read_in_bytes: the empty unread bytes, the postcondition of the
   receive with the witness m (and its fair clause) *)
let S2N_RBC_FAIR_CLOSER =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    is_conj(lhand(concl th)) && lhand(lhand(concl th)) = `fair:bool`)) THEN
  ASM_REWRITE_TAC[] THEN NO_TAC;;

let S2N_RBC_BYTES_CLOSER =
  REWRITE_TAC[GSYM READ_BYTELIST_EQ_BYTES] THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_RBC_CLOSERS =
  FIRST
   [REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL; num_of_bytelist] THEN NO_TAC;
    S2N_RBC_FAIR_CLOSER;
    SUBGOAL_THEN `~(val(msz:int64) <= 0)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES; MAX; LE_0; COND_CLAUSES] THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST [S2N_RBC_BYTES_CLOSER THEN NO_TAC;
           CONJ_TAC THENL [S2N_RBC_BYTES_CLOSER; S2N_RBC_FAIR_CLOSER]];
    SUBGOAL_THEN `val(msz:int64) <= 0` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[] THEN NO_TAC]];;

let S2N_RBC_NZ_TAC =
  SUBGOAL_THEN `~(word_add conn (word 1672):int64 = word 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val(conn:int64) + 1672 < 18446744073709551616` ASSUME_TAC
    THENL
     [UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
      ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC];
    ALL_TAC];;


(* ------------------------------------------------------------------------- *)
(* Shape B: lemmas about the block of buffer_in and the other live blocks,   *)
(* the facts after the first call, the ranges of the frame inside the        *)
(* block, and the 32-bit differences of the room test.                       *)
(* ------------------------------------------------------------------------- *)

(* shape B: the case assumption ~(bdata = word 0) is the first one *)
let S2N_RBC_SHAPE_B_TAC =
  FIRST_X_ASSUM(fun cth ->
    if concl cth = `~(bdata:int64 = word 0)` then
      (FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
         lhand(concl th) = `~(bdata:int64 = word 0)`)) THEN
       REWRITE_TAC[cth] THEN
       DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
       ASSUME_TAC cth)
    else NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~(bdata:int64 = word 0)`]) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `T`))) THEN
  REWRITE_TAC[ASSUME `~(bdata:int64 = word 0)`] THEN
  REPEAT(S2N_RBC_SUBST_TAC [`bd:int64`; `bsize1:int32`]) THEN
  ASSUME_TAC(ASSUME `~(bdata:int64 = word 0)`);;

(* ------------------------------------------------------------------------- *)
(* Lemmas on lists of blocks.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RBC_ALL_FILTER = prove
 (`!(P:A->bool) Q l. ALL P l ==> ALL P (FILTER Q l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; FILTER] THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL] THEN ASM_SIMP_TAC[]);;

let S2N_RBC_ALL_MEM_EX = prove
 (`!(l:(int64#num)list) regions x.
     ALL (\b. EX (contained b) regions) l /\ MEM x l
     ==> EX (contained x) regions`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_RBC_NONOV_SYM = prove
 (`!x y:int64#num. nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM; NONOVERLAPPING_SYM]);;

(* a block disjoint from the other blocks of a pairwise disjoint list *)
let S2N_RBC_PAIRWISE_FILTER = prove
 (`!l:(int64#num)list b.
     PAIRWISE nonoverlapping l /\ MEM b l
     ==> ALL (nonoverlapping b) (FILTER (\x. ~(x = b)) l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; PAIRWISE] THEN
  X_GEN_TAC `b:int64#num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
                             ASSUME_TAC) THEN
  ASM_CASES_TAC `h:int64#num = b` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[FILTER] THEN
    MATCH_MP_TAC S2N_RBC_ALL_FILTER THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[FILTER; ALL] THEN
    SUBGOAL_THEN `MEM (b:int64#num) t` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[S2N_RBC_NONOV_SYM] THEN
      UNDISCH_TAC `ALL (nonoverlapping (h:int64#num)) t` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `b:int64#num`) THEN
      ASM_REWRITE_TAC[]]]);;

let S2N_RBC_EX_TRANS = prove
 (`!(x:int64#num) r l.
     contained r x /\ EX (contained x) l ==> EX (contained r) l`,
  REWRITE_TAC[GSYM EX_MEM; FORALL_PAIR_THM; EXISTS_PAIR_THM] THEN
  MESON_TAC[CONTAINED_TRANS]);;

(* sh or ~sh from the iff, the cases of the paths *)
let S2N_RBC_SH_TAC (tf:term) =
  SUBGOAL_THEN tf ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_iff(concl th) && lhand(concl th) = `sh:bool`)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_iff(concl th) && lhand(concl th) = `sh:bool`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME tf]) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `T`))) THEN
  REPEAT(S2N_RBC_SUBST_TAC [`brc1:int32`; `bwc1:int32`]);;

(* a subrange of a block that is unchanged *)
let S2N_RBC_SUBRANGE = prove
 (`!(a:int64) n b k s s'.
     contained (b,k) (a,n) /\
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
     ==> read (memory :> bytes(b,k)) s' = read (memory :> bytes(b,k)) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_EQ; CONTAINED] THEN
  STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    can (find_term is_exists) (concl th))) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[]);;

(* the contained subrange of the unread bytes *)
let S2N_RBC_UB_CONTAINED = prove
 (`!(bdata:int64) (brc:int32) (bwc:int32) (ball:int32) (bsize:int32)
    (bhwm:int32).
     val brc <= val bwc /\ val bwc <= val bhwm /\ val bhwm <= val bsize /\
     val bsize <= val ball
     ==> contained (word_add bdata (word(val brc)),val bwc - val brc)
                   (bdata,val ball)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add a b) a = b`; VAL_WORD;
              DIMINDEX_64] THEN
  MP_TAC(ISPEC `brc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(brc:int32) MOD 2 EXP 64 = val brc` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `val(brc:int32) < 2 EXP 32` THEN ARITH_TAC;
    ASM_ARITH_TAC]);;

let S2N_RBC_BFACTS_TAC =
  let live_h = `(live:H->(int64#num)list) h` in
  let blk = `(bdata:int64,val(ball:int32))` in
  let memth = ASSUME `MEM (bdata:int64,val(ball:int32))
                          ((live:H->(int64#num)list) h)` in
  let exall = ASSUME `ALL (\b. EX (contained b) regions)
                          ((live:H->(int64#num)list) h)` in
  let csub = `contained (bdata:int64,val(bsize:int32))
                        (bdata,val(ball:int32))` in
  ASSUME_TAC(MATCH_MP S2N_RBC_ALL_MEM_EX (CONJ exall memth)) THEN
  SUBGOAL_THEN csub ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP S2N_RBC_EX_TRANS
    (CONJ (ASSUME csub)
          (ASSUME `EX (contained (bdata:int64,val(ball:int32)))
                      regions`))) THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
    `EX (contained (bdata:int64,val(bsize:int32))) regions` THEN
  SUBGOAL_THEN `val(bdata:int64) + val(bsize:int32) <= 2 EXP 64`
    ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  (* the other live blocks are disjoint from the block of buffer_in *)
  FIRST_ASSUM(fun mth ->
    match strip_comb (concl mth) with
      Const("allocator_model",_),[_;_;_;_;_;_] ->
        MP_TAC(SPECL [`h:H`; `s0:armstate`]
                (CONJUNCT1(REWRITE_RULE[allocator_model] mth)))
    | _ -> NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASSUME_TAC(MP (SPECL [live_h; blk] S2N_RBC_PAIRWISE_FILTER)
    (CONJ (ASSUME `PAIRWISE nonoverlapping ((live:H->(int64#num)list) h)`)
          memth)) THEN
  ASSUME_TAC(SPEC `\b:int64#num. ~(b = (bdata:int64,val(ball:int32)))`
    (MATCH_MP S2N_RBC_ALL_FILTER exall)) THEN
  (* the contents of the block, the unread bytes, and their guard form *)
  SUBGOAL_THEN `read (memory :> bytes(bdata:int64,val(ball:int32))) s0 =
                (cont:int64#num->num) (bdata,val ball)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> aconv (concl th)
      `ALL (\b. read (memory :> bytes b) s0 = (cont:int64#num->num) b)
           ((live:H->(int64#num)list) h)`)) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(bdata:int64,val(ball:int32))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `ub:byte list` &&
    can (find_term (fun t -> try fst(dest_const t) = "bytelist"
                             with Failure _ -> false)) (concl th))) THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!s':armstate.
     read (memory :> bytes(bdata:int64,val(ball:int32))) s' =
     (cont:int64#num->num) (bdata,val ball)
     ==> read (memory :> bytes(word_add bdata (word(val(brc:int32))),
                               val(bwc:int32) - val brc)) s' =
         num_of_bytelist ub` ASSUME_TAC THENL
   [X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`bdata:int64`; `val(ball:int32)`;
                  `word_add bdata (word(val(brc:int32))):int64`;
                  `val(bwc:int32) - val(brc:int32)`; `s0:armstate`;
                  `s':armstate`] S2N_RBC_SUBRANGE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC(SPECL [`bdata:int64`; `brc:int32`; `bwc:int32`;
          `ball:int32`; `bsize:int32`; `bhwm:int32`]
          S2N_RBC_UB_CONTAINED) THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* after the call of s2n_stuffer_resize_if_empty in shape B: the contents of
   the block, the unread bytes again, and the snapshot of the other blocks *)
let S2N_RBC_BHOOK (sv':term) : tactic =
  let tm1 = vsubst [sv',`s:armstate`]
    `read (memory :> bytes(bdata:int64,val(ball:int32))) s =
     (cont:int64#num->num) (bdata,val ball)`
  and tm2 = vsubst [sv',`s:armstate`]
    `read (memory :> bytes(word_add bdata (word(val(brc:int32))),
                           val(bwc:int32) - val brc)) s =
     num_of_bytelist ub`
  and allf = vsubst [sv',`s:armstate`]
    `ALL (\b. read (memory :> bytes b) s = (cont:int64#num->num) b)
         ((live:H->(int64#num)list) h)` in
  SUBGOAL_THEN tm1 ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> aconv (concl th) allf)) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MP_TAC o SPEC `(bdata:int64,val(ball:int32))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN tm2 ASSUME_TAC THENL
   [FIRST_ASSUM(fun g ->
      if is_forall(concl g) &&
         can (find_term ((=) `num_of_bytelist:byte list->num`)) (concl g)
      then ACCEPT_TAC (MP (SPEC sv' g) (ASSUME tm1)) else NO_TAC);
    ALL_TAC] THEN
  ASSUME_TAC(SPEC `\b:int64#num. ~(b = (bdata:int64,val(ball:int32)))`
    (MATCH_MP S2N_RBC_ALL_FILTER (ASSUME allf))) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> aconv (concl th) allf));;

let S2N_RBC_SUBFACTS = prove
 (`!bwc brc:int32.
     val brc <= val bwc
     ==> val(word_sub bwc brc) = val bwc - val brc /\
         val(word_zx(word_sub bwc brc:int32):int64) = val bwc - val brc`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD_SUB_CASES; DIMINDEX_32;
              DIMINDEX_64] THEN
  MP_TAC(ISPEC `bwc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(val(bwc:int32) < val(brc:int32))` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RBC_MOD32 = prove
 (`!x m. x < 2 EXP 32 /\ m < 2 EXP 32
         ==> (x + m) MOD 2 EXP 32 =
             (if x + m < 2 EXP 32 then x + m else (x + m) - 2 EXP 32)`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN
    POP_ASSUM MP_TAC THEN
    UNDISCH_TAC `x < 2 EXP 32` THEN UNDISCH_TAC `m < 2 EXP 32` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC]);;

(* the 32-bit differences of the room test *)
let S2N_RBC_CMP_FACTS = prove
 (`!brc bwc bsize:int32 msz:int64.
     val brc <= val bwc /\ val bwc <= val bsize /\
     val bwc - val brc < val msz /\ val msz < 2 EXP 32
     ==> val(word_sub (word_add brc (word_zx msz:int32)) bwc) =
         (val brc + val msz) - val bwc /\
         val(word_sub bsize bwc) = val bsize - val bwc`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `bwc:int32` VAL_BOUND) THEN
  MP_TAC(ISPEC `brc:int32` VAL_BOUND) THEN
  MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD_ADD; VAL_WORD_ZX_GEN;
                DIMINDEX_32; DIMINDEX_64] THEN
    SUBGOAL_THEN `val(msz:int64) MOD 2 EXP 32 = val msz` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`val(brc:int32)`; `val(msz:int64)`] S2N_RBC_MOD32) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
    SUBGOAL_THEN `~(val(bsize:int32) < val(bwc:int32))` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN ASM_REWRITE_TAC[]]);;

(* ranges inside the block of buffer_in *)
let S2N_RBC_TAILRANGE = prove
 (`!bdata:int64 c:int32 s:int32 ball:int32.
     val c <= val s /\ val s <= val ball
     ==> contained (word_add bdata (word(val c)),val s - val c)
                   (bdata,val ball)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add a b) a = b`; VAL_WORD;
              DIMINDEX_64] THEN
  MP_TAC(ISPEC `c:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(c:int32) MOD 2 EXP 64 = val c` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `val(c:int32) < 2 EXP 32` THEN ARITH_TAC;
    ASM_ARITH_TAC]);;

let S2N_RBC_OFFRANGE = prove
 (`!bdata:int64 x k ball:int32.
     x + k <= val ball
     ==> contained (word_add bdata (word x),k) (bdata,val ball)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add a b) a = b`; VAL_WORD;
              DIMINDEX_64] THEN
  MP_TAC(ISPEC `ball:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `x MOD 2 EXP 64 = x` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_RBC_MEM_EX = prove
 (`!(x:int64#num) r l. contained r x /\ MEM x l ==> EX (contained r) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; EX] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
   [DISJ1_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_RBC_ALL_CONTAINED = prove
 (`!(x:int64#num) r l.
     contained r x /\ ALL (nonoverlapping x) l ==> ALL (nonoverlapping r) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `x:int64#num` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[S2N_RBC_NONOV_SYM] THEN ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* add the facts of the frame tactics for a range of the block of buffer_in:
   contained in the block, in the live blocks, apart from the other blocks   *)
let S2N_RBC_BRANGE1_TAC (rg:term) =
  let pat = `(word_add (bdata:int64) (word(val(c:int32))),
              val(s:int32) - val c)` in
  fun (asl,w as gl) ->
    let ctm = mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,rg),
                      `(bdata:int64,val(ball:int32))`) in
    let cth_tac =
      (try
         let (_,tmin,_) = term_match [] pat rg in
         let c' = fst(find (fun (_,v) -> v = `c:int32`) tmin)
         and s' = fst(find (fun (_,v) -> v = `s:int32`) tmin) in
         MATCH_MP_TAC(ISPECL [`bdata:int64`; c'; s'; `ball:int32`]
                             S2N_RBC_TAILRANGE) THEN CONJ_TAC THEN
         FIRST_ASSUM ACCEPT_TAC
       with Failure _ ->
       try
         let (_,tmin,_) = term_match []
           `(word_add (bdata:int64) (word x),k:num)` rg in
         MATCH_MP_TAC S2N_RBC_OFFRANGE THEN
         MAP_EVERY UNDISCH_TAC
          [`val(bwc:int32) <= val(bhwm:int32)`;
           `val(bhwm:int32) <= val(bsize:int32)`;
           `val(bsize:int32) <= val(ball:int32)`;
           `val(brc:int32) <= val(bwc:int32)`] THEN ARITH_TAC
       with Failure _ ->
         MATCH_MP_TAC CONTAINED_VAL_SUB THEN
         REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN
         MAP_EVERY UNDISCH_TAC
          [`val(bwc:int32) <= val(bhwm:int32)`;
           `val(bhwm:int32) <= val(bsize:int32)`;
           `val(bsize:int32) <= val(ball:int32)`;
           `val(brc:int32) <= val(bwc:int32)`] THEN ARITH_TAC) in
    (SUBGOAL_THEN ctm ASSUME_TAC THENL [cth_tac; ALL_TAC] THEN
     FIRST_ASSUM(fun cth ->
       if concl cth = ctm then
         ASSUME_TAC(MATCH_MP S2N_RBC_EX_CONTAINED
           (CONJ (MATCH_MP S2N_RBC_MEM_EX
             (CONJ cth (ASSUME `MEM (bdata:int64,val(ball:int32))
                                    ((live:H->(int64#num)list) h)`)))
             (ASSUME `ALL (\b. EX (contained b) regions)
                          ((live:H->(int64#num)list) h)`))) THEN
         ASSUME_TAC(MATCH_MP S2N_RBC_MEM_EX
           (CONJ cth (ASSUME `MEM (bdata:int64,val(ball:int32))
                                  ((live:H->(int64#num)list) h)`))) THEN
         ASSUME_TAC(MATCH_MP S2N_RBC_ALL_CONTAINED
           (CONJ cth (ASSUME
             `ALL (nonoverlapping (bdata:int64,val(ball:int32)))
                  (FILTER (\x. ~(x = (bdata,val ball)))
                          ((live:H->(int64#num)list) h))`)))
       else NO_TAC)) gl;;

(* the ranges of the frame since the snapshot that are inside the block *)
let S2N_RBC_RANGES_TAC =
  fun (asl,w as gl) ->
    let sv = rand w in
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let comps = find_terms (fun t ->
      try (ignore(memory_range_of t); true) with Failure _ -> false)
      (concl tr_th) in
    let rgs = setify(map memory_range_of comps) in
    let inblock = filter (fun rg -> free_in `bdata:int64` rg) rgs in
    MAP_EVERY S2N_RBC_BRANGE1_TAC inblock gl;;

(* the leftovers of the paths of shape B that receive bytes *)
let S2N_RBC_CLOSERS_B =
  FIRST
   [S2N_RBC_FAIR_CLOSER;
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST [S2N_RBC_BYTES_CLOSER THEN NO_TAC;
           CONJ_TAC THENL [S2N_RBC_BYTES_CLOSER; S2N_RBC_FAIR_CLOSER]]];;

(* the leftovers of the paths with a shift *)
let S2N_RBC_CLOSERS_S =
  FIRST [REWRITE_TAC[SUB_0] THEN NO_TAC; ASM_REWRITE_TAC[SUB_0] THEN NO_TAC;
         S2N_RBC_CLOSERS_B];;


(* ------------------------------------------------------------------------- *)
(* The paths. The first four tactics are the steps and the calls that the    *)
(* paths share: the ten steps and the call of s2n_stuffer_resize_if_empty    *)
(* (with the hook of the block of buffer_in in shape B), the carry of the    *)
(* room test, and the call of s2n_read_in_bytes.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_RBC_STEPS n m =
  ARM_STEPS_TAC S2N_RBC_EXEC (n--m);;

let S2N_RBC_CALL_TAC hook (od,os,oa,op) =
  S2N_RBC_STEPS 1 10 THEN
  S2N_RBC_WREG_TAC `read W1 s = word 16384:int32` 11 THEN
  S2N_RBC_SUB_TAC_H hook
    (S2N_RBC_EXEC,S2N_RBC_RESIZE)
    (S2N_RBC_RESIZE_ARGS (od,os,oa,op)) 11;;

(* ------------------------------------------------------------------------- *)
(* The calls of s2n_read_in_bytes at the window cbw = 256 + d of the         *)
(* callback. S2N_RBC_SIM_TAC is S2N_SUBROUTINE_SIM_TAC of utils/s2n_tls.ml   *)
(* with the window of the callee, 144 + (256 + d) = d + 400 bytes below the  *)
(* stack pointer sp + 400 of the call, written word_sub sp (word d) of size  *)
(* d + 400 in its precondition and its frame (the form of the lemma          *)
(* S2N_RBC_CONT).                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RBC_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_RBC_SIM_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[S2N_RBC_ARITH144; ALLOC_STACK_OFFSET] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      (NONOVERLAPPING_TAC ORELSE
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
            "S2N_RBC_SIM_TAC: could not discharge the precondition"));;

let S2N_RBC_RIB_CALL_TAC (bd,sz,rc,wc,hwm) k =
  ASSUME_TAC(ARITH_RULE `256 <= 256 + d`) THEN
  S2N_RBC_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_RBC_EXEC,
    S2N_READ_IN_BYTES_FAIR_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `word_add conn (word 1672):int64`;
    `word_zx(msz:int64):int32`; bd; sz; rc; wc; hwm; `bfl:byte`;
    `cfl:int32`; `recvf:int64`; `ctx:int64`; `wb:int64`; `rcl:int32`;
    `st:num`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
    `errf:int64`; `eloc:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`; `io:int64`; `iol:num`; `inp:num->byte list`;
    `intr:num->num`; `outp:num->byte list`; `fair:bool`; `256 + d`] k;;

(* the same for the corollary S2N_RBC_RIB_A, whose block is the new one *)

let S2N_RBC_RIB_A_CALL_TAC k =
  S2N_RBC_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_RBC_EXEC, S2N_RBC_RIB_A)
   [`conn:int64`; `word_add conn (word 1672):int64`;
    `word_zx(msz:int64):int32`; `p:int64`; `bfl:byte`; `cfl:int32`;
    `recvf:int64`; `ctx:int64`; `wb:int64`; `rcl:int32`; `st:num`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `errf:int64`;
    `eloc:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `io:int64`; `iol:num`; `inp:num->byte list`; `intr:num->num`;
    `outp:num->byte list`; `fair:bool`; `d:num`] k;;

(* the ghost of the 32-bit argument of the call: W2 is word_zx msz *)

let S2N_RBC_W2_TAC k =
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  SUBGOAL_THEN (vsubst [s,`s:armstate`]
    `read W2 s = word_zx(msz:int64):int32`) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH];
    ALL_TAC];;

let S2N_RBC_ZXFACT =
  MP (SPEC `msz:int64` S2N_RBC_VAL_ZX_MSZ)
     (ASSUME `val(msz:int64) < 2 EXP 32`);;

(* the outcomes of s2n_read_in_bytes: the cases of the conditional and the  *)
(* two disjuncts of the failure, then the return and the final state        *)

let S2N_RBC_OUTCOME_TAC zxth cl =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
  ASM_REWRITE_TAC[zxth] THEN STRIP_TAC THEN
  S2N_RBC_STEPS 29 29 THEN S2N_RBC_STEPS 30 34 THEN cl;;

(* shape A, p = 0: the allocation fails *)

let S2N_RBC_PATH_A_FAIL =
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  S2N_RBC_PREP_TAC THEN S2N_RBC_INIT_TAC THEN S2N_RBC_NZ_TAC THEN
  S2N_RBC_DRIVE_TAC (`word 0:int64`,`word 0:int32`,`word 0:int32`,
                     `word 0:int64`) THEN
  S2N_RBC_FINAL_TAC;;

(* shape A, p <> 0, msz = 0: buffer_in is allocated and nothing is read *)

let S2N_RBC_A_ZERO_TAC =
  S2N_PC_TAC[] THEN S2N_RBC_STEPS 18 22 THEN S2N_RBC_FINAL_TAC THEN
  S2N_RBC_CLOSERS;;

(* shape A, p <> 0, msz <> 0: the new block is of room for the bytes *)

let S2N_RBC_A_READ_TAC =
  S2N_PC_TAC[] THEN S2N_RBC_STEPS 18 23 THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; WORD_SUB_0; S2N_RBC_CS_16384;
             S2N_RBC_ZXFACT] THEN
  S2N_RBC_STEPS 24 27 THEN S2N_RBC_W2_TAC 27 THEN
  SUBGOAL_THEN
   `~(val(word_zx(msz:int64):int32) = 0) /\
    ~(16384 < val(word_zx(msz:int64):int32))` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_RBC_ZXFACT] THEN
    UNDISCH_TAC `val(msz:int64) <= 16384` THEN
    UNDISCH_TAC `0 < val(msz:int64)` THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_RBC_RIB_A_CALL_TAC 28 THEN
  ASM_CASES_TAC `val(msz:int64) <= m` THEN
  S2N_RBC_OUTCOME_TAC S2N_RBC_ZXFACT
    (S2N_RBC_FINAL_TAC THEN S2N_RBC_CLOSERS);;

(* shape A, p <> 0 *)

let S2N_RBC_PATH_A_OK =
  S2N_RBC_PREP_TAC THEN S2N_RBC_INIT_TAC THEN S2N_RBC_NZ_TAC THEN
  S2N_RBC_UB_NIL_TAC THEN S2N_RBC_FILTER_TAC THEN
  SUBGOAL_THEN `FILTER (\b. ~(b = (word 0:int64,val(word 0:int32))))
                  ((live:H->(int64#num)list) h) = live h` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_0] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[ASSUME `FILTER (\b. ~(b = (word 0:int64,val(word 0:int32))))
                       ((live:H->(int64#num)list) h) = live h`] THEN
  S2N_RBC_BLOCK_TAC THEN
  S2N_RBC_CALL_TAC (fun (_:term) -> ALL_TAC)
    (`word 0:int64`,`word 0:int32`,`word 0:int32`,`p:int64`) THEN
  S2N_RBC_STEPS 12 17 THEN
  ASM_CASES_TAC `0 < val(msz:int64)` THENL
   [S2N_RBC_A_READ_TAC; S2N_RBC_A_ZERO_TAC];;

(* shape B, msz <= wc - rc: buffer_in has the bytes *)

let S2N_RBC_PATH_B_EARLY =
  S2N_RBC_SH_TAC `~sh` THEN
  REWRITE_TAC[ASSUME `val(msz:int64) <= val(bwc:int32) - val(brc:int32)`] THEN
  S2N_RBC_PREP_TAC THEN S2N_RBC_INIT_TAC THEN S2N_RBC_NZ_TAC THEN
  S2N_RBC_BFACTS_TAC THEN
  S2N_RBC_CALL_TAC S2N_RBC_BHOOK
    (`bdata:int64`,`bsize:int32`,`ball:int32`,`p:int64`) THEN
  S2N_RBC_STEPS 12 17 THEN
  SUBGOAL_THEN `~(val(bwc:int32) - val(brc:int32) < val(msz:int64))`
    ASSUME_TAC THENL
   [UNDISCH_TAC `val(msz:int64) <= val(bwc:int32) - val(brc:int32)` THEN
    ARITH_TAC; ALL_TAC] THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64;
    CONJUNCT1(MP (SPECL [`bwc:int32`; `brc:int32`] S2N_RBC_SUBFACTS)
                 (ASSUME `val(brc:int32) <= val(bwc:int32)`));
    CONJUNCT2(MP (SPECL [`bwc:int32`; `brc:int32`] S2N_RBC_SUBFACTS)
                 (ASSUME `val(brc:int32) <= val(bwc:int32)`))] THEN
  S2N_RBC_STEPS 18 22 THEN S2N_RBC_FINAL_TAC;;

(* shape B, msz > wc - rc: up to the call of s2n_stuffer_resize_if_empty,  *)
(* which does nothing here; its hook gives the contents of the block       *)

let S2N_RBC_B_REST_TAC =
  REWRITE_TAC[ASSUME
    `~(val(msz:int64) <= val(bwc:int32) - val(brc:int32))`] THEN
  S2N_RBC_PREP_TAC THEN S2N_RBC_INIT_TAC THEN S2N_RBC_NZ_TAC THEN
  S2N_RBC_BFACTS_TAC THEN
  S2N_RBC_CALL_TAC S2N_RBC_BHOOK
    (`bdata:int64`,`bsize:int32`,`ball:int32`,`p:int64`);;

(* the test of the bytes that are left: msz > wc - rc, then the carry of   *)
(* the room test (steps 12 to 23)                                          *)

let S2N_RBC_ROOM_TAC (ineq:term) (cf:term) =
  S2N_RBC_STEPS 12 17 THEN
  SUBGOAL_THEN `val(bwc:int32) - val(brc:int32) < val(msz:int64)`
    ASSUME_TAC THENL
   [UNDISCH_TAC
     `~(val(msz:int64) <= val(bwc:int32) - val(brc:int32))` THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64;
    CONJUNCT1(MP (SPECL [`bwc:int32`; `brc:int32`] S2N_RBC_SUBFACTS)
                 (ASSUME `val(brc:int32) <= val(bwc:int32)`));
    CONJUNCT2(MP (SPECL [`bwc:int32`; `brc:int32`] S2N_RBC_SUBFACTS)
                 (ASSUME `val(brc:int32) <= val(bwc:int32)`))] THEN
  S2N_RBC_STEPS 18 23 THEN
  SUBGOAL_THEN `val(bwc:int32) <= val(bsize:int32)` ASSUME_TAC THENL
   [UNDISCH_TAC `val(bwc:int32) <= val(bhwm:int32)` THEN
    UNDISCH_TAC `val(bhwm:int32) <= val(bsize:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN ineq ASSUME_TAC THENL
   [UNDISCH_TAC cf THEN
    UNDISCH_TAC `val(brc:int32) <= val(bwc:int32)` THEN
    UNDISCH_TAC `val(bwc:int32) <= val(bsize:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_RBC_CS;
    CONJUNCT1(MP (SPECL [`brc:int32`; `bwc:int32`; `bsize:int32`;
                         `msz:int64`] S2N_RBC_CMP_FACTS)
      (CONJ (ASSUME `val(brc:int32) <= val(bwc:int32)`)
       (CONJ (ASSUME `val(bwc:int32) <= val(bsize:int32)`)
        (CONJ (ASSUME `val(bwc:int32) - val(brc:int32) < val(msz:int64)`)
              (ASSUME `val(msz:int64) < 2 EXP 32`)))));
    CONJUNCT2(MP (SPECL [`brc:int32`; `bwc:int32`; `bsize:int32`;
                         `msz:int64`] S2N_RBC_CMP_FACTS)
      (CONJ (ASSUME `val(brc:int32) <= val(bwc:int32)`)
       (CONJ (ASSUME `val(bwc:int32) <= val(bsize:int32)`)
        (CONJ (ASSUME `val(bwc:int32) - val(brc:int32) < val(msz:int64)`)
              (ASSUME `val(msz:int64) < 2 EXP 32`)))))];;

(* shape B, msz > wc - rc and the bytes fit after the read cursor: the    *)
(* room test passes, no shift *)

let S2N_RBC_PATH_B_NOSHIFT =
  S2N_RBC_SH_TAC `~sh` THEN S2N_RBC_B_REST_TAC THEN
  S2N_RBC_ROOM_TAC
   `(val(brc:int32) + val(msz:int64)) - val(bwc:int32) <=
    val(bsize:int32) - val(bwc:int32)`
   `~(val(bsize:int32) < val(brc:int32) + val(msz:int64))` THEN
  S2N_RBC_STEPS 24 27 THEN S2N_RBC_W2_TAC 27 THEN
  ASSUME_TAC S2N_RBC_ZXFACT THEN
  SUBGOAL_THEN
   `~(val(bsize:int32) < val(brc:int32) + val(word_zx(msz:int64):int32)) /\
    ~(val(word_zx(msz:int64):int32) <= val(bwc:int32) - val(brc:int32))`
    STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(val(bsize:int32) < val(brc:int32) + val(msz:int64))` THEN
    UNDISCH_TAC
     `~(val(msz:int64) <= val(bwc:int32) - val(brc:int32))` THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_RBC_RIB_CALL_TAC
    (`bdata:int64`,`bsize:int32`,`brc:int32`,`bwc:int32`,`bhwm:int32`) 28 THEN
  ASM_CASES_TAC `val(brc:int32) + val(msz:int64) <= val(bwc:int32) + m` THEN
  S2N_RBC_OUTCOME_TAC S2N_RBC_ZXFACT
    (S2N_RBC_RANGES_TAC THEN S2N_RBC_FINAL_TAC THEN S2N_RBC_CLOSERS_B);;

(* shape B, msz > wc - rc and the bytes do not fit after the read cursor:  *)
(* s2n_stuffer_shift moves the unread bytes to the start of the block       *)

let S2N_RBC_PATH_B_SHIFT =
  S2N_RBC_B_REST_TAC THEN S2N_RBC_SH_TAC `sh:bool` THEN
  S2N_RBC_ROOM_TAC
   `~((val(brc:int32) + val(msz:int64)) - val(bwc:int32) <=
      val(bsize:int32) - val(bwc:int32))`
   `val(bsize:int32) < val(brc:int32) + val(msz:int64)` THEN
  S2N_RBC_STEPS 24 25 THEN
  S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
    S2N_RBC_EXEC,
    S2N_STUFFER_SHIFT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`word_add conn (word 1672):int64`; `bdata:int64`; `bsize:int32`;
    `ball:int32`; `bg:byte`; `brc:int32`; `bwc:int32`; `bhwm:int32`;
    `bfl:byte`; `num_of_bytelist ub`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] 26 THEN
  S2N_RBC_STEPS 27 31 THEN S2N_RBC_W2_TAC 31 THEN
  ASSUME_TAC S2N_RBC_ZXFACT THEN
  SUBGOAL_THEN
   `val(word 0:int32) = 0 /\
    val(word(val(bwc:int32) - val(brc:int32)):int32) =
    val bwc - val brc /\
    val(bwc:int32) - val(brc:int32) <= val(bhwm:int32) /\
    ~(val(bsize:int32) < val(msz:int64)) /\
    0 <= val(bwc:int32) - val(brc:int32) /\
    val(bwc:int32) - val(brc:int32) <= val(bsize:int32)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_0; LE_0] THEN CONJ_TAC THENL
     [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
      MP_TAC(ISPEC `bwc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      UNDISCH_TAC `val(brc:int32) <= val(bwc:int32)` THEN ARITH_TAC;
      UNDISCH_TAC `val(bwc:int32) <= val(bhwm:int32)` THEN
      UNDISCH_TAC `val(bhwm:int32) <= val(bsize:int32)` THEN
      UNDISCH_TAC `val(msz:int64) <= val(bsize:int32)` THEN
      UNDISCH_TAC `val(brc:int32) <= val(bwc:int32)` THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(bsize:int32) < 0 + val(msz:int64))` ASSUME_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES] THEN
    UNDISCH_TAC `~(val(bsize:int32) < val(msz:int64))` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(val(msz:int64) <= (val(bwc:int32) - val(brc:int32)) - 0)`
    ASSUME_TAC THENL
   [REWRITE_TAC[SUB_0] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  S2N_RBC_RIB_CALL_TAC
    (`bdata:int64`,`bsize:int32`,`word 0:int32`,
     `word(val(bwc:int32) - val(brc:int32)):int32`,`bhwm:int32`) 32 THEN
  ASM_CASES_TAC
    `0 + val(msz:int64) <= val(bwc:int32) - val(brc:int32) + m` THEN
  S2N_RBC_OUTCOME_TAC S2N_RBC_ZXFACT
    (S2N_RBC_RANGES_TAC THEN S2N_RBC_FINAL_TAC THEN S2N_RBC_CLOSERS_S);;

(* ------------------------------------------------------------------------- *)
(* The theorem for the window 256 + d                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_RBC_CORE = prove
 (S2N_RBC_CORE_STMT,
  S2N_RBC_START THEN
  ASM_CASES_TAC `bdata:int64 = word 0` THENL
   [S2N_RBC_SHAPE_A_TAC THEN
    ASM_CASES_TAC `p:int64 = word 0` THENL
     [S2N_RBC_PATH_A_FAIL; S2N_RBC_PATH_A_OK];
    S2N_RBC_SHAPE_B_TAC THEN
    ASM_CASES_TAC
      `val(msz:int64) <= val(bwc:int32) - val(brc:int32)` THENL
     [S2N_RBC_PATH_B_EARLY;
      ASM_CASES_TAC
        `val(bsize:int32) < val(brc:int32) + val(msz:int64)` THENL
       [S2N_RBC_PATH_B_SHIFT; S2N_RBC_PATH_B_NOSHIFT]]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem of s2n_recv_buffer_in_heap_cbw_spec.ml: the core with skh + d *)
(* for skh and cbw = 256 + d.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RECV_BUFFER_IN_HEAP_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_RECV_BUFFER_IN_HEAP_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let c256,rest = CONJ_PAIR th in
    MAP_EVERY ASSUME_TAC (c256 :: CONJUNCTS rest)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
                REWRITE_RULE[LE_EXISTS] o
                check (fun th -> concl th = `256 <= cbw`)) THEN
  (let eq = ASSUME `skh + 192 + (256 + d) = (skh + d) + 448` in
   SUBGOAL_THEN (concl eq) ASSUME_TAC THENL [ARITH_TAC; ALL_TAC] THEN
   RULE_ASSUM_TAC(REWRITE_RULE[eq]) THEN REWRITE_TAC[eq]) THEN
  MATCH_MP_TAC S2N_RBC_CORE THEN
  MAP_EVERY EXISTS_TAC
   [`sh:bool`; `align:num`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `intr:num->num`; `d:num`] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC S2N_SKM_MALLOC THEN EXISTS_TAC `skh:num` THEN
         ASM_REWRITE_TAC[LE_ADD];
         MATCH_MP_TAC S2N_SKM_FREE THEN EXISTS_TAC `skh:num` THEN
         ASM_REWRITE_TAC[LE_ADD];
         ARITH_TAC]);;
