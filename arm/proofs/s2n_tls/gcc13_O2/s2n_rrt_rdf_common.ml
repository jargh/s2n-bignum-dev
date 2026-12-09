(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the tactics that the proofs  *)
(* of the failed and blocked outcomes of the call of T2 share (the tactics   *)
(* of s2n_rrs_rdf_common.ml for the callee of the other piece of the call). *)
(*                                                                           *)
(* The setup puts the hypotheses of a statement in the assumptions, with the *)
(* facts of the head invariant at the entry (the parts of S2N_MP_HEAD_SPLIT, *)
(* the ties of the head) and of the environment. The facts of the case are   *)
(* found in the assumptions by their terms and the derived facts are kept    *)
(* in a table, by name: the model of the allocator (distinct pointers, the   *)
(* carved blocks), the bytes that the callee keeps in the form of the        *)
(* blindness premise, the bits of the version, the frame of the callee with  *)
(* its lists of regions explicit, s2n_int_heap, and the instance of          *)
(* S2N_RRT_KBF for the ghost state and the heap of the outcome.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_outcomes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdf_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_frame_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_pure.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_step_lemmas.ml";;

(* the bits 1 to 7 of the second version byte are those of the ghost cvb of *)
(* the entry state: the premise of the blindness lemmas about the bits       *)

let S2N_RRT_BITS_VER = prove
 (`!(conn:int64) (s:armstate) (s':armstate) (cvb:byte).
     cvb = read (memory :> bytes8 (word_add conn (word 3586))) s /\
     (!i. 1 <= i /\ i < 8
          ==> (bit i (read (memory :> bytes8 (word_add conn (word 3586))) s')
               <=> bit i cvb))
     ==> s2n_rio_bits conn s s'`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_rio_bits; ARITH_RULE `3585 + 1 = 3586`] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The setup.                                                                *)
(* ------------------------------------------------------------------------- *)

let rrt_rf_setup_tac : tactic =
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
   let hy = CONJUNCT1 th in
   let r1 = CONJUNCT2 th in
   let mid = CONJUNCT1 r1 in
   let r2 = CONJUNCT2 r1 in
   let defs = CONJUNCT1 r2 in
   let r3 = CONJUNCT2 r2 in
   let t2h = CONJUNCT1 r3 in
   let r4 = CONJUNCT2 r3 in
   let side = CONJUNCT1 r4 in
   let rest = CONJUNCT2 r4 in
   let head = find (fun t -> rrt_pq_has_const "s2n_drv_head" (concl t))
                   (rrt_pq_flatc mid) in
   let ties = rrt_pq_flatc (MATCH_MP S2N_RRS_HEAD_TIES head) in
   let hsplit = rrt_pq_flatc (fst(EQ_IMP_RULE (SPEC_ALL S2N_MP_HEAD_SPLIT)) |>
                              (fun f -> MP f head)) in
   let envf = rrt_pq_flatc (MATCH_MP S2N_RRS_ENVF (CONJUNCT1 hy)) in
   let isv0 =
     MP (MP (SPECL (s2n_rio_vars @ [`s:armstate`]) S2N_RRT_ISV0) hy) mid in
   let isv_is0 = TRANS (rrt_pq_def_of defs "isv") isv0 in
   let n1 = rrt_pq_prove [("a",isv_is0)] `~(isv = word 1:int32)`
     (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV) in
   MAP_EVERY ASSUME_TAC ([hy; mid; head] @ rrt_pq_flatc mid @
                         rrt_pq_flatc defs @ rrt_pq_flatc t2h @
                         rrt_pq_flatc side @ ties @ hsplit @ envf @
                         [isv0; n1] @ rrt_pq_flatc rest));;

(* ------------------------------------------------------------------------- *)
(* The table of derived facts and the facts of the assumptions.              *)
(* ------------------------------------------------------------------------- *)

let rrt_rf_f : (string * thm) list ref = ref [];;
let rrt_rf_asl : (string * thm) list ref = ref [];;
let rrt_rf_put n th = rrt_rf_f := (n,th) :: !rrt_rf_f;;
let rrt_rf_th n =
  try assoc n !rrt_rf_f with Failure _ -> failwith ("rrt_rf_th: " ^ n);;
let rrt_rf_get t = rrt_pq_asm_of t !rrt_rf_asl;;
let rrt_rf_gets s = rrt_rf_get (rrt_parse s);;
let rrt_rf_eqv n = rrt_pq_asm_eq_of (rrt_t2v n) !rrt_rf_asl;;

(* the definition of a ghost (its equation with a read on the right), not a *)
(* case fact such as bdata = word 0                                          *)

let rrt_rf_def n =
  let v = rrt_t2v n in
  snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = v &&
                          not (is_comb(rhs(concl th)) &&
                               rand(rhs(concl th)) = `0`)) !rrt_rf_asl);;
let rrt_rf_is_app name th =
  let (h,_) = strip_comb(concl th) in is_const h && fst(dest_const h) = name;;

(* a conjunction from the table and the assumptions; equations x = x by REFL *)

let rrt_rf_fnd p =
  let l = !rrt_rf_f @ !rrt_rf_asl in
  snd(find (fun (_,th) -> aconv (concl th) p) l);;

let rec rrt_rf_pc p =
  try rrt_rf_fnd p with Failure _ ->
  if is_conj p then CONJ (rrt_rf_pc (lhand p)) (rrt_rf_pc (rand p))
  else if is_eq p && lhs p = rhs p then REFL (lhs p)
  else failwith ("rrt_rf_pc: " ^ string_of_term p);;

(* ------------------------------------------------------------------------- *)
(* The facts that do not depend on the outcome.                              *)
(* ------------------------------------------------------------------------- *)

let rrt_rf_bl = `[conn:int64,4280; cfgp:int64,552; p:int64,952]`;;

let rrt_rf_model_args =
  [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
   `h:H`; `s:armstate`];;

let rrt_rf_mk_bytes a n st =
  subst [a,`a:int64`; n,`n:num`; st,`st:armstate`]
    `read (memory :> bytes(a:int64,n:num)) (st:armstate)`;;
let rrt_rf_mk_b64 a st =
  subst [a,`a:int64`; st,`st:armstate`]
    `read (memory :> bytes64 (a:int64)) (st:armstate)`;;
let rrt_rf_mk_bl a n st =
  subst [a,`a:int64`; n,`n:num`; st,`st:armstate`]
    `read (memory :> bytelist(a:int64,n:num)) (st:armstate)`;;

(* a region that the callee keeps: the bytes at s' are those at s, from the  *)
(* facts of its postcondition and the definitions of the ghosts              *)

let rrt_rf_piece (r:term) : thm =
  let (a,n) = dest_pair r in
  let eqs = filter (fun th -> is_eq(concl th)) (map snd !rrt_rf_asl) in
  let s1 = `s':armstate` and s0 = `s:armstate` in
  try rrt_pq_chain eqs (rrt_rf_mk_bytes a n s1) (rrt_rf_mk_bytes a n s0) 4
  with Failure _ ->
  try MATCH_MP S2N_RRS_B64_KEEP
        (rrt_pq_chain eqs (rrt_rf_mk_b64 a s1) (rrt_rf_mk_b64 a s0) 4)
  with Failure _ ->
  MATCH_MP S2N_RRS_LIST_KEEP
        (rrt_pq_chain eqs (rrt_rf_mk_bl a n s1) (rrt_rf_mk_bl a n s0) 4);;

let rrt_rf_prepare (asl:(string*thm) list) : unit =
  rrt_rf_asl := asl; rrt_rf_f := [];
  rrt_rf_put "hy" (rrt_rf_get s2n_rio_hyps);
  rrt_rf_put "envf"
    (end_itlist CONJ
       (rrt_pq_flatc (MATCH_MP S2N_RRS_ENVF (CONJUNCT1 (rrt_rf_th "hy")))));
  let envf () = rrt_pq_flatc (rrt_rf_th "envf") in
  rrt_rf_put "hrepr" (rrt_rf_gets "heap_repr h s");
  rrt_rf_put "pw" (MP (SPECL rrt_rf_model_args S2N_RRS_MODEL_PW)
                      (CONJ (el 3 (envf())) (rrt_rf_th "hrepr")));
  rrt_rf_put "uniq" (MP (SPECL rrt_rf_model_args S2N_RRS_MODEL_UNIQ)
                        (CONJ (el 3 (envf())) (rrt_rf_th "hrepr")));
  rrt_rf_put "mem_conn" (rrt_rf_gets "MEM (conn,4280) (live h)");
  rrt_rf_put "mem_cfgp" (rrt_rf_gets "MEM (cfgp,552) (live h)");
  rrt_rf_put "mem_p" (rrt_rf_gets "MEM (p,952) (live h)");
  rrt_rf_put "distinct"
    (MP (SPECL [`conn:int64`; `cfgp:int64`; `p:int64`;
                `(live:H->(int64#num)list) h`] S2N_RRS_DISTINCT)
        (end_itlist CONJ
           (map rrt_rf_th ["uniq"; "mem_conn"; "mem_cfgp"; "mem_p"])));
  (* the bytes that the callee keeps, in the form of the blindness premise *)
  let kept_goal = el 12 rrt_kbf_bfh in
  let ths = map rrt_rf_piece (dest_list (rand kept_goal)) in
  rrt_rf_put "kept"
    (rrt_pq_prove (map (fun th -> ("p",th)) ths) kept_goal
       (REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
        ASM_REWRITE_TAC[]));
  let eqs = filter (fun th -> is_eq(concl th)) (map snd !rrt_rf_asl) in
  let a = `word_add conn (word 3585):int64` in
  (* the outcome of the header incomplete keeps the two version bytes (cv); *)
  (* the others keep the bits 1 to 7 of the second (cvb: the version bits)  *)
  rrt_rf_put "bits"
    (try MATCH_MP S2N_RRS_BITS
           (rrt_pq_chain eqs (rrt_rf_mk_bytes a `2` `s':armstate`)
                             (rrt_rf_mk_bytes a `2` `s:armstate`) 4)
     with Failure _ ->
       MATCH_MP S2N_RRT_BITS_VER
         (CONJ (rrt_rf_def "cvb")
               (rrt_rf_gets
                 "!i. 1 <= i /\\ i < 8 ==> \
                  (bit i (read (memory :> bytes8 \
                     (word_add conn (word 3586))) s') <=> bit i cvb)")));
  (* the frame of the callee, for the driver with the isv field 0 *)
  rrt_rf_put "frame"
    (REWRITE_RULE [rrt_rf_gets "~(isv = word 1)"; rrt_rf_eqv "regions2";
                   rrt_rf_eqv "sp2"; rrt_rf_eqv "skh"; rrt_rf_eqv "ssl2";
                   rrt_rf_eqv "rt"]
                  (rrt_rf_get rrt_t2frame_ss));
  (* s2n_int_heap of the entry state *)
  let k = snd(find (fun (_,th) -> rrt_rf_is_app "s2n_mp_K" th) !rrt_rf_asl) in
  let heapk = find (rrt_rf_is_app "s2n_mp_heap_k")
                (rrt_pq_flatc (REWRITE_RULE [s2n_mp_K] k)) in
  let shape = snd(find (fun (_,th) -> rrt_rf_is_app "s2n_int_shape" th)
                       !rrt_rf_asl) in
  let blobs = snd(find (fun (_,th) -> rrt_rf_is_app "s2n_int_blobs" th)
                       !rrt_rf_asl) in
  let split = SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
     `live:H->(int64#num)list`; `h:H`;
     `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`; `s:armstate`]
     S2N_MP_INT_HEAP_SPLIT in
  rrt_rf_put "int_heap"
    (EQ_MP (SYM split) (end_itlist CONJ [shape; blobs; heapk]));;

(* ------------------------------------------------------------------------- *)
(* The facts of an outcome: the heap hp (with the fact heap_repr2 hp s') and *)
(* the ghost state gk = s2n_rio_gf g k.                                      *)
(* ------------------------------------------------------------------------- *)

(* the model of the allocator after the call: the representation of the heap *)
(* hp, the carved blocks live in hp                                          *)

let rrt_rf_carved (hp:term) (repr2:thm) : unit =
  let iff = MP (SPECL [rrt_rf_bl; `heap_repr:H->armstate->bool`;
                       `live:H->(int64#num)list`; hp; `s':armstate`]
                      S2N_HSEE_CARVES_REPR) (rrt_rf_th "distinct") in
  let r = EQ_MP iff (REWRITE_RULE [rrt_rf_eqv "heap_repr2"] repr2) in
  rrt_rf_put "carved_repr" r;
  rrt_rf_put "mem_hp" (REWRITE_RULE [ALL] (CONJUNCT2 r));;

(* the live blocks of the heap before are live in the heap after, from the   *)
(* carved live blocks of h being those of hp                                 *)

let rrt_rf_live_mono (hp:term) (mono:thm) : unit =
  rrt_rf_put "live_mono"
    (MP (SPECL [`conn:int64`; `cfgp:int64`; `p:int64`;
                `live:H->(int64#num)list`; `h:H`; hp] S2N_RRS_LIVE_MONO)
        (end_itlist CONJ
           [rrt_rf_th "pw"; rrt_rf_th "mem_conn"; rrt_rf_th "mem_cfgp";
            rrt_rf_th "mem_p"; mono;
            CONJUNCT2 (rrt_rf_th "carved_repr")]));;

(* the fields of the ghost state gk = s2n_rio_gf g k, and its flight list    *)

let rrt_rf_gf (k:term) : unit =
  let fs = rrt_pq_flatc (SPECL [`g:tls_ghost`; k] S2N_RRS_GF_FIELDS) in
  List.iter (fun th -> rrt_rf_put "gf" th) fs;
  rrt_rf_put "fl_tie"
    (TRANS (el 2 fs) (SYM (rrt_rf_gets "tls_g_fl g = []")));;

(* Kn, Ka and Kr of the head invariant at s', for gk and hp *)

let rrt_rf_kbf (gk:term) (hp:term) : unit =
  let kbf = SPECL (s2n_rio_vars @ [gk; hp; `s:armstate`;
     rrt_t2v "cfgp"; rrt_t2v "p"; rrt_t2v "seqp"; rrt_t2v "mac";
     `s':armstate`]) S2N_RRT_KBF in
  rrt_rf_put "kn_ka_kr"
    (MP kbf (rrt_rf_pc (fst(dest_imp(concl kbf)))));;

let rrt_rf_kn () = rrt_pq_flatc (REWRITE_RULE [s2n_rio_Kn]
                                   (CONJUNCT1 (rrt_rf_th "kn_ka_kr")));;
let rrt_rf_pick name l = find (rrt_rf_is_app name) l;;

(* ------------------------------------------------------------------------- *)
(* The bytes pending when buffer_in is in shape A (bdata = 0: no block, size *)
(* 0, so the cursors are 0) and the header is incomplete: fewer than five.   *)
(* ------------------------------------------------------------------------- *)

let rrt_rf_rest_shape_a () : thm =
  let n x = rrt_rf_gets x in
  let h57 =
    MP (n "bdata = word 0 ==> bsize = word 0 /\\ ball = word 0 /\\ \
           ~bit 2 bfl /\\ bit 1 bfl /\\ val hwc < 5 /\\ val len <= 16384")
       (n "bdata = word 0") in
  let fs = rrt_pq_flatc h57 in
  let bsz0 = el 0 fs and hwc5 = el 4 fs in
  let vb0 = REWRITE_RULE [VAL_WORD_0]
              (AP_TERM `val:int32->num` bsz0) in
  let ireq = AP_TERM `val:int32->num`
               (MP (n "val hwc < 5 ==> ir = iw") hwc5) in
  let facts = [vb0; ireq; hwc5; n "val brc <= val bwc";
               n "val bwc <= val bhwm"; n "val bhwm <= val bsize";
               n "LENGTH (tls_g_rest g) = val hwc + ucnt";
               rrt_rf_def "ucnt"] in
  rrt_pq_prove (map (fun th -> ("a",th)) facts)
    (rrt_parse "LENGTH (tls_g_rest g) < 5") ASM_ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The error of a failed outcome of the header or the fragment is not of the *)
(* blocked type (closed or I/O).                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_RRT_NOT_BLOCKED = prove
 (`!e:int32. (e = word 134217728 \/ e = word 201326592 \/ e = word 67108864) /\
             ~(e = word 201326592)
             ==> ~s2n_drv_blocked_type e`,
  GEN_TAC THEN REWRITE_TAC[s2n_drv_blocked_type] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_MESON_TAC[];
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The stream of the callee is the stream of the ghost state, and the length *)
(* field of its header.                                                      *)
(* ------------------------------------------------------------------------- *)

let rrt_rf_stream_eq () : thm =
  let n x = rrt_rf_gets x in
  rrt_pq_prove
    [("a",n "APPEND hb ub = tls_g_rest g"); ("b",rrt_rf_eqv "inp");
     ("c",rrt_rf_eqv "st");
     ("d",n "inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g")]
    (rrt_parse "APPEND hb (APPEND ub (inp st)) = \
                APPEND (tls_g_rest g) (tls_g_inp g)")
    (REWRITE_TAC[APPEND_ASSOC] THEN ASM_REWRITE_TAC[]);;

let rrt_rf_len_val (stream_eq:thm) (ge5:thm) : thm =
  rrt_pq_prove [("a",rrt_rf_eqv "len"); ("b",stream_eq); ("c",ge5)]
    (rrt_parse "val len = \
                tls_num [EL 3 (APPEND (tls_g_rest g) (tls_g_inp g)); \
                         EL 4 (APPEND (tls_g_rest g) (tls_g_inp g))]")
    (ASM_REWRITE_TAC[S2N_RRT_VAL_U16]);;
