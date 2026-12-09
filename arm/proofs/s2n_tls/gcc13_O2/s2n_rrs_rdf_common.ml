(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE FAILED AND BLOCKED OUTCOMES OF THE CALL OF s2n_read_full_record IN    *)
(* THE SPECIAL CASES OF THE READ DRIVER: the tactics that the proofs of the  *)
(* two statements of s2n_rrs_rdf_spec.ml share.                              *)
(*                                                                           *)
(* The setup puts the hypotheses of a statement in the assumptions, with the *)
(* facts of the head invariant at the entry (the parts of S2N_MP_HEAD_SPLIT, *)
(* the ties of the head) and of the environment. The facts of the case are   *)
(* found in the assumptions by their terms and the derived facts are kept    *)
(* in a table, by name: the model of the allocator (distinct pointers, the   *)
(* carved blocks), the bytes that the callee keeps in the form of the        *)
(* blindness premise, the bits of the version, the frame of the callee with  *)
(* its lists of regions explicit, s2n_int_heap, and the instance of          *)
(* S2N_RRS_KBF for the ghost state and the heap of the outcome.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_call_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_pure.ml";;

(* ------------------------------------------------------------------------- *)
(* The setup.                                                                *)
(* ------------------------------------------------------------------------- *)

let rrs_rf_setup_tac : tactic =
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
   let head = find (fun t -> rrs_pq_has_const "s2n_drv_head" (concl t))
                   (rrs_pq_flatc mid) in
   let ties = rrs_pq_flatc (MATCH_MP S2N_RRS_HEAD_TIES head) in
   let hsplit = rrs_pq_flatc (fst(EQ_IMP_RULE (SPEC_ALL S2N_MP_HEAD_SPLIT)) |>
                              (fun f -> MP f head)) in
   let envf = rrs_pq_flatc (MATCH_MP S2N_RRS_ENVF (CONJUNCT1 hy)) in
   let isv0 =
     MP (MP (SPECL (s2n_rio_vars @ [`s:armstate`]) S2N_RRS_ISV0) hy) mid in
   let isv_is0 = TRANS (rrs_pq_def_of defs "isv") isv0 in
   let n1 = rrs_pq_prove [("a",isv_is0)] `~(isv = word 1:int32)`
     (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV) in
   MAP_EVERY ASSUME_TAC ([hy; mid; head] @ rrs_pq_flatc mid @
                         rrs_pq_flatc defs @ rrs_pq_flatc t2h @
                         rrs_pq_flatc side @ ties @ hsplit @ envf @
                         [isv0; n1] @ rrs_pq_flatc rest));;

(* ------------------------------------------------------------------------- *)
(* The table of derived facts and the facts of the assumptions.              *)
(* ------------------------------------------------------------------------- *)

let rrs_rf_f : (string * thm) list ref = ref [];;
let rrs_rf_asl : (string * thm) list ref = ref [];;
let rrs_rf_put n th = rrs_rf_f := (n,th) :: !rrs_rf_f;;
let rrs_rf_th n =
  try assoc n !rrs_rf_f with Failure _ -> failwith ("rrs_rf_th: " ^ n);;
let rrs_rf_get t = rrs_pq_asm_of t !rrs_rf_asl;;
let rrs_rf_gets s = rrs_rf_get (rrs_parse s);;
let rrs_rf_eqv n = rrs_pq_asm_eq_of (rrs_t2v n) !rrs_rf_asl;;

(* the definition of a ghost (its equation with a read on the right), not a *)
(* case fact such as bdata = word 0                                          *)

let rrs_rf_def n =
  let v = rrs_t2v n in
  snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = v &&
                          not (is_comb(rhs(concl th)) &&
                               rand(rhs(concl th)) = `0`)) !rrs_rf_asl);;
let rrs_rf_is_app name th =
  let (h,_) = strip_comb(concl th) in is_const h && fst(dest_const h) = name;;

(* a conjunction from the table and the assumptions; equations x = x by REFL *)

let rrs_rf_fnd p =
  let l = !rrs_rf_f @ !rrs_rf_asl in
  snd(find (fun (_,th) -> aconv (concl th) p) l);;

let rec rrs_rf_pc p =
  try rrs_rf_fnd p with Failure _ ->
  if is_conj p then CONJ (rrs_rf_pc (lhand p)) (rrs_rf_pc (rand p))
  else if is_eq p && lhs p = rhs p then REFL (lhs p)
  else failwith ("rrs_rf_pc: " ^ string_of_term p);;

(* ------------------------------------------------------------------------- *)
(* The facts that do not depend on the outcome.                              *)
(* ------------------------------------------------------------------------- *)

let rrs_rf_bl = `[conn:int64,4280; cfgp:int64,552; p:int64,952]`;;

let rrs_rf_model_args =
  [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
   `h:H`; `s:armstate`];;

let rrs_rf_mk_bytes a n st =
  subst [a,`a:int64`; n,`n:num`; st,`st:armstate`]
    `read (memory :> bytes(a:int64,n:num)) (st:armstate)`;;
let rrs_rf_mk_b64 a st =
  subst [a,`a:int64`; st,`st:armstate`]
    `read (memory :> bytes64 (a:int64)) (st:armstate)`;;
let rrs_rf_mk_bl a n st =
  subst [a,`a:int64`; n,`n:num`; st,`st:armstate`]
    `read (memory :> bytelist(a:int64,n:num)) (st:armstate)`;;

(* a region that the callee keeps: the bytes at s' are those at s, from the  *)
(* facts of its postcondition and the definitions of the ghosts              *)

let rrs_rf_piece (r:term) : thm =
  let (a,n) = dest_pair r in
  let eqs = filter (fun th -> is_eq(concl th)) (map snd !rrs_rf_asl) in
  let s1 = `s':armstate` and s0 = `s:armstate` in
  try rrs_pq_chain eqs (rrs_rf_mk_bytes a n s1) (rrs_rf_mk_bytes a n s0) 4
  with Failure _ ->
  try MATCH_MP S2N_RRS_B64_KEEP
        (rrs_pq_chain eqs (rrs_rf_mk_b64 a s1) (rrs_rf_mk_b64 a s0) 4)
  with Failure _ ->
  MATCH_MP S2N_RRS_LIST_KEEP
        (rrs_pq_chain eqs (rrs_rf_mk_bl a n s1) (rrs_rf_mk_bl a n s0) 4);;

let rrs_rf_prepare (asl:(string*thm) list) : unit =
  rrs_rf_asl := asl; rrs_rf_f := [];
  rrs_rf_put "hy" (rrs_rf_get s2n_rio_hyps);
  rrs_rf_put "envf"
    (end_itlist CONJ
       (rrs_pq_flatc (MATCH_MP S2N_RRS_ENVF (CONJUNCT1 (rrs_rf_th "hy")))));
  let envf () = rrs_pq_flatc (rrs_rf_th "envf") in
  rrs_rf_put "hrepr" (rrs_rf_gets "heap_repr h s");
  rrs_rf_put "pw" (MP (SPECL rrs_rf_model_args S2N_RRS_MODEL_PW)
                      (CONJ (el 3 (envf())) (rrs_rf_th "hrepr")));
  rrs_rf_put "uniq" (MP (SPECL rrs_rf_model_args S2N_RRS_MODEL_UNIQ)
                        (CONJ (el 3 (envf())) (rrs_rf_th "hrepr")));
  rrs_rf_put "mem_conn" (rrs_rf_gets "MEM (conn,4280) (live h)");
  rrs_rf_put "mem_cfgp" (rrs_rf_gets "MEM (cfgp,552) (live h)");
  rrs_rf_put "mem_p" (rrs_rf_gets "MEM (p,952) (live h)");
  rrs_rf_put "distinct"
    (MP (SPECL [`conn:int64`; `cfgp:int64`; `p:int64`;
                `(live:H->(int64#num)list) h`] S2N_RRS_DISTINCT)
        (end_itlist CONJ
           (map rrs_rf_th ["uniq"; "mem_conn"; "mem_cfgp"; "mem_p"])));
  (* the bytes that the callee keeps, in the form of the blindness premise *)
  let kept_goal = el 12 rrs_kbf_bfh in
  let ths = map rrs_rf_piece (dest_list (rand kept_goal)) in
  rrs_rf_put "kept"
    (rrs_pq_prove (map (fun th -> ("p",th)) ths) kept_goal
       (REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
        ASM_REWRITE_TAC[]));
  let eqs = filter (fun th -> is_eq(concl th)) (map snd !rrs_rf_asl) in
  let a = `word_add conn (word 3585):int64` in
  rrs_rf_put "bits"
    (MATCH_MP S2N_RRS_BITS
       (rrs_pq_chain eqs (rrs_rf_mk_bytes a `2` `s':armstate`)
                         (rrs_rf_mk_bytes a `2` `s:armstate`) 4));
  (* the frame of the callee, for the driver with the isv field 0 *)
  rrs_rf_put "frame"
    (REWRITE_RULE [rrs_rf_gets "~(isv = word 1)"; rrs_rf_eqv "regions2";
                   rrs_rf_eqv "sp2"; rrs_rf_eqv "skh"; rrs_rf_eqv "ssl2"]
                  (rrs_rf_get rrs_t2frame_ss));
  (* s2n_int_heap of the entry state *)
  let k = snd(find (fun (_,th) -> rrs_rf_is_app "s2n_mp_K" th) !rrs_rf_asl) in
  let heapk = find (rrs_rf_is_app "s2n_mp_heap_k")
                (rrs_pq_flatc (REWRITE_RULE [s2n_mp_K] k)) in
  let shape = snd(find (fun (_,th) -> rrs_rf_is_app "s2n_int_shape" th)
                       !rrs_rf_asl) in
  let blobs = snd(find (fun (_,th) -> rrs_rf_is_app "s2n_int_blobs" th)
                       !rrs_rf_asl) in
  let split = SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
     `live:H->(int64#num)list`; `h:H`;
     `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`; `s:armstate`]
     S2N_MP_INT_HEAP_SPLIT in
  rrs_rf_put "int_heap"
    (EQ_MP (SYM split) (end_itlist CONJ [shape; blobs; heapk]));;

(* ------------------------------------------------------------------------- *)
(* The facts of an outcome: the heap hp (with the fact heap_repr2 hp s') and *)
(* the ghost state gk = s2n_rio_gf g k.                                      *)
(* ------------------------------------------------------------------------- *)

(* the model of the allocator after the call: the representation of the heap *)
(* hp, the carved blocks live in hp                                          *)

let rrs_rf_carved (hp:term) (repr2:thm) : unit =
  let iff = MP (SPECL [rrs_rf_bl; `heap_repr:H->armstate->bool`;
                       `live:H->(int64#num)list`; hp; `s':armstate`]
                      S2N_HSEE_CARVES_REPR) (rrs_rf_th "distinct") in
  let r = EQ_MP iff (REWRITE_RULE [rrs_rf_eqv "heap_repr2"] repr2) in
  rrs_rf_put "carved_repr" r;
  rrs_rf_put "mem_hp" (REWRITE_RULE [ALL] (CONJUNCT2 r));;

(* the live blocks of the heap before are live in the heap after, from the   *)
(* carved live blocks of h being those of hp                                 *)

let rrs_rf_live_mono (hp:term) (mono:thm) : unit =
  rrs_rf_put "live_mono"
    (MP (SPECL [`conn:int64`; `cfgp:int64`; `p:int64`;
                `live:H->(int64#num)list`; `h:H`; hp] S2N_RRS_LIVE_MONO)
        (end_itlist CONJ
           [rrs_rf_th "pw"; rrs_rf_th "mem_conn"; rrs_rf_th "mem_cfgp";
            rrs_rf_th "mem_p"; mono;
            CONJUNCT2 (rrs_rf_th "carved_repr")]));;

(* the fields of the ghost state gk = s2n_rio_gf g k, and its flight list    *)

let rrs_rf_gf (k:term) : unit =
  let fs = rrs_pq_flatc (SPECL [`g:tls_ghost`; k] S2N_RRS_GF_FIELDS) in
  List.iter (fun th -> rrs_rf_put "gf" th) fs;
  rrs_rf_put "fl_tie"
    (TRANS (el 2 fs) (SYM (rrs_rf_gets "tls_g_fl g = []")));;

(* Kn, Ka and Kr of the head invariant at s', for gk and hp *)

let rrs_rf_kbf (gk:term) (hp:term) : unit =
  let kbf = SPECL (s2n_rio_vars @ [gk; hp; `s:armstate`;
     rrs_t2v "cfgp"; rrs_t2v "p"; rrs_t2v "seqp"; rrs_t2v "mac";
     `s':armstate`]) S2N_RRS_KBF in
  rrs_rf_put "kn_ka_kr"
    (MP kbf (rrs_rf_pc (fst(dest_imp(concl kbf)))));;

let rrs_rf_kn () = rrs_pq_flatc (REWRITE_RULE [s2n_rio_Kn]
                                   (CONJUNCT1 (rrs_rf_th "kn_ka_kr")));;
let rrs_rf_pick name l = find (rrs_rf_is_app name) l;;
