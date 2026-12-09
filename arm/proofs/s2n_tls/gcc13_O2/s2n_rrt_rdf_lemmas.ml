(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the parts Kn, Ka and Kr of   *)
(* the head invariant at the state after the call of T2, for the outcomes    *)
(* that fail or block (S2N_RRT_KBF: the lemma S2N_RRS_KBF of                *)
(* s2n_rrs_rdf_lemmas.ml for the frame of T2; the lemmas of the model of    *)
(* the allocator and of the kept bytes that it uses are those of that file). *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_blind_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_frame_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* The parts Kn, Ka and Kr of the head invariant at the state after the      *)
(* call: the statement is that of S2N_RIO_KBLIND_F (the hypotheses of the    *)
(* driver, the heap, the ghosts that differ only in what the lemma allows,   *)
(* the part K, s2n_int_heap and s2n_int_bufs at the state before) with the   *)
(* hypotheses of the blindness premise S2N_RRT_BLIND_F (the carved blocks,   *)
(* the frame of the callee, the bytes that it keeps) instead of its          *)
(* conclusion, and the bits that the read keeps; the pairwise distinct       *)
(* pointers of the live blocks come from the model of the allocator.         *)
(* ------------------------------------------------------------------------- *)

(* the hypotheses of the blindness premise: the elements of the right spine *)
(* of its antecedent (one of them, the bound of the callback window, is a   *)
(* conjunction)                                                              *)

let rec rrt_rspine (t:term) : term list =
  match t with
    Comb(Comb(Const("/\\",_),a),b) -> a :: rrt_rspine b
  | _ -> [t];;

let rrt_kbf_vars0,rrt_kbf_body0 = strip_forall S2N_RIO_KBLIND_F_STMT;;
let rrt_kbf_hy,rrt_kbf_r = dest_imp rrt_kbf_body0;;
let rrt_kbf_ante,rrt_kbf_c = dest_imp rrt_kbf_r;;
let rrt_kbf_bfh =
  rrt_rspine (fst (dest_imp (snd (strip_forall S2N_RRT_BLIND_F_STMT))));;
let rrt_kbf_j = el 0 (snd (strip_comb rrt_kbf_c));;
let rrt_kbf_sv,rrt_kbf_jb = dest_abs rrt_kbf_j;;
let rrt_kbf_bits,rrt_kbf_concl = dest_imp rrt_kbf_jb;;

(* the frame of the callee with the lists of regions explicit *)

let rrt_kbf_frame_eq = REWRITE_CONV[MAP] (el 11 rrt_kbf_bfh);;
let rrt_kbf_frame = rhs(concl rrt_kbf_frame_eq);;

let S2N_RRT_KBF_STMT =
  list_mk_forall(rrt_kbf_vars0 @ [`cfgp:int64`; `p:int64`; `seqp:int64`;
                                  `mac:int64`; rrt_kbf_sv],
    mk_imp(list_mk_conj
      ([rrt_kbf_hy] @ conjuncts rrt_kbf_ante @
       map (fun i -> el i rrt_kbf_bfh) [4;5;6;7;8;9] @ [rrt_kbf_frame] @
       map (fun i -> el i rrt_kbf_bfh) [12;13] @
       [rrt_kbf_bits]),
     rrt_kbf_concl));;

let () = if frees S2N_RRT_KBF_STMT <> [] then
  failwith "S2N_RRT_KBF_STMT has frees";;

let rec rrt_kbf_flatc th =
  if is_conj(concl th) then
    rrt_kbf_flatc(CONJUNCT1 th) @ rrt_kbf_flatc(CONJUNCT2 th)
  else [th];;

let rrt_kbf_get (cs:thm list) (t:term) : thm =
  try find (fun th -> concl th = t) cs
  with Failure _ -> failwith ("rrt_kbf_get: " ^ string_of_term t);;

let S2N_RRT_KBF = prove(S2N_RRT_KBF_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let hy = CONJUNCT1 th in
    let cs = rrt_kbf_flatc (CONJUNCT2 th) in
    let get = rrt_kbf_get cs in
    let envf = rrt_kbf_flatc (MATCH_MP S2N_RRS_ENVF (CONJUNCT1 hy)) in
    let cbw_le = rrt_cbw_le_of hy in
    let hrepr = get (el 0 (conjuncts rrt_kbf_ante)) in
    let pw = MP (SPECL [`regions:(int64#num)list`; `align:num`;
                        `heap_repr:H->armstate->bool`;
                        `live:H->(int64#num)list`;
                        `alloc:H->num->int64#H`; `free:H->int64->H`;
                        `h:H`; `s:armstate`] S2N_RRS_MODEL_PW)
                (CONJ (el 3 envf) hrepr) in
    let bfh = [el 0 envf; el 1 envf; el 2 envf; cbw_le] @
              map (fun i -> get (el i rrt_kbf_bfh)) [4;5;6;7;8;9] @
              [pw; EQ_MP (SYM rrt_kbf_frame_eq) (get rrt_kbf_frame)] @
              map (fun i -> get (el i rrt_kbf_bfh)) [12;13] in
    let bf = MP (SPEC_ALL S2N_RRT_BLIND_F) (end_itlist CONJ bfh) in
    let kb = MP (MP (SPEC_ALL S2N_RIO_KBLIND_F) hy)
                (end_itlist CONJ (map get (conjuncts rrt_kbf_ante))) in
    let kb' = CONV_RULE (DEPTH_CONV BETA_CONV)
                (REWRITE_RULE [s2n_rio_blind] kb) in
    let j = MP (SPEC rrt_kbf_sv kb') bf in
    ACCEPT_TAC (MP j (get rrt_kbf_bits))));;
