(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the blindness lemmas of the  *)
(* outcomes in which a record is opened (S2N_RIO_KBLIND_AM, _R and _X of     *)
(* s2n_rrt_kbo_spec.ml and s2n_rio_kblind_x_spec.ml) or fails to decrypt     *)
(* (S2N_RIO_KBLIND_AMC of s2n_rio_kblind_amc_spec.ml), at the state after    *)
(* the call of T2. As S2N_RRT_KBN20 (s2n_rrt_blind_n_lemmas.ml, for the      *)
(* lemma S2N_RIO_KBLIND_N), each is the lemma with its premise on the        *)
(* agreement of the two states replaced by the facts that T2 gives (the      *)
(* frame of T2, the pieces of the connection that its postcondition keeps)   *)
(* and the antecedent of the state s' as the last premise.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_blind_n_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_x_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_kbo_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_amc_spec.ml";;

let rrt_kbg_parts (kb:thm) =
  let (vars0,body0) = strip_forall (concl kb) in
  let (hy,r) = dest_imp body0 in
  let (ante,c) = dest_imp r in
  let j = el 0 (snd (strip_comb c)) in
  let (sv,jb) = dest_abs j in
  let (jant,jcon) = dest_imp jb in
  (vars0,hy,ante,sv,jant,jcon);;

let rrt_kbg_stmt (kb:thm) (pcs:(int*int*bool) list) : term =
  let (vars0,hy,ante,sv,jant,jcon) = rrt_kbg_parts kb in
  list_mk_forall(vars0 @ [`cfgp:int64`; `p:int64`; `seqp:int64`;
                          `mac:int64`; sv],
    mk_imp(list_mk_conj
      ([hy] @ conjuncts ante @
       map (fun i -> el i rrt_bn_bfh) [4;5;6;7;8;9] @ [rrt_kbn_frame] @
       [rrt_bn_wcp_seq; rrt_bn_wcp_mac; rrt_bn_kept_tm pcs;
        el 13 rrt_bn_bfh] @
       [jant]),
     jcon));;

let rrt_kbg_prove (kb:thm) (pcs:(int*int*bool) list) (blind:thm) : thm =
  let (vars0,hy0,ante0,sv,jant,jcon) = rrt_kbg_parts kb in
  prove(rrt_kbg_stmt kb pcs,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let hy = CONJUNCT1 th in
    let cs = rrt_kbf_flatc (CONJUNCT2 th) in
    let get = rrt_kbf_get cs in
    let envf = rrt_kbf_flatc (MATCH_MP S2N_RRS_ENVF (CONJUNCT1 hy)) in
    let cbw_le = rrt_cbw_le_of hy in
    let hrepr = get (el 0 (conjuncts ante0)) in
    let pw = MP (SPECL [`regions:(int64#num)list`; `align:num`;
                        `heap_repr:H->armstate->bool`;
                        `live:H->(int64#num)list`;
                        `alloc:H->num->int64#H`; `free:H->int64->H`;
                        `h:H`; `s:armstate`] S2N_RRS_MODEL_PW)
                (CONJ (el 3 envf) hrepr) in
    let bfh = [el 0 envf; el 1 envf; el 2 envf; cbw_le] @
              map (fun i -> get (el i rrt_bn_bfh)) [4;5;6;7;8;9] @
              [pw; EQ_MP (SYM rrt_kbn_frame_eq) (get rrt_kbn_frame)] @
              [get rrt_bn_wcp_seq; get rrt_bn_wcp_mac;
               get (rrt_bn_kept_tm pcs); get (el 13 rrt_bn_bfh)] in
    let bf = MP (SPEC_ALL blind) (end_itlist CONJ bfh) in
    let kb1 = MP (MP (SPEC_ALL kb) hy)
                 (end_itlist CONJ (map get (conjuncts ante0))) in
    let kb' = CONV_RULE (DEPTH_CONV BETA_CONV)
                (REWRITE_RULE [s2n_rio_blind] kb1) in
    let j = MP (SPEC sv kb') bf in
    let rec getc t = if is_conj t then CONJ (getc (lhand t)) (getc (rand t))
                     else get t in
    ACCEPT_TAC (MP j (getc jant))));;

(* the instances for the 20 pieces of the outcomes with an opened record *)

let S2N_RRT_KAM20_STMT = rrt_kbg_stmt S2N_RIO_KBLIND_AM rrs_conn_pieces;;
let S2N_RRT_KAM20 = rrt_kbg_prove S2N_RIO_KBLIND_AM rrs_conn_pieces
                                  S2N_RRT_BLIND_N20;;
let S2N_RRT_KR20_STMT = rrt_kbg_stmt S2N_RIO_KBLIND_R rrs_conn_pieces;;
let S2N_RRT_KR20 = rrt_kbg_prove S2N_RIO_KBLIND_R rrs_conn_pieces
                                 S2N_RRT_BLIND_N20;;
let S2N_RRT_KX20_STMT = rrt_kbg_stmt S2N_RIO_KBLIND_X rrs_conn_pieces;;
let S2N_RRT_KX20 = rrt_kbg_prove S2N_RIO_KBLIND_X rrs_conn_pieces
                                 S2N_RRT_BLIND_N20;;

(* the instances for the 25 pieces of the outcomes with the error blinding  *)
(* (the header rejected: the callee also keeps cp and spp)                   *)

let S2N_RRT_KAM25_STMT = rrt_kbg_stmt S2N_RIO_KBLIND_AM rrt_pc25;;
let S2N_RRT_KAM25 = rrt_kbg_prove S2N_RIO_KBLIND_AM rrt_pc25
                                  S2N_RRT_BLIND_N25;;
let S2N_RRT_KX25_STMT = rrt_kbg_stmt S2N_RIO_KBLIND_X rrt_pc25;;
let S2N_RRT_KX25 = rrt_kbg_prove S2N_RIO_KBLIND_X rrt_pc25
                                 S2N_RRT_BLIND_N25;;

(* the instance of a lemma whose conclusion is a conjunction of clauses, one *)
(* for each part (S2N_RIO_KBLIND_AMC): the same premises, the conclusion is  *)
(* the clauses at the state s'                                               *)

let rrt_kbc_stmt (kb:thm) (pcs:(int*int*bool) list) : term =
  let (vars0,body0) = strip_forall (concl kb) in
  let (hy,r) = dest_imp body0 in
  let (ante,c) = dest_imp r in
  let j = el 0 (snd (strip_comb c)) in
  let (sv,jb) = dest_abs j in
  list_mk_forall(vars0 @ [`cfgp:int64`; `p:int64`; `seqp:int64`;
                          `mac:int64`; sv],
    mk_imp(list_mk_conj
      ([hy] @ conjuncts ante @
       map (fun i -> el i rrt_bn_bfh) [4;5;6;7;8;9] @ [rrt_kbn_frame] @
       [rrt_bn_wcp_seq; rrt_bn_wcp_mac; rrt_bn_kept_tm pcs;
        el 13 rrt_bn_bfh]),
     jb));;

let rrt_kbc_prove (kb:thm) (pcs:(int*int*bool) list) (blind:thm) : thm =
  let (vars0,body0) = strip_forall (concl kb) in
  let (hy0,r0) = dest_imp body0 in
  let (ante0,c0) = dest_imp r0 in
  let sv = fst(dest_abs (el 0 (snd (strip_comb c0)))) in
  prove(rrt_kbc_stmt kb pcs,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let hy = CONJUNCT1 th in
    let cs = rrt_kbf_flatc (CONJUNCT2 th) in
    let get = rrt_kbf_get cs in
    let envf = rrt_kbf_flatc (MATCH_MP S2N_RRS_ENVF (CONJUNCT1 hy)) in
    let cbw_le = rrt_cbw_le_of hy in
    let hrepr = get (el 0 (conjuncts ante0)) in
    let pw = MP (SPECL [`regions:(int64#num)list`; `align:num`;
                        `heap_repr:H->armstate->bool`;
                        `live:H->(int64#num)list`;
                        `alloc:H->num->int64#H`; `free:H->int64->H`;
                        `h:H`; `s:armstate`] S2N_RRS_MODEL_PW)
                (CONJ (el 3 envf) hrepr) in
    let bfh = [el 0 envf; el 1 envf; el 2 envf; cbw_le] @
              map (fun i -> get (el i rrt_bn_bfh)) [4;5;6;7;8;9] @
              [pw; EQ_MP (SYM rrt_kbn_frame_eq) (get rrt_kbn_frame)] @
              [get rrt_bn_wcp_seq; get rrt_bn_wcp_mac;
               get (rrt_bn_kept_tm pcs); get (el 13 rrt_bn_bfh)] in
    let bf = MP (SPEC_ALL blind) (end_itlist CONJ bfh) in
    let kb1 = MP (MP (SPEC_ALL kb) hy)
                 (end_itlist CONJ (map get (conjuncts ante0))) in
    let kb' = CONV_RULE (DEPTH_CONV BETA_CONV)
                (REWRITE_RULE [s2n_rio_blind] kb1) in
    ACCEPT_TAC (MP (SPEC sv kb') bf)));;

(* the instance for the 25 pieces (the early failure of a record: the parts *)
(* that do not read the decoder of the AEAD contexts)                       *)

let S2N_RRT_KAMC25_STMT = rrt_kbc_stmt S2N_RIO_KBLIND_AMC rrt_pc25;;
let S2N_RRT_KAMC25 = rrt_kbc_prove S2N_RIO_KBLIND_AMC rrt_pc25
                                   S2N_RRT_BLIND_N25;;
