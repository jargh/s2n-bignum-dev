(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the proof of S2N_RRT_FRAME   *)
(* (s2n_rrt_stmts_spec.ml), the frame of the heap-aware callee (T2) at the   *)
(* instance of its variables is inside the frame of the driver.              *)
(*                                                                           *)
(* The status of the record is 0 at the entry (the head invariant: S2N_RRT_  *)
(* ISV0), so that the frame of T2 is the one of its other branch: the        *)
(* registers, X18, the stack window of the callee below the frame of the    *)
(* driver, the thread-local block, the connection, the sequence number and   *)
(* the MAC state of the record parse, the region of AWS-LC, the callbacks'   *)
(* region, the location of errno, the type of the record and the flag        *)
(* isSSLv2 on the stack of the driver, and the carved regions of the        *)
(* allocator. The lemma S2N_RRT_FRAME_INSIDE of s2n_rrt_frame_lemmas.ml      *)
(* gives the frame of the driver, from the facts SIDE of the state and the   *)
(* hypotheses of the driver.                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_frame_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_lemmas.ml";;

let rrt_fr_def_of (defs:thm) (n:string) : thm =
  find (fun th -> let l = lhs(concl th) in is_var l && fst(dest_var l) = n)
       (s2n_rrs_flat defs);;

let S2N_RRT_FRAME = prove(S2N_RRT_FRAME_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hy = CONJUNCT1 th in
    let r1 = CONJUNCT2 th in
    let mid = CONJUNCT1 r1 in
    let r2 = CONJUNCT2 r1 in
    let defs = CONJUNCT1 r2 in
    let r3 = CONJUNCT2 r2 in
    let r4 = CONJUNCT2 r3 in
    let side = s2n_rrs_flat (CONJUNCT1 r4) in
    let fr = CONJUNCT2 r4 in
    let envf = s2n_rrs_flat (MATCH_MP S2N_RRS_ENVF (CONJUNCT1 hy)) in
    let sk_le = el 2 envf in
    let zero = MATCH_MP S2N_RRS_ZERO_APART (el 1 envf) in
    let cbw_le = rrt_cbw_le_of hy in
    let isv0 =
      MP (MP (SPECL (s2n_rio_vars @ [`s:armstate`]) S2N_RRT_ISV0) hy) mid in
    let isv_is0 = TRANS (rrt_fr_def_of defs "isv") isv0 in
    let n1 = rrt_prove [("a",isv_is0)] `~(isv = word 1:int32)`
      (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV) in
    let fr' = REWRITE_RULE [n1; rrt_fr_def_of defs "regions2";
                            rrt_fr_def_of defs "sp2";
                            rrt_fr_def_of defs "skh";
                            rrt_fr_def_of defs "ssl2";
                            rrt_fr_def_of defs "rt"] fr in
    let ok = el 0 side and exconn = el 1 side and exp = el 2 side
    and seqp_c = el 3 side and mac_c = el 4 side in
    let bl = rand(concl ok) in
    let inside = REWRITE_RULE [MAP] (
      MP (SPECL [`sk:num`; `cbw:num`; `stackpointer:int64`; `tlsb:int64`;
                 `ka:int64`; `kl:num`; `io:int64`; `iol:num`; `eloc:int64`;
                 `regions:(int64#num)list`; bl; `conn:int64`; rrt_t2v "p";
                 rrt_t2v "seqp"; rrt_t2v "mac"] S2N_RRT_FRAME_INSIDE)
         (end_itlist CONJ [sk_le; cbw_le; zero; exconn; exp; seqp_c; mac_c;
                           ok])) in
    ACCEPT_TAC (MP (SPECL [`s:armstate`; `s':armstate`] inside) fr')));;
