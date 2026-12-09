(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CONFIGURATION AND THE HEAP PARTS OF THE HEAD INVARIANT AT THE STATE   *)
(* AFTER A SHORT READ (S2N_RRS_IH5).                                         *)
(*                                                                           *)
(* The failed outcome of s2n_rio_rdf (the callee returns -1 with the         *)
(* connection closed, an I/O error or a failed allocation) carries, besides  *)
(* the environment and the checks of the configuration, the relation of the *)
(* configuration to AWS-LC's region (s2n_cfg_rel), the heap part of the      *)
(* connection (s2n_srv_heap) and s2n_int_heap (the shape and the blobs of    *)
(* the stuffers and the blocks that the connection owns), at the state after *)
(* the call, for the heap of the callee. They are parts of the head          *)
(* invariant at the state after a short read (S2N_RRS_HEAD5 of               *)
(* s2n_rrs_head5_proof.ml), but the failure of the allocation of buffer_in   *)
(* does not give the bytes of header_in that HEAD5 uses for the pending     *)
(* input: this lemma has the hypotheses of HEAD5 without the three facts     *)
(* about the bytes read (the bytes of header_in, wire_bytes_in, the tie of   *)
(* the input), the abstract facts about the ghost state and the bound on m.  *)
(* The messages of s2n_int_heap are those of g: the ghost state of the       *)
(* outcome, s2n_rio_gf g m, has the same trace and no flight.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_head5_proof.ml";;

let S2N_RRS_IH5_STMT =
  list_mk_forall(s2n_rio_vars @
      [`h':H`; `s:armstate`; `s':armstate`; `m:num`; `nd:int64`; `n1:num`;
       `hh:num`; `w:num`; `hq:num`],
    mk_imp(list_mk_conj
      ([s2n_rio_hyps; rrs_h5_head "h" "g" "s";
        `(heap_repr:H->armstate->bool) (h:H) (s:armstate)`;
        `!b. MEM b ((live:H->(int64#num)list) (h:H)) ==> MEM b (live (h':H))`;
        rrs_agr_tm; rrs_bh5_premise; rrs_bh5_f1708; rrs_h5_caseab] @
       rrs_bh5_curs @ [hd rrs_bh5_arith]),
     `s2n_cfg_rel pkv ka kl conn cfg (s':armstate) /\
      s2n_srv_heap conn live (h':H) s' /\
      s2n_int_heap pc cfg conn live h'
        (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s'`));;

let () = if frees S2N_RRS_IH5_STMT <> [] then
  failwith ("S2N_RRS_IH5_STMT has frees: " ^
    String.concat " "
      (map (fun v -> fst(dest_var v)) (frees S2N_RRS_IH5_STMT)));;

(* ------------------------------------------------------------------------- *)
(* The proof: the parts of rrs_h5_proof that the three facts need.           *)
(* ------------------------------------------------------------------------- *)

let rrs_ih5_proof (th:thm) : thm =
  let hy = CONJUNCT1 th in
  let rest = rrs_kbf_flatc (CONJUNCT2 th) in
  let prem = rrs_kbf_get rest rrs_bh5_premise in
  let withp t = PROVE_HYP prem t in
  let fbytes off len = withp (rrs_bh_field_bytes rrs_bh5_flags off len) in
  (* the parts of the head invariant at the state before *)
  let head = rrs_h5_find "s2n_drv_head" rest in
  let hp = rrs_kbf_flatc
    (MP (fst(EQ_IMP_RULE (SPEC_ALL S2N_MP_HEAD_SPLIT))) head) in
  let kk = rrs_h5_find "s2n_mp_K" hp in
  let kp = rrs_kbf_flatc
    (MP (fst(EQ_IMP_RULE (SPEC_ALL S2N_RIO_K_SPLIT))) kk) in
  let kx = rrs_kbf_flatc (REWRITE_RULE [s2n_rio_Kx] (el 3 kp)) in
  let shape = rrs_h5_find "s2n_int_shape" hp
  and blobs = rrs_h5_find "s2n_int_blobs" hp
  and bufs = rrs_h5_find "s2n_int_bufs" hp
  and iost = rrs_h5_find "s2n_srv_io_state" hp in
  let heapk = rrs_h5_find "s2n_mp_heap_k" kx in
  let hrepr = rrs_kbf_get rest
   `(heap_repr:H->armstate->bool) (h:H) (s:armstate)` in
  let mono = rrs_kbf_get rest
   `!b. MEM b ((live:H->(int64#num)list) (h:H)) ==> MEM b (live (h':H))` in
  let agr = rrs_kbf_get rest rrs_agr_tm in
  let f1708 = rrs_kbf_get rest rrs_bh5_f1708 in
  let caseab = rrs_kbf_get rest rrs_h5_caseab in
  let curs = map (rrs_kbf_get rest) rrs_bh5_curs in
  let arith = rrs_h5_pc rest (hd rrs_bh5_arith) in
  (* the ghost state of the outcome *)
  let gk = `s2n_rio_gf (g:tls_ghost) m` in
  let gf = rrs_kbf_flatc (SPECL [`g:tls_ghost`; `m:num`] S2N_RRS_GF_FIELDS) in
  let fl_nil = rrs_h5_find_eq "tls_g_fl" hp in
  let fl_tie = TRANS (el 2 gf) (SYM fl_nil) in
  (* the case of the blob of buffer_in, as the parts need it *)
  let case_bh = rrs_h5_recase caseab rrs_bh5_caseab in
  let case_kx = rrs_h5_recase caseab rrs_kx5_caseab in
  (* the parts that read the fields of the stuffers *)
  let size5 =
    let shape' = CONV_RULE (rrs_bh_pred_conv [s2n_int_shape; ALL]) shape in
    find (fun t -> aconv (concl t)
      `read (memory :> bytes32 (word_add (conn:int64) (word 1640)))
            (s:armstate) = word 5`) (rrs_kbf_flatc shape') in
  let common = [prem; f1708; case_bh] @ curs @ [arith; size5] in
  let inst l = SPECL [`conn:int64`; `s:armstate`; `s':armstate`; `nd:int64`;
                      `live:H->(int64#num)list`; `h':H`; `n1:num`; `hh:num`;
                      `w:num`; `hq:num`] l in
  let part l ps = MP (inst l) (end_itlist CONJ (common @ [ps])) in
  let mono_blobs = MP (SPECL [`conn:int64`; `live:H->(int64#num)list`;
    `h:H`; `h':H`; `s:armstate`] S2N_RRS_MONO_BLOBS) (CONJ mono blobs) in
  let shape' = part S2N_RRS_SHAPE5 shape
  and blobs' = part S2N_RRS_BLOBS5 mono_blobs in
  (* the bits of the version byte that the read keeps *)
  let bits = MATCH_MP S2N_RRS_BITS (fbytes 3585 2) in
  (* s2n_int_heap at the state before, from its parts *)
  let ms = `tls_ev_msgs (APPEND (tls_g_tr (g:tls_ghost)) (tls_g_fl g))` in
  let int_heap = EQ_MP
    (SYM (SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
                 `live:H->(int64#num)list`; `h:H`; ms; `s:armstate`]
                S2N_MP_INT_HEAP_SPLIT))
    (end_itlist CONJ [shape; blobs; heapk]) in
  let facts = [hy; hrepr; mono; kk; int_heap; bufs; agr; bits; fl_tie] @ gf in
  (* the parts Kn and Ka after the call *)
  let kbf_inst = SPECL (s2n_rio_vars @ [gk; `h':H`; `s:armstate`;
                                         `s':armstate`]) S2N_RRS_KBF_AGR in
  let kbf = MP kbf_inst (rrs_h5_pc facts (fst(dest_imp(concl kbf_inst)))) in
  let kbf_parts = rrs_kbf_flatc kbf in
  let kn' = rrs_kbf_flatc (REWRITE_RULE [s2n_rio_Kn] (el 0 kbf_parts))
  and ka' = rrs_kbf_flatc (REWRITE_RULE [s2n_rio_Ka] (el 1 kbf_parts)) in
  let srv_heap' = rrs_h5_find "s2n_srv_heap" kn'
  and cfg_rel' = rrs_h5_find "s2n_cfg_rel" ka' in
  (* the heap part, from the stored ClientHello's lemma *)
  let kept3 = rrs_pq_prove
    (map (fun t -> ("p",t)) [fbytes 1712 40; fbytes 1792 4; fbytes 3585 2])
    rrs_kx5_kept3
    (REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
     ASM_REWRITE_TAC[]) in
  let kx5_inst = SPECL (s2n_rio_vars @ [gk; `h':H`; `s:armstate`;
                         `s':armstate`; `nd:int64`]) S2N_RRS_KX5 in
  let kx5 = MP kx5_inst
    (rrs_h5_pc (kept3 :: case_kx :: f1708 :: fl_nil :: iost :: facts)
               (fst(dest_imp(concl kx5_inst)))) in
  let heapk' = el 1 (rrs_kbf_flatc kx5) in
  (* the messages of the ghost state of the outcome are those of g *)
  let ms_eq = rrs_pq_prove (map (fun t -> ("p",t)) (fl_nil :: gf))
    `tls_ev_msgs (APPEND (tls_g_tr (s2n_rio_gf (g:tls_ghost) m))
                         (tls_g_fl (s2n_rio_gf g m))) =
     tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`
    (ASM_REWRITE_TAC[]) in
  let heapk'' = REWRITE_RULE [ms_eq] heapk' in
  let int_heap' = EQ_MP
    (SYM (SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
                 `live:H->(int64#num)list`; `h':H`; ms; `s':armstate`]
                S2N_MP_INT_HEAP_SPLIT))
    (end_itlist CONJ [shape'; blobs'; heapk'']) in
  end_itlist CONJ [cfg_rel'; srv_heap'; int_heap'];;

let S2N_RRS_IH5 = prove(S2N_RRS_IH5_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ACCEPT_TAC (rrs_ih5_proof th)));;
