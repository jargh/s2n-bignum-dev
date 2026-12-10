(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE HEAD INVARIANT AT THE STATE AFTER A SHORT READ (S2N_RRS_HEAD5).       *)
(*                                                                           *)
(* The call of s2n_read_full_record that returns before the header of the    *)
(* record is complete has read m bytes of the input (the callback blocked,   *)
(* the connection was closed or the callback failed): the ghost state of     *)
(* the outcome is s2n_rio_gf g m (the m bytes are added to the bytes read    *)
(* and to the rest, taken from the input). The lemma says that the head      *)
(* invariant holds at the state after the call for that ghost state and the  *)
(* heap h' (the live blocks of h and possibly the block that the call        *)
(* allocated for buffer_in), from the head invariant at the state before     *)
(* and the facts that the call leaves:                                       *)
(*  - the agreement premise (the bytes outside the written regions, except   *)
(*    the free bytes of the allocator, are as before: the conclusion of      *)
(*    S2N_RRS_BLIND_F) and the bytes of the connection outside the pieces    *)
(*    that the call writes (rrs_bh5_premise);                                *)
(*  - the new values of the fields that the call writes: the six cursors of  *)
(*    header_in and buffer_in (n1, hh, w, hq: the bytes of header_in are the *)
(*    pending bytes and the m new bytes), the blob of buffer_in (the one    *)
(*    that the call allocated, or the old one), wire_bytes_in and the region *)
(*    of the callbacks.                                                      *)
(* The parts of the invariant that read the fields of the stuffers are       *)
(* those of s2n_rrs_bhead_lemmas.ml; those that read AWS-LC's region, the    *)
(* configuration and the other blocks follow from the blindness lemma        *)
(* (S2N_RRS_KBF_AGR); the stored ClientHello, the heap part and the contents *)
(* of handshake.io are S2N_RRS_KX5 (s2n_rrs_kx5_spec.ml, assumed).           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_kx5_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_pure.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_helpers.ml";;

let rrs_h5_head (hv:string) (gv:string) (sv:string) : term =
  parse_term (Printf.sprintf
   "s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
      (cipv:num->int64->C option) kv P cfg conn recvf sendf rctx sctx io iol
      inpf outpf (live:H->(int64#num)list) (%s:H) (%s:tls_ghost)
      (%s:armstate)" hv gv sv);;

(* the case of the blob of buffer_in, with the bounds of the high water mark *)
(* and the freshness of the new block for the heap part                      *)

let rrs_h5_caseab =
  rrs_bh5_caseab_tm
   " /\\ hq <= 16384 /\\ ALL (\\q:int64#num. ~(FST q = nd) /\\
                          nonoverlapping (nd,16384) q)
            ((live:H->(int64#num)list) (h:H))"
   " /\\ hq <= val (read (memory :> bytes32 (word_add conn (word 1680))) s)";;

let rrs_h5_post =
 [`read (memory :> bytelist (word_add (conn:int64) (word 1624),n1))
    (s':armstate) = APPEND (tls_g_rest g) (SUB_LIST (0,m) (tls_g_inp g))`;
  `read (memory :> bytes64 (word_add (conn:int64) (word 2096))) (s':armstate) =
   word_add (read (memory :> bytes64 (word_add conn (word 2096)))
              (s:armstate)) (word m)`;
  `inpf (read (memory :> bytes(io,iol)) (s':armstate)) =
   SUB_LIST (m,LENGTH (tls_g_inp g) - m) (tls_g_inp g)`;
  `outpf (read (memory :> bytes(io,iol)) (s':armstate)) = tls_g_S g`];;

let S2N_RRS_HEAD5_STMT =
  list_mk_forall(s2n_rio_vars @
      [`h':H`; `s:armstate`; `s':armstate`; `m:num`; `nd:int64`; `n1:num`;
       `hh:num`; `w:num`; `hq:num`],
    mk_imp(list_mk_conj
      ([s2n_rio_hyps; rrs_h5_head "h" "g" "s";
        `(heap_repr:H->armstate->bool) (h:H) (s:armstate)`;
        `!b. MEM b ((live:H->(int64#num)list) (h:H)) ==> MEM b (live (h':H))`;
        `tls_srv_reads (P:tls_prims) (cfg:tls_cfg) (g:tls_ghost)`;
        `m <= LENGTH (tls_g_inp (g:tls_ghost)) /\
         LENGTH (tls_g_rest g) + m < 5`;
        rrs_agr_tm; rrs_bh5_premise; rrs_bh5_f1708; rrs_h5_caseab] @
       rrs_bh5_curs @ [hd rrs_bh5_arith; `w:num = n1`] @ rrs_h5_post),
     rrs_h5_head "h'" "s2n_rio_gf g m" "s'"));;

let () = if frees S2N_RRS_HEAD5_STMT <> [] then
  failwith ("S2N_RRS_HEAD5_STMT has frees: " ^
    String.concat " "
      (map (fun v -> fst(dest_var v)) (frees S2N_RRS_HEAD5_STMT)));;

(* ------------------------------------------------------------------------- *)
(* The proof: a function from the theorem of the hypotheses to the           *)
(* conclusion, by the parts.                                                 *)
(* ------------------------------------------------------------------------- *)

let rrs_h5_chead (th:thm) : string =
  try fst(dest_const(fst(strip_comb(concl th)))) with Failure _ -> "";;

let rrs_h5_find (name:string) (l:thm list) : thm =
  try find (fun th -> rrs_h5_chead th = name) l
  with Failure _ -> failwith ("rrs_h5_find: " ^ name);;

let rrs_h5_find_eq (name:string) (l:thm list) : thm =
  try find (fun th ->
    is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = name
     with Failure _ -> false)) l
  with Failure _ -> failwith ("rrs_h5_find_eq: " ^ name);;

(* a conjunction of facts: each conjunct by its term, x = x by REFL *)

let rec rrs_h5_pc (facts:thm list) (p:term) : thm =
  try find (fun th -> aconv (concl th) p) facts with Failure _ ->
  if is_conj p then
    CONJ (rrs_h5_pc facts (lhand p)) (rrs_h5_pc facts (rand p))
  else if is_eq p && lhs p = rhs p then REFL (lhs p)
  else failwith ("rrs_h5_pc: " ^ string_of_term p);;

(* a fact in another form of the same case disjunction *)

let rrs_h5_recase (src:thm) (dst:term) : thm =
  rrs_pq_prove [("a",src)] dst
    (STRIP_ASSUME_TAC src THENL
      [DISJ1_TAC THEN ASM_REWRITE_TAC[]; DISJ2_TAC THEN ASM_REWRITE_TAC[]]);;

(* the arguments of a theorem of the head invariant: the variables of the    *)
(* statement with the heap, the ghost state and the state replaced           *)

let rrs_h5_args (th:thm) (hv:term) (gv:term) (sv:term) : term list =
  map (fun v -> match fst(dest_var v) with
         "h" -> hv | "g" -> gv | "s" -> sv | _ -> v)
      (fst(strip_forall(concl th)));;

let rrs_h5_proof (th:thm) : thm =
  let hy = CONJUNCT1 th in
  let rest = rrs_kbf_flatc (CONJUNCT2 th) in
  let prem = rrs_kbf_get rest rrs_bh5_premise in
  (* the facts that depend on the premise of the pieces of the connection *)
  let withp t = PROVE_HYP prem t in
  let fbytes off len = withp (rrs_bh_field_bytes rrs_bh5_flags off len) in
  (* the parts of the head invariant at the state before *)
  let head = rrs_h5_find "s2n_drv_head" rest in
  let hp = rrs_kbf_flatc
    (MP (fst(EQ_IMP_RULE (SPEC_ALL S2N_MP_HEAD_SPLIT))) head) in
  let kk = rrs_h5_find "s2n_mp_K" hp in
  let kp = rrs_kbf_flatc
    (MP (fst(EQ_IMP_RULE (SPEC_ALL S2N_RIO_K_SPLIT))) kk) in
  let kn = el 0 kp and ka = el 1 kp and kr = el 2 kp in
  let kx = rrs_kbf_flatc (REWRITE_RULE [s2n_rio_Kx] (el 3 kp)) in
  let shape = rrs_h5_find "s2n_int_shape" hp
  and blobs = rrs_h5_find "s2n_int_blobs" hp
  and bufs = rrs_h5_find "s2n_int_bufs" hp
  and inrel = rrs_h5_find "s2n_srv_in_rel" hp
  and posok = rrs_h5_find "s2n_srv_pos_ok" hp
  and status = rrs_h5_find "s2n_srv_in_status" hp
  and iost = rrs_h5_find "s2n_srv_io_state" hp in
  let misc = rrs_h5_find "s2n_rio_misc_wb" kx
  and heapk = rrs_h5_find "s2n_mp_heap_k" kx in
  let hrepr = rrs_kbf_get rest
   `(heap_repr:H->armstate->bool) (h:H) (s:armstate)` in
  let mono = rrs_kbf_get rest
   `!b. MEM b ((live:H->(int64#num)list) (h:H)) ==> MEM b (live (h':H))` in
  let agr = rrs_kbf_get rest rrs_agr_tm in
  let reads = rrs_kbf_get rest
   `tls_srv_reads (P:tls_prims) (cfg:tls_cfg) (g:tls_ghost)` in
  let m1 = rrs_kbf_get rest `m <= LENGTH (tls_g_inp (g:tls_ghost))` in
  let m2 = rrs_kbf_get rest `LENGTH (tls_g_rest (g:tls_ghost)) + m < 5` in
  let f1708 = rrs_kbf_get rest rrs_bh5_f1708 in
  let caseab = rrs_kbf_get rest rrs_h5_caseab in
  let curs = map (rrs_kbf_get rest) rrs_bh5_curs in
  let arith = rrs_h5_pc rest (hd rrs_bh5_arith) in
  let pend = rrs_kbf_get rest (el 0 rrs_h5_post)
  and wb = rrs_kbf_get rest (el 1 rrs_h5_post)
  and inp_tie = rrs_kbf_get rest (el 2 rrs_h5_post)
  and out_tie = rrs_kbf_get rest (el 3 rrs_h5_post) in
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
    `h:H`; `h':H`; `s:armstate`] S2N_RRS_MONO_BLOBS) (CONJ mono blobs)
  and mono_bufs = MP (SPECL [`conn:int64`; `live:H->(int64#num)list`;
    `h:H`; `h':H`; `s:armstate`] S2N_RRS_MONO_BUFS) (CONJ mono bufs) in
  let shape' = part S2N_RRS_SHAPE5 shape
  and blobs' = part S2N_RRS_BLOBS5 mono_blobs
  and bufs' = part S2N_RRS_BUFS5 mono_bufs
  and inrel' = MP (inst S2N_RRS_INREL5)
    (end_itlist CONJ (common @ [rrs_kbf_get rest `w:num = n1`; inrel]))
  and posok' = part S2N_RRS_POSOK5 posok
  and status' = part S2N_RRS_STATUS5 status in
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
  (* the parts Kn, Ka and Kr after the call *)
  let kbf_inst = SPECL (s2n_rio_vars @ [gk; `h':H`; `s:armstate`;
                                         `s':armstate`]) S2N_RRS_KBF_AGR in
  let kbf = MP kbf_inst (rrs_h5_pc facts (fst(dest_imp(concl kbf_inst)))) in
  let kn' = el 0 (rrs_kbf_flatc kbf) and ka' = el 1 (rrs_kbf_flatc kbf)
  and kr' = el 2 (rrs_kbf_flatc kbf) in
  (* the stored ClientHello, the heap part and the contents of handshake.io *)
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
  let int_ch' = el 0 (rrs_kbf_flatc kx5) and heapk' = el 1 (rrs_kbf_flatc kx5)
  and iost' = el 2 (rrs_kbf_flatc kx5) in
  (* wire_bytes_in and the ties of the region of the callbacks *)
  let misc' = MP (SPECL [`conn:int64`; `g:tls_ghost`; `m:num`; `s:armstate`;
                         `s':armstate`] S2N_RRS_MISC_WB5)
                 (end_itlist CONJ [misc; wb; m1]) in
  let inp' = TRANS inp_tie (SYM (el 8 gf))
  and out' = TRANS out_tie (SYM (el 7 gf)) in
  (* the pending input *)
  let lt5 = rrs_kbf_get rest `n1 < 5` in
  let pend' = MP (SPECL [`conn:int64`; `s':armstate`; `n1:num`; `w:num`]
                        S2N_RRS_PENDING5)
                 (end_itlist CONJ [el 1 curs; el 3 curs; el 4 curs; lt5]) in
  let pending' = TRANS (TRANS pend' pend) (SYM (el 6 gf)) in
  (* the abstract part *)
  let inv_abs = rrs_h5_find "tls_inv_abs" hp
  and s_wire = rrs_h5_find_eq "tls_g_S" hp in
  let inv' = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                        `m:num`] S2N_RRS_GF_INV)
                (end_itlist CONJ [reads; inv_abs; s_wire; m1; m2]) in
  let rd' = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `m:num`]
                      S2N_RRS_GF_READS) reads in
  let wire' = rrs_pq_prove
    (map (fun t -> ("p",t)) (REWRITE_RULE [tls_g_wire] s_wire :: fl_nil :: gf))
    `tls_g_S (s2n_rio_gf (g:tls_ghost) m) =
     tls_g_wire (P:tls_prims) (s2n_rio_gf g m)`
    (REWRITE_TAC[tls_g_wire] THEN ASM_REWRITE_TAC[]) in
  (* the head invariant at the state after *)
  let kx' = EQ_MP
    (SYM (SPECL (rrs_h5_args s2n_rio_Kx `h':H` gk `s':armstate`) s2n_rio_Kx))
    (end_itlist CONJ [inp'; out'; int_ch'; misc'; heapk']) in
  let ksplit = SPECL (rrs_h5_args S2N_RIO_K_SPLIT `h':H` gk `s':armstate`)
                     S2N_RIO_K_SPLIT in
  let k' = EQ_MP (SYM ksplit) (end_itlist CONJ [kn'; ka'; kr'; kx']) in
  let hsplit = SPECL (rrs_h5_args S2N_MP_HEAD_SPLIT `h':H` gk `s':armstate`)
                     S2N_MP_HEAD_SPLIT in
  EQ_MP (SYM hsplit)
    (end_itlist CONJ
      [el 0 gf |> (fun _ -> el 2 gf); wire'; inv'; CONJUNCT2 rd'; k';
       pending'; inrel'; posok'; status'; bufs'; shape'; blobs';
       (* the contents of handshake.io, for the hb of the state after *)
       iost']);;

let S2N_RRS_HEAD5 = prove(S2N_RRS_HEAD5_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ACCEPT_TAC (rrs_h5_proof th)));;
