(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the protected record (the    *)
(* AEAD cipher) of S2N_RRT_RDOK: the lengths of the plaintext and of the     *)
(* content of an inner plaintext, the decoder facts of the open relation     *)
(* (the AEAD group is unchanged: the object of the context keeps its value), *)
(* the instances of the blindness lemmas for the parts Ka and Kr (the MAC    *)
(* state of the initial block is kept, the sequence number of the secure     *)
(* block counts the record) and the wire of the record.                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdok_ka.ml";;

(* the lengths of the plaintext and of the content of an inner plaintext   *)

let S2N_RRT_UNPAD_LEN = prove
 (`!(pt:byte list) (cn:byte list) ty np.
     tls_unpad 0 (REVERSE pt) = SOME (cn,ty,np)
     ==> LENGTH pt = np + (1 + LENGTH cn)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TLS_UNPAD] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `LENGTH:byte list->num` o
    check (fun th -> can (find_term (fun t -> is_const t &&
                      fst(dest_const t) = "REPLICATE")) (concl th))) THEN
  REWRITE_TAC[LENGTH_REVERSE; LENGTH_APPEND; LENGTH_REPLICATE; LENGTH] THEN
  ASM_ARITH_TAC);;

(* the decoder facts of the protected record: the AEAD group is unchanged   *)
(* (the object of the context keeps its value), so are the digest group     *)
(* and the key objects (the ties of the AEAD group)                         *)

let rrt_ok_frame_aead (case:thm) : thm list =
  let opf = rrt_ok_open_facts false case in
  let fr = REWRITE_RULE [aead_frame; IN_SING; NOT_IN_EMPTY]
             (el 5 opf) in
  let [axa; axb; axc; kth] = CONJUNCTS fr in
  let ko_def = snd(find (fun (_,th) -> is_eq(concl th) &&
                  (try fst(dest_var(lhs(concl th))) = "ko"
                   with Failure _ -> false)) !rrt_rf_asl) in
  let ao_th = REWRITE_RULE [ko_def; EQF_INTRO case; COND_CLAUSES;
                            injectivity "sum"] kth in
  let a147 = rrt_pq_flatc (MP (rrt_rf_gets "~(c = word (pc + 1017784)) ==> \
      s2n_record_parse_aead_decrypt_contract_gcc13_O2 decf 4096 pc tga opf \
      tlsb ea el ev ka kl aeadv blkv cipv ko OPEN /\\ bit 2 flg /\\ \
      ~bit 0 flg /\\ aeadv am actx = SOME (a,k) /\\ ~(a = 0)") case) in
  let aead_at = el 3 a147 in
  let aeadv_eq = rrt_pq_prove
    [("a",axa); ("n",el 4 opf); ("o",aead_at)]
    (rrt_parse "aeadv am' = aeadv am")
    (REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `q:int64` THEN
     ASM_CASES_TAC `q:int64 = actx` THENL
      [ASM_REWRITE_TAC[]; ASM_MESON_TAC[]]) in
  let blkv_eq = rrt_pq_prove [("a",axb)] (rrt_parse "blkv am' = blkv am")
    (REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[]) in
  let cipv_eq = rrt_pq_prove [("a",axc)] (rrt_parse "cipv am' = cipv am")
    (REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[]) in
  let tie1 = el 1 (rrt_ok_ties_list ()) in
  let tf = rrt_pq_flatc (MP (SPECL [`am':num`; `am:num`] tie1) ao_th) in
  (* mdr, kv, xv, dhv, ro, pkv, scv, sko *)
  [aeadv_eq; blkv_eq; cipv_eq] @ tf;;

(* the instance of the blindness lemma for the parts Ka, protected record *)

let rrt_ok_kam_aead (g1:term) (hp:term) (case:thm) : thm * thm list =
  let fs = rrt_ok_frame_aead case in
  let find_eq nm = find (fun th ->
    try fst(dest_var(rator(lhand(concl th)))) = nm
    with Failure _ -> false) fs in
  let eqs = map find_eq ["aeadv"; "blkv"; "cipv"; "kv"; "pkv"] in
  let mdr_eq = find_eq "mdr" in
  let mdr_fn p =
    rrt_pq_prove [("m",mdr_eq)] p
      (REWRITE_TAC (rrt_ok_am_rw ()) THEN ASM_REWRITE_TAC[]) in
  (rrt_ok_kapply S2N_RRT_KAM20 g1 hp (rrt_ok_dec_jfn eqs mdr_fn), fs);;

(* the keyed MAC state of the initial parameters after the call: the        *)
(* initial block is not the parse block (the secure block), so it is kept,  *)
(* and the relation of the digest contexts is unchanged                     *)

let rrt_ok_macat_aead (kam:thm) (fs:thm list) : thm =
  let n x = rrt_rf_gets x in
  let mac_at = lhand (last (conjuncts (concl kam))) in
  let ks = rrt_ok_k_entry () in
  let hs = rrt_pq_flatc (REWRITE_RULE [s2n_int_hashes; LET_DEF; LET_END_DEF;
             S2N_RRT_WORD_NEST]
             (rrt_rf_pick "s2n_int_hashes" ks)) in
  let keyed_s = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) (last hs) in
  let (sec_nz,ini_nz,ne) = rrt_ok_secfacts () in
  ignore sec_nz;
  let psec = CONJUNCT2 (rrt_rf_th "p_sec") in
  let ini = `read (memory :> bytes64 (word_add conn (word 168)))
              (s:armstate)` in
  let qp' = rrt_pq_prove [("ne",ne); ("ps",psec)]
    (mk_neg(mk_eq(ini,`p:int64`))) (ASM_MESON_TAC[]) in
  let kept = rrt_ok_block_kept ini ini_nz qp' in
  let fk = MP (SPECL [ini; `952`; `40`; `432`; `s:armstate`; `s':armstate`]
                 S2N_RRT_FIELD_KEPT)
    (CONJ (EQT_ELIM(NUM_REDUCE_CONV `40 + 432 <= 952`))
      (CONJ (EQT_ELIM(NUM_REDUCE_CONV `952 < 2 EXP 64`)) kept)) in
  let kept' = rrt_rf_th "kept" in
  let conn576 = rrt_pq_prove [("k",kept')]
    (rrt_parse "read (memory :> bytes(conn,576)) s' = \
                read (memory :> bytes(conn,576)) s")
    (UNDISCH_TAC (concl kept') THEN REWRITE_TAC[ALL] THEN
     CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) in
  let k168 = rrt_kept_eqs `conn:int64` 576 conn576
    (rrt_parse "read (memory :> bytes64 (word_add conn (word 168))) s'") in
  let a33 = n "read (memory :> bytes(ka,kl)) s' = am'" in
  let find_eq nm = find (fun th ->
    try fst(dest_var(rator(lhand(concl th)))) = nm
    with Failure _ -> false) fs in
  let mdr_eq = REWRITE_RULE [SYM a33; rrt_rf_def "am"] (find_eq "mdr") in
  let st = rrt_parse "word_add (read (memory :> bytes64 (word_add conn \
                (word 168))) s) (word 40)" in
  let inst = SPECL [`pc:num`; `mds:num->int64`;
    `mdr:num->int64->num->byte list->bool`; `tls_p_H P`;
    `read (memory :> bytes(ka,kl)) (s:armstate)`;
    `read (memory :> bytes(ka,kl)) (s':armstate)`; st;
    `ictx0:int64`; `ikctx0:int64`; `octx0:int64`; `okctx0:int64`; `0`;
    `mkey0:byte list`; `s:armstate`; `s':armstate`] S2N_RRT_HMAC_KEPT in
  let ptrs = rrt_ok_hs_ptrs () in
  rrt_pq_prove ([("m",mdr_eq); ("f",fk)] @ map (fun th -> ("k",th)) k168)
    mac_at
    (REWRITE_TAC[LET_DEF; LET_END_DEF; S2N_RRT_WORD_NEST] THEN
     CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     REWRITE_TAC k168 THEN
     (X_CHOOSE_THEN `ictx0:int64` (X_CHOOSE_THEN `ikctx0:int64`
       (X_CHOOSE_THEN `octx0:int64` (X_CHOOSE_THEN `okctx0:int64`
         (X_CHOOSE_THEN `mkey0:byte list` (fun kb ->
            let keyed0 = CONJUNCT1 kb in
            let b2_s = CONV_RULE rrt_ok_b2_conv (CONJUNCT2 kb) in
            MAP_EVERY EXISTS_TAC [`ictx0:int64`; `ikctx0:int64`;
                                  `octx0:int64`; `okctx0:int64`;
                                  `mkey0:byte list`] THEN
            CONJ_TAC THENL
             [ACCEPT_TAC (MP inst (CONJ fk (CONJ mdr_eq keyed0)));
              CONV_TAC rrt_ok_b2_conv THEN REWRITE_TAC ptrs THEN
              ACCEPT_TAC b2_s]))))) keyed_s));;

(* the sequence numbers of the record layer after the protected record: the *)
(* callee wrote the client's sequence number of the secure block (the parse *)
(* block): one more, as the model counts the record                        *)

let rrt_ok_kr_aead (g1:term) (hp:term) : thm =
  let n x = rrt_rf_gets x in
  let psec = CONJUNCT2 (rrt_rf_th "p_sec") in
  let nfin1 = rrt_rf_th "nfin1" in
  let a30 = REWRITE_RULE [rrt_rf_th "seqp_eq"; psec; rrt_rf_th "num_seq"]
    (n "read (memory :> bytelist (seqp,8)) s' = tls_uint 8 (tls_num seq + 1)")
  in
  let th_seq = REWRITE_RULE [GSYM S2N_RRT_NPROT_FILTER] a30 in
  let g1f = map snd (filter (fun (nm,_) -> nm = "g1") !rrt_rf_f) in
  let jfn p =
    if not (is_imp p && can (find_term (fun t -> t = `tls_nfin`)) p)
    then failwith "rrt_ok_kr_aead: jfn" else
    rrt_pq_prove ([("a",th_seq); ("n",nfin1)] @ map (fun th -> ("g",th)) g1f)
      p
      (REWRITE_TAC (S2N_RRT_FILTER_APPEND :: g1f) THEN
       REWRITE_TAC[COND_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
       CONV_TAC NUM_REDUCE_CONV) in
  rrt_ok_kapply S2N_RRT_KR20 g1 hp jfn;;
