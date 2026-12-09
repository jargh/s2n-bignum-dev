(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the record is complete and   *)
(* the call fails (S2N_RRT_RDF_CFAIL of s2n_rrt_outcomes_spec.ml), in the    *)
(* two cases of s2n_rrt_cfail_spec.ml: the early failure D1 and the failure  *)
(* after the open D2.                                                        *)
(*                                                                           *)
(* The callee has read the m bytes of the record (the five bytes of the      *)
(* header and the fragment) into the block of buffer_in (that it may have    *)
(* allocated: the heap is h1 if bdata is NULL, h otherwise) and made `in` a  *)
(* view of the data at the offset off of the block (its flags byte is 0 or   *)
(* 4). The bytes read are exactly one record (S2N_RRT_STEP_FAILED_G: stage R *)
(* of s2n_rrt_rdok_stages.ml), and the error is not of the blocked type.     *)
(* The outcome is the failed one of s2n_rio_rdf, with the ghost state        *)
(* s2n_rio_gf g m; its conjuncts are the parts of the invariant at the state *)
(* after the call: the shape, the blobs and the owned blocks of the stuffers *)
(* as for the incomplete fragment (S2N_RRT_RDF_FRAG_F), Kn from the          *)
(* blindness lemma, and the configuration relation from the lemma for        *)
(* AWS-LC's region.                                                          *)
(*  - D1 (the record does not parse: the callee applied the error blinding): *)
(*    it keeps the 13 pieces of the connection of the rejected header (the   *)
(*    25 pieces of s2n_rrt_blind_n_lemmas.ml, as S2N_RRT_RDF_BAD); the       *)
(*    region of AWS-LC changes by the frame of the digest functions (the     *)
(*    null cipher) or of the AEAD (aead_frame) and then by the blinding,     *)
(*    which keeps the random state's ties (rko): the decoder pkv of the      *)
(*    certificate keys is that of the old contents, which is all that the    *)
(*    configuration relation reads (S2N_RIO_KBLIND_AMC: the decryption       *)
(*    contract lets the object of the context of the AEAD change);           *)
(*  - D2 (the open succeeded and the plaintext is rejected: too long, no     *)
(*    inner type, or a content longer than 2^14): with the null cipher the   *)
(*    callee's postcondition gives a success, which the premise X0 != 0      *)
(*    excludes; with an AEAD cipher the result is -1 and the error is a      *)
(*    protocol error or an internal one; the 20 pieces of the connection as  *)
(*    for the open of a record (S2N_RRT_RDOK).                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_cfail_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_fail_common.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdok_final.ml";;

(* the two errors of the failures after the open are not of the blocked type *)

let S2N_RRT_NOT_BLOCKED_CF = prove
 (`!e:int32. (e = word 335544390 \/ e = word 402653201)
             ==> ~s2n_drv_blocked_type e`,
  GEN_TAC THEN REWRITE_TAC[s2n_drv_blocked_type] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

(* the premises: the case first (kept as a theorem too), then those of the   *)
(* outcome                                                                   *)

let rrt_cf_ante : thm ref = ref TRUTH;;
let rrt_cf_case : thm ref = ref TRUTH;;

let rrt_cf_setup_tac : tactic =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> rrt_cf_case := CONJUNCT1 th;
                       rrt_cf_ante := CONJUNCT2 th;
                       ASSUME_TAC (CONJUNCT1 th) THEN
                       MP_TAC (CONJUNCT2 th)) THEN
  rrt_rf_setup_tac;;

(* ------------------------------------------------------------------------- *)
(* D2: the failure after the open.                                           *)
(* ------------------------------------------------------------------------- *)

(* the open relation: the callee opened the record (the early failure is     *)
(* excluded by the first premise)                                            *)

let rrt_cf_open_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) &&
       rrt_pq_has_const "s2n_read_full_record_open_gcc13_O2" (concl th)
    then DISJ_CASES_THEN2
      (fun d ->
         FIRST_X_ASSUM(fun nd ->
           if is_neg(concl nd) && aconv (rand(concl nd)) (concl d)
           then CONTR_TAC (MP (NOT_ELIM nd) d) else NO_TAC))
      (X_CHOOSE_THEN `pt:byte list` (X_CHOOSE_THEN `am':num`
         STRIP_ASSUME_TAC)) th
    else NO_TAC);;

(* the null cipher: the callee's postcondition gives a success, which the    *)
(* premise excludes                                                          *)

let rrt_cf_plain : tactic =
  W(fun (asl,w) ->
    rrt_rf_asl := asl; rrt_rf_f := [];
    let case = rrt_rf_gets "c = word (pc + 1017784)" in
    let post = rrt_ok_plain_posts case in
    let x0 = find (fun th -> aconv (concl th) `read X0 s' = word 0`) post in
    let nx0 = rrt_rf_gets "~(read X0 s' = word 0)" in
    CONTR_TAC (MP (NOT_ELIM nx0) x0));;

(* an AEAD cipher: the failure of the plaintext (the result is -1 and the   *)
(* error is one of the two codes, as the success is excluded)               *)

let rrt_cf_aead_post () : thm =
  let n x = rrt_rf_gets x in
  let a0 = snd(find (fun (_,th) -> rrt_pq_has_const "tls_unpad" (concl th) &&
                                   is_cond(concl th)) !rrt_rf_asl) in
  let nx0 = n "~(read X0 s' = word 0)" in
  rrt_pq_prove [("a",a0); ("x",nx0)]
    (rrt_parse "read X0 s' = word 4294967295 /\\ \
                (read (memory :> bytes32 (word_add tlsb (word 32))) s' = \
                 word 335544390 \\/ \
                 read (memory :> bytes32 (word_add tlsb (word 32))) s' = \
                 word 402653201)")
    (MP_TAC a0 THEN
     COND_CASES_TAC THENL
      [COND_CASES_TAC THENL
        [STRIP_TAC THEN ASM_REWRITE_TAC[];
         COND_CASES_TAC THENL
          [STRIP_TAC THEN ASM_REWRITE_TAC[];
           DISCH_THEN(X_CHOOSE_THEN `cn:byte list` (X_CHOOSE_THEN `ty0:byte`
             (X_CHOOSE_THEN `np:num` STRIP_ASSUME_TAC))) THEN
           ASM_CASES_TAC `2 EXP 14 < LENGTH (cn:byte list)` THENL
            [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
             ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
             FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
             ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[]]]];
       STRIP_TAC THEN ASM_MESON_TAC[]]);;

(* the table of facts for a failure of a record that is complete, in the     *)
(* case bz of the block of buffer_in: the stages M, R and C, the heap and    *)
(* the ghost state                                                           *)

let rrt_cf_prefix (bz:bool) : term =
  rrt_ok_stage_m (); rrt_ok_stage_m2 (); rrt_ok_stage_r ();
  rrt_ok_stage_r2 (); rrt_ok_stage_c ();
  let hp = rrt_ok_hp bz in
  rrt_rf_gf `m:num`;
  rrt_ok_extra ();
  hp;;

(* the step of the machine that fails: the bytes read are one record *)

let rrt_cf_step_failed () : thm =
  let n x = rrt_rf_gets x in
  let eqv x = rrt_rf_eqv x in
  let rw = REWRITE_RULE [eqv "inp"; eqv "outp"; eqv "st";
    n "inpf (read (memory :> bytes (io,iol)) s) = tls_g_inp g";
    n "outpf (read (memory :> bytes (io,iol)) s) = tls_g_S g"] in
  let m_le = rw (n "m <= LENGTH (inp st)") in
  MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `fair_r:bool`; `fair_w:bool`;
             `g:tls_ghost`; `m:num`] S2N_RRT_STEP_FAILED_G)
     (end_itlist CONJ
        [n "tls_srv_reads P cfg g"; n "tls_inv_abs P cfg g";
         n "tls_g_S g = tls_g_wire P g"; m_le; rrt_rf_th "r5_atmost"]);;

(* the failed outcome for the protected record, in the case bz of the heap *)

let rrt_cf_final (bz:bool) (hp:term) : tactic =
  let n x = rrt_rf_gets x in
  let g1 = `s2n_rio_gf (g:tls_ghost) m` in
  let case = n "~(c = word (pc + 1017784))" in
  rrt_rf_put "kn" (rrt_ok_kapply S2N_RRT_KBN20 g1 hp
                     (fun _ -> failwith "no jfn"));
  let knf = rrt_pq_flatc (REWRITE_RULE [s2n_rio_Kn] (rrt_rf_th "kn")) in
  let env = rrt_rf_pick "s2n_srv_env" knf in
  let cfgok = rrt_rf_pick "s2n_cfg_ok" knf in
  let srvheap = rrt_rf_pick "s2n_srv_heap" knf in
  let (kam,_) = rrt_ok_kam_aead g1 hp case in
  let cfgrel = el 0 (rrt_pq_flatc kam) in
  let heap = rrt_fc_heap_view bz hp
    (n "read (memory :> bytes8 (word_add conn (word 1748))) s' = word 4")
    `word 4:byte` S2N_RRT_NBIT0_4 S2N_RRT_KX20 (rrt_fc_feq_prem ()) in
  let post = rrt_cf_aead_post () in
  let x0 = CONJUNCT1 post in
  let not_blocked = MP (SPEC `read (memory :> bytes32
        (word_add tlsb (word 32))) (s':armstate)` S2N_RRT_NOT_BLOCKED_CF)
    (CONJUNCT2 post) in
  rrt_fc_failed hp x0 env cfgok cfgrel srvheap heap not_blocked
    (rrt_cf_step_failed ());;

let rrt_cf_aead (bz:bool) : tactic =
  W(fun (asl,w) ->
    rrt_rn_prepare rrs_conn_pieces asl;
    let hp = rrt_cf_prefix bz in
    rrt_cf_final bz hp);;

let rrt_cf_path (bz:bool) : tactic =
  ASM_CASES_TAC `c = word (pc + 1017784):int64` THENL
   [rrt_cf_plain; rrt_cf_aead bz];;

let S2N_RRT_RDF_CFAIL_D2 = prove(S2N_RRT_RDF_CFAIL_D2_STMT,
  rrt_cf_setup_tac THEN
  rrt_cf_open_tac THEN
  ASM_CASES_TAC `bdata = word 0:int64` THENL
   [rrt_cf_path true; rrt_cf_path false]);;

(* ------------------------------------------------------------------------- *)
(* D1: the early failure.                                                    *)
(* ------------------------------------------------------------------------- *)

(* the case D1 as facts: its conjuncts, and the objects am' and am1 of the   *)
(* region of AWS-LC                                                          *)

let rrt_cf1_open_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if aconv (concl th) rrt_cf_d1 then MAP_EVERY ASSUME_TAC (CONJUNCTS th)
    else NO_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `am':num` STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th) &&
      (try fst(dest_var(fst(dest_exists(concl th)))) = "am'"
       with Failure _ -> false)));;

let rrt_cf1_find_eq (nm:string) (l:thm list) : thm =
  find (fun th ->
    try fst(dest_var(rator(lhand(concl th)))) = nm
    with Failure _ -> false) l;;

let rrt_cf1_ko_def () : thm =
  snd(find (fun (_,th) -> is_eq(concl th) &&
             (try fst(dest_var(lhs(concl th))) = "ko"
              with Failure _ -> false)) !rrt_rf_asl);;

(* the decoders of am' are those of am1 (the tie of the random state)       *)

let rrt_cf1_eqs2 () : thm list =
  let rko_tie = el 6 (rrt_ok_ties_list ()) in
  rrt_pq_flatc (MP (SPECL [`am':num`; `am1:num`] rko_tie)
                   (rrt_rf_gets "(rko:num->R) am' = rko am1"));;

(* the configuration relation reads AWS-LC's region only through the        *)
(* decoder pkv of the certificate keys: it is that of the old contents, by   *)
(* the frame of the digest functions (the null cipher) or of the AEAD (the   *)
(* decoders of the library are tied: the ties of the group of the cipher     *)
(* and of the random state) and the blinding (the random state), whatever    *)
(* becomes of the object of the decryption: S2N_RIO_KBLIND_AMC              *)

let rrt_cf1_cfgrel (g1:term) (hp:term) (case:thm) (nullc:bool) : thm =
  let n x = rrt_rf_gets x in
  let eqs1 =
    if nullc then begin
      let fr = REWRITE_RULE [s2n_hmac_frame]
        (MP (n "c = word (pc + 1017784) ==> \
                s2n_hmac_frame mdr ko am [ictx; octx] am1") case) in
      let mo_th = REWRITE_RULE [rrt_cf1_ko_def (); EQT_INTRO case;
                                COND_CLAUSES; injectivity "sum"]
                    (CONJUNCT2 fr) in
      rrt_pq_flatc (MP (SPECL [`am1:num`; `am:num`]
                          (el 0 (rrt_ok_ties_list ()))) mo_th)
    end else begin
      let fr = REWRITE_RULE [aead_frame; IN_SING; NOT_IN_EMPTY]
        (MP (n "~(c = word (pc + 1017784)) ==> \
                aead_frame aeadv blkv cipv ko am {actx} {} {} am1") case) in
      let ao_th = REWRITE_RULE [rrt_cf1_ko_def (); EQF_INTRO case;
                                COND_CLAUSES; injectivity "sum"]
                    (last (CONJUNCTS fr)) in
      rrt_pq_flatc (MP (SPECL [`am1:num`; `am:num`]
                          (el 1 (rrt_ok_ties_list ()))) ao_th)
    end in
  let eqs2 = rrt_cf1_eqs2 () in
  let pkv_eq = TRANS (rrt_cf1_find_eq "pkv" eqs2)
                     (rrt_cf1_find_eq "pkv" eqs1) in
  let kamc = rrt_ok_kapply S2N_RRT_KAMC25 g1 hp
               (fun _ -> failwith "no jfn") in
  let cfg_imp = CONJUNCT1 kamc in
  let prem = fst(dest_imp(concl cfg_imp)) in
  let pe = rrt_pq_prove [("e",pkv_eq)] prem
    (REWRITE_TAC (rrt_ok_am_rw ()) THEN ASM_REWRITE_TAC[]) in
  MP cfg_imp pe;;

(* the failed outcome, in the cases bz of the heap and nullc of the cipher *)

let rrt_cf1_final (bz:bool) (nullc:bool) (hp:term) : tactic =
  let n x = rrt_rf_gets x in
  let g1 = `s2n_rio_gf (g:tls_ghost) m` in
  let case = n (if nullc then "c = word (pc + 1017784)"
                else "~(c = word (pc + 1017784))") in
  let kn = rrt_ok_kapply S2N_RRT_KBN25 g1 hp (fun _ -> failwith "no jfn") in
  let knf = rrt_pq_flatc (REWRITE_RULE [s2n_rio_Kn] kn) in
  let env = rrt_rf_pick "s2n_srv_env" knf in
  let cfgok = rrt_rf_pick "s2n_cfg_ok" knf in
  let srvheap = rrt_rf_pick "s2n_srv_heap" knf in
  let cfgrel = rrt_cf1_cfgrel g1 hp case nullc in
  (* the flags byte of in is 0 or 4: its bit 0 is clear *)
  let a12 = n "read (memory :> bytes8 (word_add conn (word 1748))) s' = \
               word 0 \\/ \
               read (memory :> bytes8 (word_add conn (word 1748))) s' = \
               word 4" in
  let nb0 = rrt_pq_prove [("a",a12)]
    (rrt_parse "~bit 0 (read (memory :> bytes8 (word_add conn \
                  (word 1748))) s')")
    (STRIP_ASSUME_TAC a12 THENL
      [ASM_REWRITE_TAC[S2N_RRT_NBIT0_0]; ASM_REWRITE_TAC[S2N_RRT_NBIT0_4]]) in
  let ifl = rrt_fc_rd 8 1748 "s'" in
  let heap = rrt_fc_heap_view bz hp (REFL ifl) ifl nb0 S2N_RRT_KX25
    (rrt_fc_feq_of [1629,27; 1668,4; 1752,40; 1796,300]) in
  let not_blocked = REWRITE_RULE [S2N_RRT_RFC_DRV_BLOCKED]
    (n "~s2n_rfc_blocked_type (read (memory :> bytes32 (word_add tlsb \
         (word 32))) s')") in
  rrt_fc_failed hp (n "read X0 s' = word 4294967295") env cfgok cfgrel
    srvheap heap not_blocked (rrt_cf_step_failed ());;

let rrt_cf1_path (bz:bool) (nullc:bool) : tactic =
  W(fun (asl,w) ->
    rrt_rn_prepare rrt_pc25 asl;
    let hp = rrt_cf_prefix bz in
    rrt_cf1_final bz nullc hp);;

let S2N_RRT_RDF_CFAIL_D1 = prove(S2N_RRT_RDF_CFAIL_D1_STMT,
  rrt_cf_setup_tac THEN
  rrt_cf1_open_tac THEN
  ASM_CASES_TAC `bdata = word 0:int64` THENL
   [ASM_CASES_TAC `c = word (pc + 1017784):int64` THENL
     [rrt_cf1_path true true; rrt_cf1_path true false];
    ASM_CASES_TAC `c = word (pc + 1017784):int64` THENL
     [rrt_cf1_path false true; rrt_cf1_path false false]]);;

(* the outcome from the two cases (built from the theorems, not by          *)
(* MATCH_MP_TAC, which takes minutes with the 200 variables of the           *)
(* statement)                                                                *)

let S2N_RRT_RDF_CFAIL =
  let vars = fst(strip_forall S2N_RRT_RDF_CFAIL_STMT) in
  let (ante,cncl) = dest_imp (snd(strip_forall S2N_RRT_RDF_CFAIL_STMT)) in
  let lem = TAUT `!p a c. ((p /\ a ==> c) /\ (~p /\ a ==> c))
                          ==> (a ==> c)` in
  let th = GENL vars
    (MP (SPECL [rrt_cf_d1; ante; cncl] lem)
        (CONJ (SPECL vars S2N_RRT_RDF_CFAIL_D1)
              (SPECL vars S2N_RRT_RDF_CFAIL_D2))) in
  if aconv (concl th) S2N_RRT_RDF_CFAIL_STMT then th
  else failwith "S2N_RRT_RDF_CFAIL: the statement differs";;
