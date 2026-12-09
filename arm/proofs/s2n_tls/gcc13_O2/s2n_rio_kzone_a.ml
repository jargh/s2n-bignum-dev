(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The agreement and classification lemmas of the parts Ka for the lemma     *)
(* S2N_RIO_KBLIND_A (s2n_rio_kblind_a_spec.ml): the zone is that of          *)
(* S2N_RIO_KBLIND_N (s2n_rio_kzone_n.ml: the written set is the same), the   *)
(* region of AWS-LC is outside the read sets (the parts read it through the  *)
(* decoders of its contents), and the agreement lemmas have the equalities   *)
(* of the decoders at the two contents as hypotheses instead of the equality *)
(* of the contents. The read sets are those of a203's lemmas with the        *)
(* region (ka,kl) replaced by (ka,0) (the empty region), so that the zone    *)
(* lemmas of F and N apply to them; the part of the hashes that reads the    *)
(* record MAC of the initial parameters (its last conjunct, the HMAC state   *)
(* in the first 472 bytes of the block, of which the read writes the bytes   *)
(* 40 to 472) is split off.                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_a_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_n_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The certificates: the agreement lemmas with the decoder of the keys.      *)
(* ------------------------------------------------------------------------- *)

let S2N_RKA_CERT_AGREE = prove
 (`!(s:armstate) (s':armstate) pkv ka kl schemes t (chk:int64) cert.
     pkv (read (memory :> bytes(ka,kl)) s') =
     pkv (read (memory :> bytes(ka,kl)) s)
     ==> s2n_agree (s2n_fp_cert chk cert s) s s'
     ==> (s2n_cert_rel pkv ka kl schemes t chk cert s' <=>
          s2n_cert_rel pkv ka kl schemes t chk cert s) /\
         s2n_fp_cert chk cert s' = s2n_fp_cert chk cert s`,
  S2N_AGREE_LEAF_TAC [s2n_fp_cert] [s2n_cert_rel; s2n_fp_cert]
    [S2N_CHAIN_AGREE]);;

let S2N_RKA_CERTS_AGREE = prove
 (`!(s:armstate) (s':armstate) pkv ka kl schemes ps (cs:tls_cert list).
     pkv (read (memory :> bytes(ka,kl)) s') =
     pkv (read (memory :> bytes(ka,kl)) s)
     ==> s2n_agree (s2n_fp_certs ps cs s) s s'
     ==> (s2n_certs_rel pkv ka kl schemes ps cs s' <=>
          s2n_certs_rel pkv ka kl schemes ps cs s) /\
         s2n_fp_certs ps cs s' = s2n_fp_certs ps cs s`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_TAC THEN
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THEN
    REWRITE_TAC[s2n_certs_rel; s2n_fp_certs];
    GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THENL
     [REWRITE_TAC[s2n_certs_rel; s2n_fp_certs];
      REWRITE_TAC[s2n_certs_rel; s2n_fp_certs] THEN
      S2N_AGREE_BODY_TAC [] []
       [S2N_RKA_CERT_AGREE]]]);;

(* ------------------------------------------------------------------------- *)
(* The four parts. The read sets are those of a203's agreement lemmas with   *)
(* (ka,0) for (ka,kl).                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_RKA_AGREE_CFG_REL = prove
 (`!pkv ka kl (conn:int64) cfg (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_cfg_rel ka 0 cfg conn s) s s' /\
     pkv (read (memory :> bytes(ka,kl)) s') =
     pkv (read (memory :> bytes(ka,kl)) s)
     ==> (s2n_cfg_rel pkv ka kl conn cfg s' <=>
          s2n_cfg_rel pkv ka kl conn cfg s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_cfg_rel; s2n_fpl_cfg_rel_c; s2n_fp_cfg_rel]
   [s2n_cfg_rel]
   [S2N_SUITES_AGREE;
    S2N_CODES_AGREE;
    S2N_READ_CODES_AGREE;
    S2N_RKA_CERTS_AGREE;
    S2N_AGREE_DEFAULT_CERTS]);;

let S2N_RKA_AGREE_AEAD = prove
 (`!P ka kl aeadv blkv cipv (conn:int64) ms ss (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_aead ka 0 conn s) s s' /\
     aeadv (read (memory :> bytes(ka,kl)) s') =
     aeadv (read (memory :> bytes(ka,kl)) s) /\
     blkv (read (memory :> bytes(ka,kl)) s') =
     blkv (read (memory :> bytes(ka,kl)) s) /\
     cipv (read (memory :> bytes(ka,kl)) s') =
     cipv (read (memory :> bytes(ka,kl)) s)
     ==> (s2n_int_aead P ka kl aeadv blkv cipv conn ms ss s' <=>
          s2n_int_aead P ka kl aeadv blkv cipv conn ms ss s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_aead; s2n_fpl_aead_c] [s2n_int_aead] []);;

let S2N_RKA_AGREE_KEX = prove
 (`!P ka kl kv (conn:int64) ms fl ss (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_kex ka 0 conn s) s s' /\
     kv (read (memory :> bytes(ka,kl)) s') =
     kv (read (memory :> bytes(ka,kl)) s)
     ==> (s2n_int_kex P ka kl kv conn ms fl ss s' <=>
          s2n_int_kex P ka kl kv conn ms fl ss s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_kex; s2n_fp_kex] [s2n_int_kex] []);;

(* ------------------------------------------------------------------------- *)
(* The hashes without the HMAC state of the initial parameters.              *)
(* ------------------------------------------------------------------------- *)

(* s2n_int_hashes without its last conjunct *)
let s2n_rka_hashes_a =
  let th = REWRITE_RULE[LET_DEF; LET_END_DEF] (SPEC_ALL s2n_int_hashes) in
  let (l,r) = dest_eq (concl th) in
  let cs = conjuncts r in
  let a = list_mk_conj (butlast cs) in
  let (c,args) = strip_comb l in
  let c' = mk_var("s2n_rka_hashes_a",type_of c) in
  new_definition (mk_eq (list_mk_comb(c',args), a));;

let S2N_RKA_HASHES_SPLIT = prove
 (parse_term
   ("!(pc:num) (mds:num->int64) \
       (mdr:num->int64->num->byte list->bool) (ka:int64) (kl:num) \
       (P:tls_prims) (conn:int64) (ms:(byte list)list) (fl:tls_ev list) \
       (s:armstate). \
       s2n_int_hashes pc mds mdr ka kl P conn ms fl s <=> \
       s2n_rka_hashes_a pc mds mdr ka kl P conn ms fl s /\\ " ^
    s2n_rka_mac_at "s"),
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_hashes; s2n_rka_hashes_a; LET_DEF; LET_END_DEF] THEN
  CONV_TAC TAUT);;

(* the read set: that of s2n_fpl_hashes without the record MAC and (ka,kl) *)
let s2n_rka_fpl_hashes_a = new_definition
 `s2n_rka_fpl_hashes_a (pc:num) (conn:int64) (s:armstate) :
    (int64#num)list =
    let hs = read (memory :> bytes64
                (word_add conn (word s2n_connection__handshake__hashes))) s in
    APPEND
     [word_add conn (word s2n_connection__handshake__hashes),8;
      hs,s2n_handshake_hashes_size;
      word_add conn
        (word(s2n_connection__handshake__required_hash_algs + 1)),1;
      word_add conn
        (word(s2n_connection__handshake__required_hash_algs + 2)),1;
      word_add conn
        (word(s2n_connection__handshake__required_hash_algs + 3)),1;
      word_add conn
        (word(s2n_connection__handshake__required_hash_algs + 4)),1;
      word_add conn
        (word(s2n_connection__handshake__required_hash_algs + 5)),1;
      word_add conn
        (word(s2n_connection__handshake__required_hash_algs + 6)),1;
      word_add conn
        (word(s2n_connection__handshake__required_hash_algs + 7)),1;
      word(pc + data_s2n_evp_mds),72]
     (APPEND (s2n_fpl_roots conn s) (s2n_fp_suite conn s))`;;

let S2N_RKA_AGREE_HASHES_A = prove
 (parse_term
   ("!(pc:num) (mds:num->int64) \
       (mdr:num->int64->num->byte list->bool) (ka:int64) (kl:num) \
       (P:tls_prims) (conn:int64) (ms:(byte list)list) (fl:tls_ev list) \
       (s:armstate) (s':armstate). \
       s2n_agree (s2n_rka_fpl_hashes_a pc conn s) s s' /\\ " ^
    s2n_rka_dec_mdr ^ " \
       ==> (s2n_rka_hashes_a pc mds mdr ka kl P conn ms fl s' <=> \
            s2n_rka_hashes_a pc mds mdr ka kl P conn ms fl s)"),
  S2N_AGR_LEAF_TAC
    [s2n_rka_fpl_hashes_a; s2n_fpl_roots; s2n_fp_suite]
    [s2n_rka_hashes_a; s2n_handshake_hashes_gcc13_O2;
     s2n_hash_state_gcc13_O2; s2n_handshake_hashes_ctxs_gcc13_O2;
     s2n_conn_suite; ALL]
    [S2N_AGREE_BE16]);;

(* ------------------------------------------------------------------------- *)
(* The classification of the read sets in the zone of N.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_RKN_ZC_FPL_AEAD = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms0 (s:armstate).
     s2n_rkz_pkg pc ka kl io iol cfg ms0 conn L s /\
     s2n_rkn_pkgc conn L s
     ==> s2n_rkz_zc pc ka kl io iol conn L (s2n_fpl_aead ka kl conn s)`,
  REPEAT GEN_TAC THEN
  S2N_RKN_HEAP_TAC [s2n_fpl_aead; s2n_fpl_aead_c]);;

let S2N_RKN_ZC_FPL_HASHES_A = prove
 (`!pc ka kz io iol (conn:int64) (L:(int64#num)list) cfg ms0
    mds mdr kl P ms fl (s:armstate).
     s2n_rkz_pkg pc ka kz io iol cfg ms0 conn L s /\
     s2n_rkn_pkgc conn L s /\
     s2n_int_hashes pc mds mdr ka kl P conn ms fl s
     ==> s2n_rkz_zc pc ka kz io iol conn L (s2n_rka_fpl_hashes_a pc conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY ASSUME_TAC(S2N_RKN_PKG_FACTS
    (CONJ (ASSUME `s2n_rkz_pkg pc ka kz io iol (cfg:tls_cfg)
               (ms0:(byte list)list) (conn:int64)
               (L:(int64#num)list) (s:armstate)`)
          (ASSUME `s2n_rkn_pkgc (conn:int64) (L:(int64#num)list)
                     (s:armstate)`))) THEN
  SUBGOAL_THEN `~(read (memory :> bytes64 (word_add conn (word 1912)))
                    (s:armstate) = word 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if s2n_agr_is_head "s2n_int_hashes" th then
       ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[s2n_int_hashes; LET_DEF;
                                         LET_END_DEF] th))
       else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (read (memory :> bytes64 (word_add conn (word 1912)))
                       (s:armstate),496) (L:(int64#num)list)`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_disj(concl th) &&
        can (find_term (fun t -> t = `1912`)) (concl th) then
        DISJ_CASES_THEN2
          (fun h0 -> FIRST_X_ASSUM(fun nz -> CONTR_TAC(MP (NOT_ELIM nz) h0)))
          ACCEPT_TAC th else NO_TAC);
    ALL_TAC] THEN
  REWRITE_TAC[s2n_rka_fpl_hashes_a; s2n_fpl_roots;
              S2N_RKZ_ZC_APPEND; S2N_RKZ_ZC_CONS; S2N_RKZ_ZC_NIL;
              S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         S2N_RKZ_LIVE_ATOM_TAC
           `(read (memory :> bytes64 (word_add conn (word 1912)))
               (s:armstate),496)` THEN NO_TAC;
         S2N_RKN_ATOM_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The transfer lemmas: as s2n_rkz_xf_build, with the equalities of the      *)
(* decoders (the antecedents of the agreement lemma that are not the         *)
(* agreement atom) as hypotheses of the transfer lemma.                      *)
(* ------------------------------------------------------------------------- *)

let s2n_rka_xf_build (alem:thm) (zlem:thm) : thm =
  let a = xf_rename_apart "_x" alem and z = xf_rename_apart "_x" zlem in
  let (aants, acon) = xf_flat_imps (concl a) in
  let agr = find xf_is_agree aants in
  let extras = filter (fun t -> not (xf_is_agree t)) aants in
  let (r,s,s') = xf_dest_agree agr in
  let (q',q) = (match acon with
                  Comb(Comb(Const("=",_),l),rr) -> (l,rr)
                | _ -> failwith "s2n_rka_xf_build: not an equivalence") in
  let (zants, zcon) = xf_flat_imps (concl z) in
  let r0 = rand zcon in
  let inst = term_match [] r0 r in
  let z1 = INSTANTIATE_ALL inst z in
  let zants1 = map (instantiate inst) zants in
  let zcon1 = instantiate inst zcon in
  let zargs = snd(strip_comb(rator zcon1)) in
  let w = mk_var("W_x",`:(int64#num)list`) in
  let regions = mk_var("regions_x",`:(int64#num)list`) in
  let live = mk_var("live_x",`:H->(int64#num)list`) in
  let hv = mk_var("h_x",`:H`) in
  let zf = list_mk_icomb "s2n_rkz_zf" (zargs @ [w]) in
  let agr' = list_mk_icomb "s2n_rkz_agr" [w; regions; live; hv; s; s'] in
  let zok = list_mk_icomb "s2n_rkz_zok" (zargs @ [regions; live; hv]) in
  let ant = list_mk_conj ([zf; agr'; zok] @ zants1 @ extras @ [q]) in
  let facts = CONJUNCTS (ASSUME ant) in
  let rec go th =
    if is_imp (concl th) then
      go (MP th (xf_prove_from facts (fst(dest_imp(concl th)))))
    else th in
  let zc_th = go z1 in
  let zf_th = el 0 facts and agr_th = el 1 facts and zok_th = el 2 facts in
  let zca = ISPECL (zargs @ [live; hv; regions; w; r; s; s'])
              S2N_RKZ_ZC_AGREE in
  let ag_th = MP zca (CONJ zf_th (CONJ zc_th (CONJ agr_th zok_th))) in
  let eq_th = MP a (CONJ ag_th (xf_prove_from facts (list_mk_conj extras))) in
  let res = EQ_MP (SYM eq_th) (last facts) in
  let th = DISCH ant res in
  GENL (frees (concl th)) th;;

let s2n_rka_xf_table : (string * thm) list ref = ref [];;

let () =
  s2n_rka_xf_table := map (fun (n,a,z) -> (n, s2n_rka_xf_build a z))
   ["s2n_cfg_rel", S2N_RKA_AGREE_CFG_REL, S2N_RKZ_ZC_FPL_CFG_REL;
    "s2n_int_aead", S2N_RKA_AGREE_AEAD, S2N_RKN_ZC_FPL_AEAD;
    "s2n_int_kex", S2N_RKA_AGREE_KEX, S2N_RKZ_ZC_FPL_KEX;
    "s2n_rka_hashes_a", S2N_RKA_AGREE_HASHES_A, S2N_RKN_ZC_FPL_HASHES_A];;

let S2N_RKA_XFER_ANY_TAC : tactic =
  fun (asl,w) ->
    let (h,_) = strip_comb w in
    let name = (try fst(dest_const h)
                with Failure _ -> failwith "S2N_RKA_XFER_ANY_TAC: head") in
    let xf = (try assoc name !s2n_rka_xf_table
              with Failure _ ->
                failwith ("S2N_RKA_XFER_ANY_TAC: no lemma for " ^ name)) in
    S2N_XFER_TAC xf (asl,w);;
