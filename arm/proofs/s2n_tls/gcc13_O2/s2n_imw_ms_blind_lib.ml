(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE LIBRARY OF THE BLINDNESS LEMMAS OF THE MESSAGE SEND (S2N_IMS_BLIND    *)
(* and S2N_IMS_BLIND_K4 of s2n_imw_ms_spec.ml; the proof of S2N_IMS_BLIND is *)
(* in s2n_imw_ms_blind_proof.ml). The method is that of s2n_ikh_zone.ml: a   *)
(* part of the invariant holds at a state s' that agrees with the state s at *)
(* which it holds on its read set, and the read set is in a zone that the    *)
(* window of the call (the regions that it writes) does not meet. The window *)
(* here has a region inside the connection (fields), a region inside a block *)
(* that the connection owns (the blob of out) and two regions inside the     *)
(* blocks of the crypto parameters (the sequence numbers): the zone of       *)
(* s2n_imw_ms_blind_zone.ml has the holes. The states agree outside the      *)
(* window except on the bytes that are in no live block and in none of the   *)
(* regions of the carved model of the statement (the free bytes of the       *)
(* allocator), as in the read driver.                                        *)
(*                                                                           *)
(* The sections: the agreement lemmas of the parts that read the memory of   *)
(* AWS-LC through decoders (the equalities of the decoders replace that of   *)
(* the memory); the bytes of the window from the statement (S2N_IMB_BAG);    *)
(* the facts about the blob of out, the blocks that the connection owns and  *)
(* the environment; the lemmas of the zone (monotonicity from the zone with  *)
(* the parameter blocks as pieces, the tails of the blocks, the live blocks  *)
(* of the carved model); the monotonicity of the parts that mention the live *)
(* blocks; the classification lemmas and the transfer lemmas of the parts    *)
(* (the table imb_tbl).                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ikh_iwf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_blind_zone.ml";;

(* ------------------------------------------------------------------------- *)
(* The agreement lemmas of the parts that read the memory of AWS-LC through  *)
(* decoders: the read set without that region, and the equalities of the     *)
(* decoders of the two contents as hypotheses.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_IMB_AGR_HASHES_DEC = prove
 (`!pc mds mdr ka kl P (conn:int64) ms fl (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_hashes_c pc conn s) s s' /\
     mdr (read (memory :> bytes(ka,kl)) s') =
     mdr (read (memory :> bytes(ka,kl)) s)
     ==> (s2n_int_hashes pc mds mdr ka kl P conn ms fl s' <=>
          s2n_int_hashes pc mds mdr ka kl P conn ms fl s)`,
  S2N_AGR_LEAF_TAC
    [s2n_fpl_hashes_c; s2n_fpl_roots; s2n_fp_suite]
    [s2n_int_hashes; s2n_handshake_hashes_gcc13_O2;
     s2n_hash_state_gcc13_O2; s2n_handshake_hashes_ctxs_gcc13_O2;
     s2n_hmac_keyed_gcc13_O2; s2n_hmac_ctxs_gcc13_O2;
     s2n_conn_suite; ALL]
    [S2N_AGREE_BE16]);;

let S2N_IMB_CERT_AGREE_DEC = prove
 (`!(s:armstate) (s':armstate) pkv ka kl schemes t (chk:int64) cert.
     pkv (read (memory :> bytes(ka,kl)) s') =
     pkv (read (memory :> bytes(ka,kl)) s)
     ==> s2n_agree (s2n_fp_cert chk cert s) s s'
     ==> (s2n_cert_rel pkv ka kl schemes t chk cert s' <=>
          s2n_cert_rel pkv ka kl schemes t chk cert s) /\
         s2n_fp_cert chk cert s' = s2n_fp_cert chk cert s`,
  S2N_AGREE_LEAF_TAC [s2n_fp_cert] [s2n_cert_rel; s2n_fp_cert]
    [S2N_CHAIN_AGREE]);;

let S2N_IMB_CERTS_AGREE_DEC = prove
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
       [S2N_IMB_CERT_AGREE_DEC]]]);;

let S2N_IMB_AGR_CFG_REL_DEC = prove
 (`!pkv ka kl (conn:int64) cfg (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_cfg_rel_c cfg conn s) s s' /\
     pkv (read (memory :> bytes(ka,kl)) s') =
     pkv (read (memory :> bytes(ka,kl)) s)
     ==> (s2n_cfg_rel pkv ka kl conn cfg s' <=>
          s2n_cfg_rel pkv ka kl conn cfg s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_cfg_rel_c; s2n_fp_cfg_rel]
   [s2n_cfg_rel]
   [S2N_SUITES_AGREE;
    S2N_CODES_AGREE;
    S2N_READ_CODES_AGREE;
    S2N_IMB_CERTS_AGREE_DEC;
    S2N_AGREE_DEFAULT_CERTS]);;

let s2n_imb_fpl_kex_nk = new_definition
 `s2n_imb_fpl_kex_nk (conn:int64) (s:armstate) :
    (int64#num)list =
    APPEND [word_add conn
              (word (s2n_connection__kex_params__server_ecc_evp_params +
                     s2n_ecc_evp_params__evp_pkey)),8;
            word_add conn
              (word (s2n_connection__kex_params__client_ecc_evp_params +
                     s2n_ecc_evp_params__evp_pkey)),8;
            word_add conn
              (word (s2n_connection__kex_params__server_ecc_evp_params +
                     s2n_ecc_evp_params__negotiated_curve)),8;
            word_add conn
              (word (s2n_connection__kex_params__client_ecc_evp_params +
                     s2n_ecc_evp_params__negotiated_curve)),8;
            word_add conn (word (
  s2n_connection__kex_params__server_kem_group_params__ecc_params +
  s2n_ecc_evp_params__evp_pkey)),8]
      (s2n_fp_kex conn s)`;;

let S2N_IMB_AGR_KEX_DEC = prove
 (`!P ka kl kv (conn:int64) ms fl ss (s:armstate) (s':armstate).
     s2n_agree (s2n_imb_fpl_kex_nk conn s) s s' /\
     kv (read (memory :> bytes(ka,kl)) s') =
     kv (read (memory :> bytes(ka,kl)) s)
     ==> (s2n_int_kex P ka kl kv conn ms fl ss s' <=>
          s2n_int_kex P ka kl kv conn ms fl ss s)`,
  S2N_AGREE_LEAF_TAC [s2n_imb_fpl_kex_nk; s2n_fp_kex] [s2n_int_kex] []);;

(* ------------------------------------------------------------------------- *)
(* The read sets of the heap part and the buffers without the flags of the   *)
(* connection that the call keeps.                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_imb_fpl_hi_hio = new_definition
 `s2n_imb_fpl_hi_hio (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__handshake__io),8;
     word_add (word_add conn (word s2n_connection__handshake__io)) (word 8),4;
     word_add conn (word (s2n_connection__handshake__io + 8)),4]`;;

let s2n_imb_fpl_hi_c = new_definition
 `s2n_imb_fpl_hi_c (conn:int64) : (int64#num)list =
    APPEND (s2n_fpl_hi_stuffer conn s2n_connection__header_in)
     (APPEND (s2n_fpl_hi_stuffer conn s2n_connection__buffer_in)
      (APPEND (s2n_fpl_hi_stuffer conn s2n_connection__in)
       (APPEND (s2n_fpl_hi_stuffer conn s2n_connection__out)
        (APPEND (s2n_fpl_hi_stuffer conn s2n_connection__alert_in)
         (APPEND (s2n_imb_fpl_hi_hio conn)
          [word_add conn (word s2n_connection__prf_space),8;
           word_add conn (word s2n_connection__handshake__hashes),8;
           word_add conn (word s2n_connection__initial),8;
           word_add conn (word s2n_connection__secure),8;
           word_add conn
             (word s2n_connection__client_hello__raw_message__data),8;
           word_add conn
             (word s2n_connection__client_hello__raw_message__size),4])))))`;;

let S2N_IMB_OWNED_EQ = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_imb_fpl_hi_c conn) s s'
     ==> s2n_owned conn s' = s2n_owned conn s`,
  S2N_AGREE_LEAF_TAC [s2n_imb_fpl_hi_c; s2n_fpl_hi_stuffer;
                      s2n_imb_fpl_hi_hio] [s2n_owned; s2n_fp_blk] []);;

let s2n_imb_fpl_heap_int = new_definition
 `s2n_imb_fpl_heap_int (cfg:tls_cfg) (conn:int64) (ms:(byte list)list)
                   (s:armstate) : (int64#num)list =
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s in
    APPEND (s2n_imb_fpl_hi_c conn)
     (APPEND (s2n_fpl_roots conn s)
      (APPEND (s2n_fpl_map conn s)
       (APPEND (s2n_fp_default_certs config)
        (APPEND (s2n_fp_default_pkeys config s)
         (APPEND (s2n_fp_certs (s2n_default_certs config s)
                               (tls_cfg_certs cfg) s)
                 (s2n_fp_foreign cfg conn ms s))))))`;;

let S2N_IMB_AGREE_HEAP_INT = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate)
    (s':armstate).
     s2n_agree (s2n_imb_fpl_heap_int cfg conn ms s) s s'
     ==> (s2n_int_heap pc cfg conn live h ms s' <=>
          s2n_int_heap pc cfg conn live h ms s)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC
   `read (memory :> bytes64
      (word_add (read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) (s:armstate))
                (word s2n_config__domain_name_to_cert_map))) s = word 0` THEN
  DISCH_TAC THEN
  (SUBGOAL_THEN `s2n_owned (conn:int64) (s':armstate) = s2n_owned conn s`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMB_OWNED_EQ THEN
    UNDISCH_TAC `s2n_agree (s2n_imb_fpl_heap_int cfg (conn:int64) ms
                              (s:armstate)) s s'` THEN
    REWRITE_TAC[s2n_imb_fpl_heap_int; LET_DEF; LET_END_DEF; S2N_AGREE_APPEND]
      THEN
    MESON_TAC[];
    ALL_TAC]) THEN
  UNDISCH_TAC `s2n_agree (s2n_imb_fpl_heap_int cfg (conn:int64) ms
                            (s:armstate)) s s'` THEN
  S2N_AGREE_BODY_TAC
   [s2n_imb_fpl_heap_int; s2n_imb_fpl_hi_c; s2n_fpl_hi_stuffer;
    s2n_imb_fpl_hi_hio; s2n_fpl_map;
    s2n_fpl_map_c; s2n_fpl_map_f]
   [s2n_int_heap; s2n_int_shape; s2n_int_blobs; ALL]
   [S2N_AGREE_DEFAULT_CERTS; S2N_FP_CERTS_AGREE; S2N_FP_MAP_ONLY_EQ;
    S2N_FP_FOREIGN_EQ; S2N_HEAP_PKEYS_AGREE_N]);;

(* ------------------------------------------------------------------------- *)
(* Bytes and regions: a byte of a region, the unions of the pieces of a      *)
(* region, the equality of a region from its bytes, and the bytes of the     *)
(* window of the statement for the regions of the zone (the carved model:    *)
(* the regions that are apart from the carved regions or inside a live block *)
(* that is not carved).                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_IMB_IN_REGION = prove
 (`!(c:int64) j n. j < n /\ n < 2 EXP 64
     ==> ~nonoverlapping (word_add c (word j),1) (c,n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`(word_add (c:int64) (word j),1)`; `(c:int64,n:num)`]
               S2N_CONTAINED_NONEMPTY_OVERLAP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:int64`; `j:num`; `1`; `n:num`] S2N_NEGW_CONTAINED_OFF)
       THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC];
      REWRITE_TAC[SND] THEN ARITH_TAC];
    ASM_MESON_TAC[]]);;

let S2N_IMB_NOV_UNION = prove
 (`!(a:int64) (c:int64) k m1 m2.
     nonoverlapping (a,1) (word_add c (word k),m1) /\
     nonoverlapping (a,1) (word_add c (word (k + m1)),m2) /\
     m1 + m2 < 2 EXP 64
     ==> nonoverlapping (a,1) (word_add c (word k),m1 + m2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `nonoverlapping (a:int64,1) (word_add c (word k),m1 + m2)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:int64`; `word_add (c:int64) (word k)`; `m1 + m2`]
               S2N_IKH_BYTE_IN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `j < m1` THENL
   [MP_TAC(SPECL [`word_add (c:int64) (word k)`; `j:num`; `m1:num`]
                 S2N_IMB_IN_REGION) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    SUBGOAL_THEN `?d. j = m1 + d /\ d < m2` STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `j - m1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`word_add (c:int64) (word (k + m1))`; `d:num`; `m2:num`]
                 S2N_IMB_IN_REGION) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `word_add (word_add (c:int64) (word k)) (word j) =
                  word_add (word_add c (word (k + m1))) (word d)`
      SUBST_ALL_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    ASM_MESON_TAC[]]);;

let S2N_IMB_BYTE_EQ = prove
 (`!(c:int64) n (a:int64) (s:armstate) (s':armstate).
     read (memory :> bytes (c,n)) s' = read (memory :> bytes (c,n)) s /\
     ~nonoverlapping (a,1) (c,n)
     ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `c:int64`; `n:num`] S2N_IKH_BYTE_IN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`s:armstate`; `s':armstate`; `c:int64`; `j:num`; `n:num`; `1`]
               S2N_AGREE_SUBREG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_RD8] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let S2N_IMB_RD8_EQ = prove
 (`!(x:int64) (s:armstate) (s':armstate).
     read (memory :> bytes8 x) s' = read (memory :> bytes8 x) s
     ==> read (memory :> bytes (x,1)) s' = read (memory :> bytes (x,1)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_RD8] THEN
  SUBGOAL_THEN `!st:armstate. read (memory :> bytes(x,1)) st < 2 EXP 8`
    ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
    MP_TAC(ISPECL [`x:int64`; `1`; `read memory (st:armstate)`]
                  READ_BYTES_BOUND) THEN
    REWRITE_TAC[ARITH_RULE `8 * 1 = 8`];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:byte->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_IMB_RD64_EQ = prove
 (`!(x:int64) (s:armstate) (s':armstate).
     read (memory :> bytes64 x) s' = read (memory :> bytes64 x) s
     ==> read (memory :> bytes (x,8)) s' = read (memory :> bytes (x,8)) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_RD64] THEN
  SUBGOAL_THEN `!st:armstate. read (memory :> bytes(x,8)) st < 2 EXP 64`
    ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
    MP_TAC(ISPECL [`x:int64`; `8`; `read memory (st:armstate)`]
                  READ_BYTES_BOUND) THEN
    REWRITE_TAC[ARITH_RULE `8 * 8 = 64`];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_IMB_BAG_STMT =
 `!(sp:int64) sk n (tlsb:int64) (eloc:int64) (io:int64) iol (conn:int64)
    (ka:int64) kl (odata:int64) osize (t1:int64) (t2:int64)
    (C:(int64#num)list) (lv:(int64#num)list) (s:armstate) (s':armstate).
     (!a:int64. ALL (nonoverlapping (a,1))
        (APPEND [word_sub sp (word(sk + n)),sk + n; tlsb,36;
                 word_add sp (word 120),4; eloc,4; io,iol; conn,4;
                 word_add conn (word 576),16; word_add conn (word 1752),40;
                 word_add conn (word 1858),1; word_add conn (word 1896),4;
                 word_add conn (word 1908),1; word_add conn (word 2104),8;
                 ka,kl; odata,osize; t1,16; t2,16] C)
        ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s) /\
     ALL (\blk. read (memory :> bytes blk) s' = read (memory :> bytes blk) s)
         lv /\
     read (memory :> bytes(word_add conn (word 4),1748)) s' =
     read (memory :> bytes(word_add conn (word 4),1748)) s /\
     read (memory :> bytes32 conn) s' = read (memory :> bytes32 conn) s /\
     read (memory :> bytes8 (word_add conn (word 1858))) s' =
     read (memory :> bytes8 (word_add conn (word 1858))) s /\
     read (memory :> bytes64 (word_add conn (word 1752))) s' =
     read (memory :> bytes64 (word_add conn (word 1752))) s /\
     read (memory :> bytes32 (word_add conn (word 1760))) s' =
     read (memory :> bytes32 (word_add conn (word 1760))) s /\
     read (memory :> bytes32 (word_add conn (word 1764))) s' =
     read (memory :> bytes32 (word_add conn (word 1764))) s /\
     read (memory :> bytes8 (word_add conn (word 1768))) s' =
     read (memory :> bytes8 (word_add conn (word 1768))) s /\
     read (memory :> bytes8 (word_add conn (word 1788))) s' =
     read (memory :> bytes8 (word_add conn (word 1788))) s
     ==> !a:int64.
           ALL (nonoverlapping (a,1))
             [word_sub sp (word(sk + n)),sk + n; tlsb,36;
              word_add sp (word 120),4; eloc,4; io,iol;
              word_add conn (word 1769),19; word_add conn (word 1789),3;
              word_add conn (word 1896),4; word_add conn (word 1908),1;
              word_add conn (word 2104),8; ka,kl; odata,osize; t1,16;
              t2,16] /\
           (ALL (nonoverlapping (a,1)) C \/ EX (contained (a,1)) lv)
           ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`;;

let S2N_IMB_NOV_SUB = prove
 (`!(a:int64) (r:int64#num) (b:int64#num).
     nonoverlapping (a,1) b /\ contained r b ==> nonoverlapping (a,1) r`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `b:int64#num` THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
  ASM_REWRITE_TAC[]);;

(* the kept regions and the byte equality in each *)
let imb_kp_tac (c:term) (n:term) (eqth:thm) : tactic =
  MATCH_MP_TAC S2N_IMB_BYTE_EQ THEN EXISTS_TAC c THEN EXISTS_TAC n THEN
  CONJ_TAC THENL [ACCEPT_TAC eqth; FIRST_ASSUM ACCEPT_TAC];;

(* nonoverlapping unions of the pieces of a region of the connection *)
let imb_union (a:term) (c:term) (k:int) (m1:int) (m2:int) (th1:thm) (th2:thm) :
  thm =
  let inst = SPECL [a; c; mk_small_numeral k; mk_small_numeral m1;
    mk_small_numeral m2] S2N_IMB_NOV_UNION in
  let inst' = CONV_RULE (DEPTH_CONV NUM_ADD_CONV) inst in
  let (ant,_) = dest_imp (concl inst') in
  let (_,rest) = dest_conj ant in
  let (_,lt) = dest_conj rest in
  MP inst' (CONJ th1 (CONJ th2 (EQT_ELIM (NUM_REDUCE_CONV lt))));;

(* case 1: the byte is apart from the regions C *)
let imb_conn_t k = if k = 0 then `conn:int64` else
  mk_comb(mk_comb(`word_add:int64->int64->int64`,`conn:int64`),
  mk_comb(`word:num->int64`, mk_small_numeral k));;

let imb_bag1_tac =
  (* the equalities of the kept regions as equalities of bytes (c,n) *)
  SUBGOAL_THEN `read (memory :> bytes(conn:int64,4)) (s':armstate) = read
    (memory :> bytes(conn,4)) (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IKH_RD32_EQ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add (conn:int64) (word 1752),8))
    (s':armstate) = read (memory :> bytes(word_add conn (word 1752),8))
    (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMB_RD64_EQ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add (conn:int64) (word 1760),4))
    (s':armstate) = read (memory :> bytes(word_add conn (word 1760),4))
    (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IKH_RD32_EQ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add (conn:int64) (word 1764),4))
    (s':armstate) = read (memory :> bytes(word_add conn (word 1764),4))
    (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IKH_RD32_EQ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add (conn:int64) (word 1768),1))
    (s':armstate) = read (memory :> bytes(word_add conn (word 1768),1))
    (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMB_RD8_EQ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add (conn:int64) (word 1788),1))
    (s':armstate) = read (memory :> bytes(word_add conn (word 1788),1))
    (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMB_RD8_EQ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes(word_add (conn:int64) (word 1858),1))
    (s':armstate) = read (memory :> bytes(word_add conn (word 1858),1))
    (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMB_RD8_EQ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC];;

let imb_eqtm (c:term) (n:term) : term =
  subst [c,`CC:int64`; n,`NN:num`]
   `read (memory :> bytes(CC,NN)) (s':armstate) = read (memory :> bytes(CC,NN))
     (s:armstate)`;;

let imb_novtm (c:term) (n:term) : term =
  subst [c,`CC:int64`; n,`NN:num`] `nonoverlapping (a:int64,1) (CC,NN)`;;

let imb_kp_split (c:term) (n:term) : tactic =
  ASM_CASES_TAC (imb_novtm c n) THENL
   [ALL_TAC; imb_kp_tac c n (ASSUME (imb_eqtm c n))];;

let imb_bag2_tac =
  imb_kp_split `conn:int64` `4` THEN
  imb_kp_split `word_add (conn:int64) (word 4)` `1748` THEN
  imb_kp_split `word_add (conn:int64) (word 1752)` `8` THEN
  imb_kp_split `word_add (conn:int64) (word 1760)` `4` THEN
  imb_kp_split `word_add (conn:int64) (word 1764)` `4` THEN
  imb_kp_split `word_add (conn:int64) (word 1768)` `1` THEN
  imb_kp_split `word_add (conn:int64) (word 1788)` `1` THEN
  imb_kp_split `word_add (conn:int64) (word 1858)` `1`;;

let imb_bag3_tac : tactic = fun g ->
  let a = `a:int64` and c = `conn:int64` in
  let nov r = subst [r,`RR:int64#num`] `nonoverlapping (a:int64,1) RR` in
  let f t = ims_find t g in
  let w_all = CONJUNCTS (REWRITE_RULE[ALL] (f `ALL (nonoverlapping (a:int64,1))
      [word_sub (sp:int64) (word (sk + n)),sk + n; (tlsb:int64),36;
       word_add sp (word 120),4; (eloc:int64),4; (io:int64),(iol:num);
       word_add (conn:int64) (word 1769),19; word_add conn (word 1789),3;
       word_add conn (word 1896),4; word_add conn (word 1908),1;
       word_add conn (word 2104),8; (ka:int64),(kl:num);
         (odata:int64),(osize:num);
       (t1:int64),16; (t2:int64),16]`)) in
  let wf r = find (fun th -> aconv (concl th) (nov r)) w_all in
  let cn k m = mk_pair(mk_comb(mk_comb(`word_add:int64->int64->int64`,c),
                  mk_comb(`word:num->int64`, mk_small_numeral k)),
                    mk_small_numeral m) in
  let p1 = f (nov (cn 1752 8)) and p2 = f (nov (cn 1760 4)) and p3 = f (nov (cn
    1764 4))
  and p4 = f (nov (cn 1768 1)) and p5 = wf (cn 1769 19) and p6 = f (nov (cn
    1788 1))
  and p7 = wf (cn 1789 3) in
  let u12 = imb_union a c 1752 8 4 p1 p2 in
  let u123 = imb_union a c 1752 12 4 u12 p3 in
  let u1234 = imb_union a c 1752 16 1 u123 p4 in
  let u5 = imb_union a c 1752 17 19 u1234 p5 in
  let u6 = imb_union a c 1752 36 1 u5 p6 in
  let u7 = imb_union a c 1752 37 3 u6 p7 in
  let ct = MP (ISPECL [c; `4`; `576`; `16`; `1748`] S2N_NEGW_CONTAINED_OFF2)
              (EQT_ELIM (NUM_REDUCE_CONV `4 <= 576 /\ 576 + 16 <= 4 + 1748
                /\ 1748 < 2 EXP 64`)) in
  let u576 = MP (SPECL [a; cn 576 16; cn 4 1748] S2N_IMB_NOV_SUB)
                (CONJ (f (nov (cn 4 1748))) ct) in
  MAP_EVERY ASSUME_TAC (u7 :: u576 :: w_all) g;;

let imb_bag4_tac : tactic =
  FIRST_X_ASSUM(fun asm0 ->
    if (try (is_forall (concl asm0) && can (find_term (fun t -> t = `word_add
      (conn:int64) (word 576)`)) (concl asm0)) with _ -> false)
    then
      SUBGOAL_THEN `ALL (nonoverlapping (a:int64,1))
        (APPEND [word_sub (sp:int64) (word(sk + n)),sk + n; (tlsb:int64),36;
                 word_add sp (word 120),4; (eloc:int64),4;
                   (io:int64),(iol:num); (conn:int64),4;
                 word_add conn (word 576),16; word_add conn (word 1752),40;
                 word_add conn (word 1858),1; word_add conn (word 1896),4;
                 word_add conn (word 1908),1; word_add conn (word 2104),8;
                 (ka:int64),(kl:num); (odata:int64),(osize:num); (t1:int64),16;
                   (t2:int64),16] C)`
        (fun th -> ACCEPT_TAC(MP (SPEC `a:int64` asm0) th)) THEN
      REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM
        ACCEPT_TAC] THEN
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC;
        NO_TAC]
    else NO_TAC);;

let imb_bag5_tac : tactic =
  FIRST_X_ASSUM(X_CHOOSE_THEN `blk:int64#num` STRIP_ASSUME_TAC o
    REWRITE_RULE[GSYM EX_MEM] o
    check (fun th -> concl th = `EX (contained (a:int64,1))
      (lv:(int64#num)list)`)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `blk:int64#num` o REWRITE_RULE[GSYM ALL_MEM] o
    check (fun th -> can (find_term (fun t -> t = `lv:(int64#num)list`)) (concl
      th) &&
                     is_comb (concl th) && (try
                       fst(dest_const(rator(rator(concl th)))) = "ALL" with _
                       -> false))) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN DISCH_TAC THEN
  STRIP_ASSUME_TAC(ISPEC `blk:int64#num` PAIR_SURJECTIVE) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MATCH_MP_TAC S2N_IMB_BYTE_EQ THEN
  EXISTS_TAC `x:int64` THEN EXISTS_TAC `y:num` THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN
    MP_TAC(SPECL [`(a:int64,1)`; `(x:int64,y:num)`] S2N_IKH_CONTAINED_NONOV)
      THEN
    ASM_REWRITE_TAC[SND] THEN ARITH_TAC];;

let S2N_IMB_BAG = prove(S2N_IMB_BAG_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  X_GEN_TAC `a:int64` THEN STRIP_TAC THENL
   [imb_bag1_tac THEN imb_bag2_tac THEN imb_bag3_tac THEN imb_bag4_tac;
     imb_bag5_tac]);;

(* ------------------------------------------------------------------------- *)
(* The blob of out and the blocks that the connection owns: the facts of the *)
(* heap part that the proof needs (the blob is a live block of its size,     *)
(* apart from the connection and from the crypto parameter blocks).          *)
(* ------------------------------------------------------------------------- *)

let S2N_IMB_OUT_FACTS = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
     s2n_int_heap pc cfg conn live h ms s
     ==> (~(read (memory :> bytes64 (word_add conn (word 1752))) s = word 0)
          ==> val(read (memory :> bytes32 (word_add conn (word 1760))) s) <=
              val(read (memory :> bytes32 (word_add conn (word 1764))) s) /\
              MEM (read (memory :> bytes64 (word_add conn (word 1752))) s,
                   val(read (memory :> bytes32
                         (word_add conn (word 1764))) s)) (live h)) /\
         (read (memory :> bytes64 (word_add conn (word 1752))) s = word 0
          ==> val(read (memory :> bytes32 (word_add conn (word 1764))) s) = 0
            /\
              val(read (memory :> bytes32 (word_add conn (word 1760))) s) =
                0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS (REWRITE_RULE[s2n_int_heap] th) in
    MP_TAC (el 0 cs) THEN MP_TAC (el 1 cs)) THEN
  REWRITE_TAC[s2n_int_shape; s2n_int_blobs; ALL; LET_DEF; LET_END_DEF;
              S2N_WORD_ADD_NEST] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_imp (concl th) && lhand (concl th) =
      `bit 0 (read (memory :> bytes8 (word_add (conn:int64) (word 1788)))
              (s:armstate))` then MP_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if concl th =
      `bit 0 (read (memory :> bytes8 (word_add (conn:int64) (word 1788)))
              (s:armstate))` then MP_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if concl th =
      `read (memory :> bytes64 (word_add (conn:int64) (word 1752)))
            (s:armstate) = word 0
       ==> read (memory :> bytes32 (word_add conn (word 1760))) s = word 0`
      then MP_TAC th else NO_TAC) THEN
  POP_ASSUM_LIST (K ALL_TAC) THEN
  REWRITE_TAC[GSYM VAL_EQ_0] THEN CONV_TAC TAUT);;

let S2N_IMB_OUT_OWNED = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
     s2n_int_heap pc cfg conn live h ms s
     ==> ~(val(read (memory :> bytes32 (word_add conn (word 1760))) s) = 0)
         ==> MEM (read (memory :> bytes64 (word_add conn (word 1752))) s,
                  val(read (memory :> bytes32 (word_add conn (word 1760))) s))
                 (live h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS (REWRITE_RULE[s2n_int_heap] th) in
    MP_TAC (el 0 cs) THEN MP_TAC (el 2 cs)) THEN
  REWRITE_TAC[s2n_int_shape; s2n_owned; ALL; LET_DEF; LET_END_DEF;
              S2N_WORD_ADD_NEST; s2n_fp_blk; SND] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `read (memory :> bytes64 (word_add (conn:int64) (word 1752)))
                      (s:armstate) = word 0` THENL
   [FIRST_X_ASSUM(fun th -> if concl th =
      `read (memory :> bytes64 (word_add (conn:int64) (word 1752)))
            (s:armstate) = word 0
       ==> read (memory :> bytes32 (word_add conn (word 1760))) s = word 0`
      then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(val (read (memory :> bytes32 (word_add (conn:int64)
                   (word 1760))) (s:armstate)) = 0)` THEN
    ASM_REWRITE_TAC[VAL_WORD_0];
    FIRST_X_ASSUM(fun th -> if is_disj(concl th) &&
        can (find_term (fun t -> t = `1788`)) (concl th)
      then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[COND_CLAUSES; SND] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let S2N_IMB_OUT_CONN = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
     s2n_int_heap pc cfg conn live h ms s
     ==> nonoverlapping (conn,s2n_connection_size)
           (read (memory :> bytes64 (word_add conn (word 1752))) s,
            val(read (memory :> bytes32 (word_add conn (word 1760))) s))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS (REWRITE_RULE[s2n_int_heap] th) in
    MP_TAC (el 0 cs) THEN
    MP_TAC (MATCH_MP S2N_IKH_PW12 (REWRITE_RULE[s2n_owned; LET_DEF;
      LET_END_DEF]
       (find (fun t -> ikh_head_is "PAIRWISE" (concl t)) cs)))) THEN
  REWRITE_TAC[s2n_int_shape; ALL; LET_DEF; LET_END_DEF; S2N_WORD_ADD_NEST;
              s2n_fp_blk] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_CASES_TAC `read (memory :> bytes64 (word_add (conn:int64) (word 1752)))
                      (s:armstate) = word 0` THENL
   [MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN DISJ2_TAC THEN
    FIRST_X_ASSUM(fun th -> if concl th =
      `read (memory :> bytes64 (word_add (conn:int64) (word 1752)))
            (s:armstate) = word 0
       ==> read (memory :> bytes32 (word_add conn (word 1760))) s = word 0`
      then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[VAL_EQ_0];
    FIRST_X_ASSUM(fun th ->
      if (try rand(rator(concl th)) = `(conn:int64,4280)` &&
              can (find_term (fun t -> t = `1788`)) (concl th) &&
              can (find_term (fun t -> t = `1752`)) (concl th)
          with _ -> false) then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[COND_CLAUSES]]);;

let S2N_IMB_ALL_NONOV_EMPTY = prove
 (`!(a:int64) (l:(int64#num)list). ALL (nonoverlapping (a,0)) l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT GEN_TAC THEN MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN
  REWRITE_TAC[]);;

let S2N_IMB_PW12 = prove
 (`!(x0:int64#num) (x1:int64#num) (x2:int64#num) (x3:int64#num) (x4:int64#num)
   (x5:int64#num) (x6:int64#num) (x7:int64#num) (x8:int64#num) (x9:int64#num)
   (x10:int64#num) (x11:int64#num).
     PAIRWISE nonoverlapping [x0;x1;x2;x3;x4;x5;x6;x7;x8;x9;x10;x11]
     ==> nonoverlapping x0 x1 /\
         nonoverlapping x0 x2 /\
         nonoverlapping x0 x3 /\
         nonoverlapping x0 x4 /\
         nonoverlapping x0 x5 /\
         nonoverlapping x0 x6 /\
         nonoverlapping x0 x7 /\
         nonoverlapping x0 x8 /\
         nonoverlapping x0 x9 /\
         nonoverlapping x0 x10 /\
         nonoverlapping x0 x11 /\
         nonoverlapping x1 x2 /\
         nonoverlapping x1 x3 /\
         nonoverlapping x1 x4 /\
         nonoverlapping x1 x5 /\
         nonoverlapping x1 x6 /\
         nonoverlapping x1 x7 /\
         nonoverlapping x1 x8 /\
         nonoverlapping x1 x9 /\
         nonoverlapping x1 x10 /\
         nonoverlapping x1 x11 /\
         nonoverlapping x2 x3 /\
         nonoverlapping x2 x4 /\
         nonoverlapping x2 x5 /\
         nonoverlapping x2 x6 /\
         nonoverlapping x2 x7 /\
         nonoverlapping x2 x8 /\
         nonoverlapping x2 x9 /\
         nonoverlapping x2 x10 /\
         nonoverlapping x2 x11 /\
         nonoverlapping x3 x4 /\
         nonoverlapping x3 x5 /\
         nonoverlapping x3 x6 /\
         nonoverlapping x3 x7 /\
         nonoverlapping x3 x8 /\
         nonoverlapping x3 x9 /\
         nonoverlapping x3 x10 /\
         nonoverlapping x3 x11 /\
         nonoverlapping x4 x5 /\
         nonoverlapping x4 x6 /\
         nonoverlapping x4 x7 /\
         nonoverlapping x4 x8 /\
         nonoverlapping x4 x9 /\
         nonoverlapping x4 x10 /\
         nonoverlapping x4 x11 /\
         nonoverlapping x5 x6 /\
         nonoverlapping x5 x7 /\
         nonoverlapping x5 x8 /\
         nonoverlapping x5 x9 /\
         nonoverlapping x5 x10 /\
         nonoverlapping x5 x11 /\
         nonoverlapping x6 x7 /\
         nonoverlapping x6 x8 /\
         nonoverlapping x6 x9 /\
         nonoverlapping x6 x10 /\
         nonoverlapping x6 x11 /\
         nonoverlapping x7 x8 /\
         nonoverlapping x7 x9 /\
         nonoverlapping x7 x10 /\
         nonoverlapping x7 x11 /\
         nonoverlapping x8 x9 /\
         nonoverlapping x8 x10 /\
         nonoverlapping x8 x11 /\
         nonoverlapping x9 x10 /\
         nonoverlapping x9 x11 /\
         nonoverlapping x10 x11`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE; ALL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let S2N_IMB_OWNED_FACTS_STMT =
 `!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
    s2n_int_heap pc cfg conn live h ms s /\
    ~(read (memory :> bytes64 (word_add conn (word 168))) s = word 0) /\
    ~(read (memory :> bytes64 (word_add conn (word 176))) s = word 0)
    ==> MEM (read (memory :> bytes64 (word_add conn (word 168))) s,952) (live
      h) /\
        MEM (read (memory :> bytes64 (word_add conn (word 176))) s,952) (live
          h) /\
        nonoverlapping (conn,4280) (read (memory :> bytes64 (word_add conn
          (word 168))) s,952) /\
        nonoverlapping (conn,4280) (read (memory :> bytes64 (word_add conn
          (word 176))) s,952) /\
        nonoverlapping (read (memory :> bytes64 (word_add conn (word 168)))
          s,952)
                       (read (memory :> bytes64 (word_add conn (word 176)))
                         s,952) /\
        nonoverlapping (read (memory :> bytes64 (word_add conn (word 1752))) s,
                        val(read (memory :> bytes32 (word_add conn (word
                          1760))) s))
                       (read (memory :> bytes64 (word_add conn (word 168)))
                         s,952) /\
        nonoverlapping (read (memory :> bytes64 (word_add conn (word 1752))) s,
                        val(read (memory :> bytes32 (word_add conn (word
                          1760))) s))
                       (read (memory :> bytes64 (word_add conn (word 176)))
                         s,952)`;;

let S2N_IMB_OWNED_FACTS = prove(S2N_IMB_OWNED_FACTS_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let (hp,nz) = (match CONJUNCTS th with [a;b;c] -> (a,[b;c]) | _ -> failwith
      "conj") in
    let cs = CONJUNCTS (REWRITE_RULE[s2n_int_heap] hp) in
    let pw = find (fun t -> ikh_head_is "PAIRWISE" (concl t)) cs in
    let ow = find (fun t -> ikh_head_is "ALL" (concl t) && ikh_has_const
      "s2n_owned" (concl t) && ikh_has_const "MEM" (concl t) && ikh_has_const
      "SND" (concl t) && not (ikh_has_const "nonoverlapping" (concl t))) cs in
    MAP_EVERY ASSUME_TAC (el 0 cs :: nz) THEN
    MP_TAC (MATCH_MP S2N_IMB_PW12 (REWRITE_RULE[s2n_owned; LET_DEF;
      LET_END_DEF] pw)) THEN
    MP_TAC (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] ow)) THEN
  REWRITE_TAC[s2n_int_shape; ALL; S2N_WORD_ADD_NEST; s2n_fp_blk] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
   DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
   FIRST_ASSUM(fun th -> if concl th = `s2n_int_shape (conn:int64)
     (s:armstate)` then
     MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_int_shape; ALL;
       S2N_WORD_ADD_NEST] th)) else NO_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
   SUBGOAL_THEN `(if read (memory :> bytes64 (word_add (conn:int64) (word
     1752))) (s:armstate) = word 0
                  then 0 else val(read (memory :> bytes32 (word_add conn (word
                    1760))) s)) =
                 val(read (memory :> bytes32 (word_add conn (word 1760))) s)`
                   ASSUME_TAC THENL
    [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
     FIRST_X_ASSUM(fun th -> if is_imp(concl th) && lhand(concl th) = `read
       (memory :> bytes64 (word_add (conn:int64) (word 1752))) (s:armstate) =
       word 0` then
       MP_TAC(MP th (ASSUME `read (memory :> bytes64 (word_add (conn:int64)
         (word 1752))) (s:armstate) = word 0`)) else NO_TAC) THEN
     REWRITE_TAC[VAL_EQ_0] THEN DISCH_THEN(fun th -> REWRITE_TAC[th;
       VAL_WORD_0]);
     ALL_TAC] THEN
  let nzs = [ASSUME `~(read (memory :> bytes64 (word_add (conn:int64) (word
    168))) (s:armstate) = word 0)`;
              ASSUME `~(read (memory :> bytes64 (word_add (conn:int64) (word
                176))) (s:armstate) = word 0)`] in
   FIRST_ASSUM(fun bit0 -> if concl bit0 = `bit 0 (read (memory :> bytes8
     (word_add (conn:int64) (word 1788))) (s:armstate))` then
    FIRST_ASSUM(fun e -> if (try lhand(concl e) = `if read (memory :> bytes64
      (word_add (conn:int64) (word 1752))) (s:armstate) = word 0
                  then 0 else val(read (memory :> bytes32 (word_add conn (word
                    1760))) s)` with _ -> false) then
      RULE_ASSUM_TAC(fun th ->
        if ikh_has_const "nonoverlapping" (concl th) || ikh_has_const "SND"
          (concl th) then
          REWRITE_RULE[] (CONV_RULE(DEPTH_CONV NUM_EQ_CONV) (REWRITE_RULE (bit0
            :: e :: nzs) th))
        else th)
      else NO_TAC) else NO_TAC) THEN
  let nzs = [ASSUME `~(read (memory :> bytes64 (word_add (conn:int64) (word
    168))) (s:armstate) = word 0)`;
              ASSUME `~(read (memory :> bytes64 (word_add (conn:int64) (word
                176))) (s:armstate) = word 0)`] in
   RULE_ASSUM_TAC(fun th ->
        if is_disj(concl th) && ikh_has_const "MEM" (concl th) then
          REWRITE_RULE[] (CONV_RULE(DEPTH_CONV NUM_EQ_CONV) (REWRITE_RULE nzs
            th))
        else th) THEN
  REPEAT CONJ_TAC THEN
   FIRST [FIRST_ASSUM ACCEPT_TAC;
          ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_IMB_PKG_INPUTS_STMT =
 `!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
    s2n_int_heap pc cfg conn live h ms s /\
    ~(read (memory :> bytes64 (word_add conn (word 168))) s = word 0) /\
    ~(read (memory :> bytes64 (word_add conn (word 176))) s = word 0)
    ==> ALL (\hb. MEM hb (s2n_owned conn s))
          [(read (memory :> bytes64 (word_add conn (word 1752))) s,
            val(read (memory :> bytes32 (word_add conn (word 1760))) s));
           (read (memory :> bytes64 (word_add conn (word 168))) s,952);
           (read (memory :> bytes64 (word_add conn (word 176))) s,952)] /\
        s2n_imb_apart conn
          [(read (memory :> bytes64 (word_add conn (word 1752))) s,
            val(read (memory :> bytes32 (word_add conn (word 1760))) s));
           (read (memory :> bytes64 (word_add conn (word 168))) s,952);
           (read (memory :> bytes64 (word_add conn (word 176))) s,952)]
          [1632;1672;1712;1816] s`;;

let imb_E_tm = `(if read (memory :> bytes64 (word_add (conn:int64) (word
  1752))) (s:armstate) = word 0
                  then 0 else val(read (memory :> bytes32 (word_add conn (word
                    1760))) s)) =
                 val(read (memory :> bytes32 (word_add conn (word 1760))) s)`;;

(* the out blob of a connection with the facts of the shape: the size
   is 0 when the data is NULL *)
let imb_E_tac : tactic =
  SUBGOAL_THEN imb_E_tm ASSUME_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
       lhand(concl th) = `read (memory :> bytes64 (word_add (conn:int64) (word
         1752))) (s:armstate) = word 0` &&
       (try rand(concl th) = `read (memory :> bytes32 (word_add (conn:int64)
         (word 1760))) (s:armstate) = word 0` with _ -> false) then
       MP_TAC(MP th (ASSUME `read (memory :> bytes64 (word_add (conn:int64)
         (word 1752))) (s:armstate) = word 0`)) else NO_TAC) THEN
    REWRITE_TAC[VAL_EQ_0] THEN DISCH_THEN(fun th -> REWRITE_TAC[th;
      VAL_WORD_0]);
    ALL_TAC];;

let imb_rset (asl:(string*thm)list) : thm list =
  let f t = snd(find (fun (_,th) -> aconv (concl th) t) asl) in
  [f `bit 0 (read (memory :> bytes8 (word_add (conn:int64) (word 1788)))
    (s:armstate))`;
   f `bit 0 (read (memory :> bytes8 (word_add (conn:int64) (word 1708)))
     (s:armstate))`;
   f `~bit 0 (read (memory :> bytes8 (word_add (conn:int64) (word 1852)))
     (s:armstate))`;
   f `~bit 0 (read (memory :> bytes8 (word_add (conn:int64) (word 1668)))
     (s:armstate))`;
   f imb_E_tm;
   f `~(read (memory :> bytes64 (word_add (conn:int64) (word 168)))
     (s:armstate) = word 0)`;
   f `~(read (memory :> bytes64 (word_add (conn:int64) (word 176)))
     (s:armstate) = word 0)`];;

(* the facts of the heap of the connection in the form needed, with the
   shape of the buffers and the non-NULL crypto parameters used to resolve
   the conditionals of the list of owned blocks *)
let imb_heap_norm_tac : tactic = fun (asl,w) ->
  let rs = imb_rset asl in
  let norm th = REWRITE_RULE[] (CONV_RULE(DEPTH_CONV NUM_EQ_CONV)
                                  (REWRITE_RULE rs th)) in
  (RULE_ASSUM_TAC(fun th ->
      if ikh_has_const "nonoverlapping" (concl th) ||
         ikh_has_const "SND" (concl th) ||
         (is_disj(concl th) && ikh_has_const "MEM" (concl th))
      then norm th else th) THEN
   REWRITE_TAC rs) (asl,w);;

let imb_config_facts_tac : tactic = fun (asl,w) ->
  let rs = imb_rset asl in
  let th = find (fun th -> ikh_has_const "LET" (concl th) &&
                  ikh_has_const "s2n_owned" (concl th) &&
                  ikh_has_const "SND" (concl th)) (map snd asl) in
  let th' = REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; ALL;
                         S2N_WORD_ADD_NEST; SND; s2n_fp_blk] th in
  let th'' = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) th' in
  let th3 = REWRITE_RULE[] (CONV_RULE(DEPTH_CONV NUM_EQ_CONV)
                              (REWRITE_RULE rs th'')) in
  MAP_EVERY ASSUME_TAC (CONJUNCTS th3) (asl,w);;

let S2N_IMB_PKG_INPUTS = prove(S2N_IMB_PKG_INPUTS_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let (hp,nz) = (match CONJUNCTS th with [a;b;c] -> (a,[b;c]) | _ -> failwith
      "conj") in
    let cs = CONJUNCTS (REWRITE_RULE[s2n_int_heap] hp) in
    let pw = find (fun t -> ikh_head_is "PAIRWISE" (concl t)) cs in
    MAP_EVERY ASSUME_TAC (cs @ nz) THEN
    MP_TAC (MATCH_MP S2N_IMB_PW12 (REWRITE_RULE[s2n_owned; LET_DEF;
      LET_END_DEF] pw))) THEN
  REWRITE_TAC[s2n_imb_apart; s2n_owned; LET_DEF; LET_END_DEF; ALL; MEM;
              S2N_WORD_ADD_NEST; s2n_fp_blk] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(fun th -> if concl th = `s2n_int_shape (conn:int64) (s:armstate)`
    then
     MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_int_shape; ALL;
       S2N_WORD_ADD_NEST] th)) else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if (try concl th = `s2n_int_blobs (conn:int64)
    (live:H->(int64#num)list) (h:H) (s:armstate)` with _ -> false) then
     MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_int_blobs; ALL;
       S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] th)) else NO_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  imb_E_tac THEN imb_config_facts_tac THEN imb_heap_norm_tac THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
         CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN NO_TAC;
         (* the out blob may be empty *)
         (ASM_CASES_TAC `val (read (memory :> bytes32 (word_add (conn:int64)
              (word 1760))) (s:armstate)) = 0` THENL
           [MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN DISJ2_TAC THEN
            ASM_REWRITE_TAC[SND];
            ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
            FIRST_ASSUM(fun th ->
              if is_disj(concl th) && ikh_has_const "nonoverlapping" (concl th)
                 && can (find_term (fun t -> t = `1752`)) (concl th)
              then ACCEPT_TAC(REWRITE_RULE[ASSUME `~(val (read (memory :>
                     bytes32 (word_add (conn:int64) (word 1760)))
                     (s:armstate)) = 0)`] th)
              else NO_TAC)] THEN
          NO_TAC);
         DISCH_THEN(fun bit ->
           RULE_ASSUM_TAC(fun th ->
             if ikh_has_const "nonoverlapping" (concl th)
             then REWRITE_RULE[bit] th else th) THEN ASSUME_TAC bit) THEN
         REPEAT CONJ_TAC THEN
         FIRST [FIRST_ASSUM ACCEPT_TAC;
                ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
                FIRST_ASSUM ACCEPT_TAC]]);;

let S2N_IMB_AEAD_PARAMS = prove
 (`!(P:tls_prims) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option)
    (conn:int64) (ms:(byte list)list) (ss:byte list) (s:armstate).
     s2n_int_aead P ka kl aeadv blkv cipv conn ms ss s
     ==> ~(read (memory :> bytes64 (word_add conn (word 176))) s = word 0) /\
         ~(read (memory :> bytes64 (word_add conn (word 168))) s = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_aead; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(fun th -> MP_TAC(CONJUNCT1 th) THEN MP_TAC(CONJUNCT1(CONJUNCT2
    th))) THEN
  REWRITE_TAC[S2N_WORD_ADD_NEST] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The facts of the environment: the known regions are apart from the        *)
(* regions of the allocator and the first page from the connection; the      *)
(* pointers of the live blocks are distinct; the decoders of the two         *)
(* contents of AWS-LC are equal when the objects are.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_IMB_ENV_FACTS3_STMT =
  let (vs,body) = strip_forall S2N_IMW_ENV_BLIND_INV_STMT in
  let (ant,_) = dest_imp body in
  let env = hd (conjuncts ant) in
  let concl_ =
    `ALL (\x. nonoverlapping x (ka:int64,kl:num))
       [word 0:int64,4096; word pc,846976; word(pc + 1016080),205832]` in
  list_mk_forall(vs, mk_imp(env,concl_));;

let S2N_IMB_ENV_FACTS3 = prove(S2N_IMB_ENV_FACTS3_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN negw_env_facts_tac THEN
  REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_IMB_ENV_FACTS4_STMT =
  let (vs,body) = strip_forall S2N_IMW_ENV_BLIND_INV_STMT in
  let (ant,_) = dest_imp body in
  let env = hd (conjuncts ant) in
  let hyp = mk_conj(env, `(heap_repr:H->armstate->bool) (h:H) s /\ MEM
    (conn,s2n_connection_size) ((live:H->(int64#num)list) h)`) in
  let concl_ =
    `ALL (\b. EX (contained b) (regions:(int64#num)list))
         ((live:H->(int64#num)list) h) /\
     EX (contained (conn:int64,s2n_connection_size)) regions` in
  list_mk_forall(vs, mk_imp(hyp,concl_));;

let S2N_IMB_ENV_FACTS4 = prove(S2N_IMB_ENV_FACTS4_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  negw_env_facts_tac THEN
  (SUBGOAL_THEN `ALL (\b. EX (contained b) (regions:(int64#num)list))
                     ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
    [MATCH_MP_TAC S2N_NEGW_LIVE_ALL_CONTAINED THEN
     MAP_EVERY EXISTS_TAC [`align:num`; `heap_repr:H->armstate->bool`;
       `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
     ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
       `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
       `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
       `(conn:int64,s2n_connection_size)`] S2N_NEGW_LIVE_CONTAINED) THEN
  ASM_REWRITE_TAC[]);;

let S2N_IMB_ALLOC_PTRS = prove
 (`!regions align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H) (h:H) (s:armstate).
     allocator_model regions align heap_repr live alloc free /\ heap_repr h s
     ==> PAIRWISE (\(p,m) (q,n). ~(p = q)) (live h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h:H`; `s:armstate`] o
    check (fun th -> ikh_has_const "PAIRWISE" (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_IMB_ENV_FACTS5_STMT =
  let (vs,body) = strip_forall S2N_IMW_ENV_BLIND_INV_STMT in
  let (ant,_) = dest_imp body in
  let env = hd (conjuncts ant) in
  let hyp = mk_conj(env, `(heap_repr:H->armstate->bool) (h:H) s`) in
  let concl_ =
    `ALL (nonoverlapping (word 0:int64,4096)) (regions:(int64#num)list) /\
     ALL (nonoverlapping (word pc:int64,846976)) regions /\
     ALL (nonoverlapping (word(pc + 1016080):int64,205832)) regions /\
     PAIRWISE (\(p,m) (q,n). ~(p = q)) ((live:H->(int64#num)list) h)` in
  list_mk_forall(vs, mk_imp(hyp,concl_));;

let S2N_IMB_ENV_FACTS5 = prove(S2N_IMB_ENV_FACTS5_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN negw_env_facts_tac THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_IMB_ALLOC_PTRS THEN
  MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `alloc:H->num->int64#H`;
    `free:H->int64->H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_IMB_ENV_TIES_STMT =
  let (vs,body) = strip_forall S2N_IMW_ENV_BLIND_INV_STMT in
  let (ant,_) = dest_imp body in
  let env = hd (conjuncts ant) in
  let concl_ =
    `!(m1:num) (m2:num). (ao:num->L) m1 = ao m2
        ==> (mdr:num->int64->num->byte list->bool) m1 = mdr m2 /\
            (kv:num->int64->kex_obj option) m1 = kv m2 /\
            (pkv:num->int64->num option) m1 = pkv m2` in
  list_mk_forall(vs, mk_imp(env,concl_));;

let S2N_IMB_ENV_TIES = prove(S2N_IMB_ENV_TIES_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_srv_env_hyp" th then
      MP_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib; s2n_lib_prims;
                          s2n_lib_ties] th)
    else NO_TAC) THEN
  STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m1:num`; `m2:num`] o
    check (fun th -> (try fst(dest_imp(snd(strip_forall(concl th)))) =
                           `(ao:num->L) m1 = ao m2` with _ -> false))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The zone: a window apart from the zone with the crypto parameter blocks   *)
(* as pieces is apart from the zone with their prefixes; the tails of the    *)
(* blocks; the live blocks of the carved model.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_IMB_ZF_HOLE = prove
 (`!pc ka kl io iol (conn:int64) CP K (live:H->(int64#num)list) (h:H)
    (hb:int64#num).
     PAIRWISE nonoverlapping (live h) /\ MEM hb (live h) /\
     ~(SND hb = 0) /\ nonoverlapping (conn,s2n_connection_size) hb /\
     MEM (conn,s2n_connection_size) (live h) /\
     ALL (\b. ALL (\x. nonoverlapping x b) (s2n_negw_known pc ka kl io iol))
         (live h) /\
     ALL (\k. MEM k (s2n_negw_known pc ka kl io iol)) K /\
     ALL (\p. FST p + SND p <= s2n_connection_size) CP
     ==> ALL (nonoverlapping hb)
           (s2n_ikh_zone conn CP K
              (FILTER (\b. ~(MEM b [hb])) ((live:H->(int64#num)list) h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `CP:(num#num)list`; `K:(int64#num)list`;
                `live:H->(int64#num)list`; `h:H`; `[hb:int64#num]`;
                `hb:int64#num`; `hb:int64#num`] S2N_IKH_ZF_HOLE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[MEM];
      SPEC_TAC(`hb:int64#num`,`hb:int64#num`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; CONTAINED_REFL];
      MP_TAC(SPECL [`hb:int64#num`; `(conn:int64,s2n_connection_size)`]
                   S2N_IKH_NONOV_NE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC;
      (* the known regions of the zone against the hole block *)
      UNDISCH_TAC `ALL (\b. ALL (\x. nonoverlapping x b)
                         (s2n_negw_known pc ka kl io iol))
                       ((live:H->(int64#num)list) (h:H))` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `hb:int64#num`)
        THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `ALL (\k. MEM k (s2n_negw_known pc ka kl io iol))
                         (K:(int64#num)list)` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN BETA_TAC THEN
      UNDISCH_TAC `!x:int64#num. MEM x (s2n_negw_known pc ka kl io iol)
                      ==> nonoverlapping x hb` THEN
      MESON_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_IMB_NOV_SUB2 = prove
 (`!(w:int64#num) (b:int64#num) (r:int64#num).
     nonoverlapping w b /\ contained r b ==> nonoverlapping w r`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `b:int64#num` THEN
  ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
  ASM_REWRITE_TAC[]);;

(* a window apart from the zone with the params blocks as live blocks is
   apart from the zone that has their prefixes in place of the blocks *)
let S2N_IMB_ZONE_MONO = prove
 (`!conn CP K0 (live:H->(int64#num)list) (h:H) (hb0:int64#num)
    (b1:int64#num) (b2:int64#num) (p1:int64#num) (p2:int64#num)
    (w:int64#num).
     ALL (nonoverlapping w)
       (s2n_ikh_zone conn CP K0
          (FILTER (\b. ~(MEM b [hb0])) (live h))) /\
     MEM b1 (live h) /\ MEM b2 (live h) /\ ~(b1 = hb0) /\ ~(b2 = hb0) /\
     ~(b1 = (conn,s2n_connection_size)) /\
     ~(b2 = (conn,s2n_connection_size)) /\
     contained p1 b1 /\ contained p2 b2
     ==> ALL (nonoverlapping w)
           (s2n_ikh_zone conn CP (APPEND K0 [p1;p2])
              (FILTER (\b. ~(MEM b [hb0;b1;b2])) (live h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    ikh_has_const "s2n_ikh_zone" (concl th))) THEN
  REWRITE_TAC[s2n_ikh_zone; ALL_APPEND; ALL; APPEND; GSYM ALL_MEM;
              MEM_FILTER; MEM] THEN
  DISCH_TAC THEN X_GEN_TAC `x:int64#num` THEN
  REWRITE_TAC[MEM_APPEND; MEM_FILTER; MEM] THEN
  SUBGOAL_THEN `nonoverlapping (w:int64#num) b1` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `b1:int64#num`) THEN
    ASM_REWRITE_TAC[MEM_APPEND; MEM_FILTER; MEM];
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (w:int64#num) b2` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `b2:int64#num`) THEN
    ASM_REWRITE_TAC[MEM_APPEND; MEM_FILTER; MEM];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:int64#num`) THEN
    ASM_REWRITE_TAC[MEM_APPEND; MEM_FILTER; MEM];
    FIRST_X_ASSUM(MP_TAC o SPEC `x:int64#num`) THEN
    ASM_REWRITE_TAC[MEM_APPEND; MEM_FILTER; MEM];
    FIRST_X_ASSUM(SUBST_ALL_TAC) THEN
    MATCH_MP_TAC S2N_IMB_NOV_SUB2 THEN EXISTS_TAC `b1:int64#num` THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST_ALL_TAC) THEN
    MATCH_MP_TAC S2N_IMB_NOV_SUB2 THEN EXISTS_TAC `b2:int64#num` THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `x:int64#num`) THEN
    ASM_REWRITE_TAC[MEM_APPEND; MEM_FILTER; MEM] THEN
    ASM_MESON_TAC[]]);;

let S2N_IMB_TAIL_PREFIX = prove
 (`!p:int64. nonoverlapping (word_add p (word 936),16) (p,936)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`p:int64`; `936`; `16`; `0`; `936`] S2N_NONOV_OFFSETS) THEN
  REWRITE_TAC[WORD_ADD_0] THEN
  ANTS_TAC THENL [CONV_TAC NUM_REDUCE_CONV; DISCH_THEN ACCEPT_TAC]);;

let S2N_IMB_ZONE_ADD = prove
 (`!conn CP K E L (w:int64#num).
     ALL (nonoverlapping w) (s2n_ikh_zone conn CP K L) /\
     ALL (nonoverlapping w) E
     ==> ALL (nonoverlapping w) (s2n_ikh_zone conn CP (APPEND K E) L)`,
  REWRITE_TAC[s2n_ikh_zone; ALL_APPEND] THEN CONV_TAC TAUT);;

(* the crypto parameter blocks as blocks: they are not the hole of the out
   blob and not the connection, and the prefixes are inside them *)
let S2N_IMB_PARAM_BLOCKS = prove
 (`!(conn:int64) (hb0:int64#num) (ini:int64) (sec:int64).
     nonoverlapping (conn,4280) (ini,952) /\
     nonoverlapping (conn,4280) (sec,952) /\
     nonoverlapping (hb0) (ini,952) /\ nonoverlapping (hb0) (sec,952)
     ==> ~((ini,952) = hb0) /\ ~((sec,952) = hb0) /\
         ~((ini,952) = (conn,4280)) /\ ~((sec,952) = (conn,4280)) /\
         contained (ini,936) (ini,952) /\ contained (sec,936) (sec,952)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IKH_NONOV_NE THEN REWRITE_TAC[SND] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_IKH_NONOV_NE THEN REWRITE_TAC[SND] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_IKH_NONOV_NE THEN REWRITE_TAC[SND] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_IKH_NONOV_NE THEN REWRITE_TAC[SND] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`ini:int64`; `0`; `936`; `952`] S2N_NEGW_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV;
    MP_TAC(SPECL [`sec:int64`; `0`; `936`; `952`] S2N_NEGW_CONTAINED_OFF) THEN
    REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV]);;

let S2N_IMB_ZONE_ADD2 = prove
 (`!conn CP K p1 p2 L (w:int64#num).
     ALL (nonoverlapping w) (s2n_ikh_zone conn CP K L) /\
     nonoverlapping w p1 /\ nonoverlapping w p2
     ==> ALL (nonoverlapping w) (s2n_ikh_zone conn CP (APPEND K [p1;p2]) L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `CP:(num#num)list`; `K:(int64#num)list`;
                `[p1:int64#num;p2]`; `L:(int64#num)list`; `w:int64#num`]
               S2N_IMB_ZONE_ADD) THEN
  ASM_REWRITE_TAC[ALL]);;

let S2N_IMB_PW_FN = prove
 (`(\(p:int64,m:num) (q:int64,n:num). ~(p = q)) =
   (\x y. ~(FST x = FST y))`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN REWRITE_TAC[FST]);;

let S2N_IMB_PW_FST = prove
 (`!(l:(int64#num)list) (x:int64#num) (y:int64#num).
     PAIRWISE (\(p,m) (q,n). ~(p = q)) l /\ MEM x l /\ MEM y l /\
     FST x = FST y
     ==> x = y`,
  REWRITE_TAC[S2N_IMB_PW_FN] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; PAIRWISE; GSYM ALL_MEM] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[]);;

(* a live block of the carved model: apart from the carved regions (a block *)
(* that was carved) or inside a live block of the carved model              *)
let S2N_IMB_LIVE_RIO = prove
 (`!(bl:(int64#num)list) (regions:(int64#num)list)
    (live:H->(int64#num)list) (h:H) (b:int64#num).
     ALL (nonoverlapping (word 0,1)) regions /\ s2n_hsee_carves_ok bl /\
     PAIRWISE (\(p,m) (q,n). ~(p = q)) (live h) /\
     ALL (\x. MEM x (live h)) bl /\ MEM b (live h)
     ==> ALL (nonoverlapping b) (s2n_hsee_carves bl regions) \/
         EX (contained b) (s2n_hsee_carves_live live bl h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `MEM (FST(b:int64#num)) (MAP FST (bl:(int64#num)list))` THENL
   [DISJ1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `MEM (FST(b:int64#num)) (MAP FST (bl:(int64#num)list))`)) THEN
    REWRITE_TAC[MEM_MAP] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int64#num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `b:int64#num = x` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC S2N_IMB_PW_FST THEN
      EXISTS_TAC `(live:H->(int64#num)list) (h:H)` THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM];
      ALL_TAC] THEN
    STRIP_ASSUME_TAC(ISPEC `x:int64#num` PAIR_SURJECTIVE) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC S2N_HSEE_CARVES_BLOCK THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_MEM_EX THEN
    EXISTS_TAC `b:int64#num` THEN
    REWRITE_TAC[S2N_HSEE_CARVES_LIVE] THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`b:int64#num`,`b:int64#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; CONTAINED_REFL]]);;

let S2N_IMB_NOV_SUB_L = prove
 (`!(z:int64#num) (w:int64#num) (r:int64#num).
     nonoverlapping z r /\ contained w z ==> nonoverlapping w r`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `z:int64#num` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN ASM_REWRITE_TAC[]);;

let S2N_IMB_ALL_NOV_SUB = prove
 (`!(z:int64#num) (w:int64#num) (R:(int64#num)list).
     ALL (nonoverlapping z) R /\ contained w z
     ==> ALL (nonoverlapping w) R`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  X_GEN_TAC `r:int64#num` THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_IMB_NOV_SUB_L THEN EXISTS_TAC `z:int64#num` THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* the zone is made of regions apart from the regions of the carved model  *)
(* or inside its live blocks: the connection is apart from them            *)
let S2N_IMB_ZONE_RIO = prove
 (`!conn CP K L (regions:(int64#num)list) (lv:(int64#num)list).
     ALL (\p. FST p + SND p <= s2n_connection_size) CP /\
     ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
     ALL (\k. ALL (nonoverlapping k) regions \/ EX (contained k) lv) K /\
     ALL (\b. ALL (nonoverlapping b) regions \/ EX (contained b) lv) L
     ==> ALL (\z. ALL (nonoverlapping z) regions \/ EX (contained z) lv)
           (s2n_ikh_zone conn CP K L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_ikh_zone; ALL_APPEND; s2n_ikh_pieces] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `ALL (\p. FST p + SND p <= s2n_connection_size)
                   (CP:(num#num)list)` THEN
    SPEC_TAC(`CP:(num#num)list`,`CP:(num#num)list`) THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC[MAP; ALL] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [DISJ1_TAC THEN MATCH_MP_TAC S2N_IMB_ALL_NOV_SUB THEN
      EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `ALL (\b. ALL (nonoverlapping b) (regions:(int64#num)list) \/
                          EX (contained b) (lv:(int64#num)list))
                   (L:(int64#num)list)` THEN
    REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN MESON_TAC[]]);;

let S2N_IMB_RIO_SUB = prove
 (`!(C:(int64#num)list) (lv:(int64#num)list) (b:int64#num) (p:int64#num).
     contained p b /\ (ALL (nonoverlapping b) C \/ EX (contained b) lv)
     ==> ALL (nonoverlapping p) C \/ EX (contained p) lv`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC S2N_IMB_ALL_NOV_SUB THEN
    EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN MATCH_MP_TAC S2N_NEGW_EX_CONTAINED_SUB THEN
    EXISTS_TAC `b:int64#num` THEN ASM_REWRITE_TAC[]]);;

let S2N_IMB_PAGE1 = prove
 (`contained (word 0:int64,1) (word 0:int64,4096)`,
  REWRITE_TAC[CONTAINED_QFREE; WORD_SUB_REFL; VAL_WORD_0; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The parts that mention the live blocks are monotone in them: the live     *)
(* blocks of h are live in h'.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_IMB_EX_MONO = prove
 (`!(P:A->bool) l l'. (!b. MEM b l ==> MEM b l') ==> EX P l ==> EX P l'`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN
  STRIP_TAC THEN EXISTS_TAC `x:A` THEN ASM_MESON_TAC[]);;

let imb_is_mem t = try fst(dest_const(fst(strip_comb t))) = "MEM" with _ ->
  false;;

let imb_is_ex t = try fst(dest_const(fst(strip_comb t))) = "EX" with _ ->
  false;;

let imb_is_all t = try fst(dest_const(fst(strip_comb t))) = "ALL" with _ ->
  false;;

(* goal  A ==> A'  where A' is A with the live blocks of h replaced by those
   of h', an assumption says that the live blocks of h stay live *)
let rec imb_mono_tac : tactic = fun (asl,w) ->
  let (a,c) = (try dest_imp w with Failure _ -> failwith "imb_mono_tac: not \
    an implication") in
  if aconv a c then (REWRITE_TAC[] THEN NO_TAC) (asl,w)
  else if is_conj a && is_conj c then
    (MATCH_MP_TAC MONO_AND THEN CONJ_TAC THENL [imb_mono_tac; imb_mono_tac])
      (asl,w)
  else if is_disj a && is_disj c then
    (MATCH_MP_TAC MONO_OR THEN CONJ_TAC THENL [imb_mono_tac; imb_mono_tac])
      (asl,w)
  else if is_imp a && is_imp c then
    (MATCH_MP_TAC MONO_IMP THEN CONJ_TAC THENL [REWRITE_TAC[] THEN NO_TAC;
      imb_mono_tac]) (asl,w)
  else if is_forall a && is_forall c then
    (MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN BETA_TAC THEN imb_mono_tac)
      (asl,w)
  else if is_exists a && is_exists c then
    (MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN BETA_TAC THEN imb_mono_tac)
      (asl,w)
  else if imb_is_all a && imb_is_all c then
    (MATCH_MP_TAC MONO_ALL THEN GEN_TAC THEN BETA_TAC THEN imb_mono_tac)
      (asl,w)
  else if imb_is_mem a && imb_is_mem c then
    (FIRST_ASSUM(fun th ->
       let x = rand(rator a) in
       ACCEPT_TAC(SPEC x th))) (asl,w)
  else if imb_is_ex a && imb_is_ex c then
    (MATCH_MP_TAC(SPEC_ALL S2N_IMB_EX_MONO) THEN ASM_REWRITE_TAC[]) (asl,w)
  else failwith "imb_mono_tac: unknown shape";;

let S2N_IMB_BUFS_MONO = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h':H) (s':armstate).
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     s2n_ims_bufs conn live h s'
     ==> s2n_ims_bufs conn live h' s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `s2n_ims_bufs (conn:int64) (live:H->(int64#num)list) (h:H)
    (s':armstate)` THEN
  REWRITE_TAC[s2n_ims_bufs; s2n_int_stuffer; ALL; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN imb_mono_tac);;

let S2N_IMB_CH_MONO = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h':H) ms (s':armstate).
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     s2n_int_ch conn live h ms s'
     ==> s2n_int_ch conn live h' ms s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `s2n_int_ch (conn:int64) (live:H->(int64#num)list) (h:H)
    (ms:(byte list)list) (s':armstate)` THEN
  REWRITE_TAC[s2n_int_ch; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN imb_mono_tac);;

let S2N_IMB_HEAP_MONO = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) (h':H) ms
    (s':armstate).
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     s2n_int_heap pc cfg conn live h ms s'
     ==> s2n_int_heap pc cfg conn live h' ms s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `s2n_int_heap pc cfg (conn:int64) (live:H->(int64#num)list) (h:H)
    (ms:(byte list)list) (s':armstate)` THEN
  REWRITE_TAC[s2n_int_heap; s2n_int_blobs; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN imb_mono_tac);;

(* ------------------------------------------------------------------------- *)
(* The zone of the window (the pieces of the connection, the known regions   *)
(* with the two prefixes, the live blocks other than the holes), the         *)
(* classification lemmas of the read sets of the parts and their transfer    *)
(* lemmas.                                                                   *)
(* ------------------------------------------------------------------------- *)

let imb_cp = `[(0,1769); (1788,1); (1792,104); (1900,8); (1909,195);
  (2112,2168)]:(num#num)list`;;

let imb_kk = `[word 0:int64,4096; word pc,846976; word(pc + 1016080),205832;
              (read (memory :> bytes64 (word_add (conn:int64) (word 168)))
                (s:armstate),936);
              (read (memory :> bytes64 (word_add (conn:int64) (word 176)))
                (s:armstate),936)]`;;

let imb_sel = `[1632;1672;1712;1816]:num list`;;

let s2n_imb_fpl_bufs = new_definition
 `s2n_imb_fpl_bufs (conn:int64) : (int64#num)list =
    APPEND (s2n_fp_stuffer (word_add conn (word s2n_connection__header_in)))
     (APPEND (s2n_fp_stuffer (word_add conn (word s2n_connection__buffer_in)))
      (APPEND (s2n_fp_stuffer (word_add conn (word s2n_connection__in)))
       (APPEND (s2n_fp_stuffer
                  (word_add conn (word s2n_connection__alert_in)))
               [word_add conn (word s2n_connection__in),8;
                word_add conn (word (s2n_connection__in + 8)),4;
                word_add conn (word s2n_connection__buffer_in),8;
                word_add conn (word (s2n_connection__buffer_in + 8)),4])))`;;

let S2N_IMB_AGREE_BUFS = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate) (s':armstate).
     s2n_agree (s2n_imb_fpl_bufs conn) s s'
     ==> (s2n_ims_bufs conn live h s' <=> s2n_ims_bufs conn live h s)`,
  S2N_AGREE_LEAF_TAC [s2n_imb_fpl_bufs; s2n_fp_stuffer]
   [s2n_ims_bufs; s2n_int_stuffer; ALL] []);;

let S2N_IMB_AGREE_MISC = prove
 (`!(conn:int64) g (s:armstate) (s':armstate).
     s2n_agree (s2n_ikh_fpl_iwf_misc conn) s s'
     ==> (s2n_ims_misc conn g s' <=> s2n_ims_misc conn g s)`,
  S2N_AGREE_LEAF_TAC [s2n_ikh_fpl_iwf_misc] [s2n_ims_misc] []);;

let imb_templates : (string * term * tactic) list = [
 "IMB_BUFS",
  `s2n_ikh_zc (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (s2n_imb_fpl_bufs conn)`,
  S2N_IKH_FIELDS_TAC [s2n_imb_fpl_bufs; s2n_fp_stuffer];

 "HEAP_INT_NK",
  `s2n_cfg_rel (pkv:num->int64->num option) ka kl (conn:int64) cfg
     (s:armstate) /\
   s2n_imb_pkg conn (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) s
   ==> s2n_ikh_zc conn CP K L (s2n_imb_fpl_heap_int cfg conn ms s)`,
  STRIP_TAC THEN
  FIRST_ASSUM(fun pk ->
    if ikh_head_is "s2n_imb_pkg" (concl pk)
    then MAP_EVERY ASSUME_TAC (S2N_IMB_PKG_FACTS pk) else NO_TAC) THEN
  REWRITE_TAC[s2n_imb_fpl_heap_int; LET_DEF; LET_END_DEF; S2N_IKH_ZC_APPEND]
    THEN
  REPEAT CONJ_TAC THENL
   [(* the fields of the connection *)
    S2N_IKH_FIELDS_TAC [s2n_imb_fpl_hi_c; s2n_fpl_hi_stuffer;
                        s2n_imb_fpl_hi_hio];
    (* the roots *)
    REWRITE_TAC[s2n_fpl_roots; LET_DEF; LET_END_DEF; S2N_IKH_ZC_NIL;
                S2N_IKH_ZC_CONS; S2N_WORD_ADD_NEST] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_IMB_ATOM_TAC];
    (* the map *)
    REWRITE_TAC[s2n_fpl_map; s2n_fpl_map_c; S2N_IKH_ZC_APPEND;
                S2N_IKH_ZC_CONS; S2N_IKH_ZC_NIL] THEN
    CONJ_TAC THENL
     [S2N_IMB_ATOM_TAC;
      MATCH_MP_TAC S2N_IKH_ZC_SUBLIST THEN
      EXISTS_TAC `s2n_fp_cfg_ok (conn:int64) (s:armstate)` THEN
      ASM_REWRITE_TAC[S2N_FPL_MAP_F_IN_CFG_OK]];
    (* the slots of the default certificates *)
    REWRITE_TAC[s2n_fp_default_certs; MAP; S2N_IKH_ZC_NIL; S2N_IKH_ZC_CONS;
                S2N_WORD_ADD_NEST] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; S2N_IMB_ATOM_TAC];
    (* the private key slots of the default certificates *)
    REWRITE_TAC[s2n_fp_default_pkeys] THEN
    MATCH_MP_TAC(BETA_RULE(ISPEC
      `\p:num#int64. (word_add (SND p)
                       (word s2n_cert_chain_and_key__private_key),8)`
      S2N_IKH_ZC_MAP_LIST)) THEN
    X_GEN_TAC `p:num#int64` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
                  `conn:int64`; `cfg:tls_cfg`; `s:armstate`; `p:num#int64`]
                 S2N_CFG_REL_CERT_MEM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[SND] THEN
    MATCH_MP_TAC S2N_IKH_ZC_MEM2 THEN
    EXISTS_TAC `s2n_fp_cfg_rel (cfg:tls_cfg) (conn:int64) (s:armstate)` THEN
    EXISTS_TAC `SND (p:num#int64)` THEN
    EXISTS_TAC `(s2n_cert_chain_and_key_size:num)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF THEN CONV_TAC NUM_REDUCE_CONV;
    (* the certificates of cfg_rel *)
    MATCH_MP_TAC S2N_IKH_ZC_SUBLIST THEN
    EXISTS_TAC `s2n_fp_cfg_rel (cfg:tls_cfg) (conn:int64) (s:armstate)` THEN
    ASM_REWRITE_TAC[S2N_FP_CERTS_IN_CFG_REL];
    (* the foreign regions *)
    REWRITE_TAC[s2n_fp_foreign; S2N_IKH_ZC_APPEND] THEN ASM_REWRITE_TAC[]];

 "KEX_NK",
  `s2n_imb_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_imb_fpl_kex_nk conn s)`,
  S2N_IMB_HEAP_TAC [s2n_imb_fpl_kex_nk];

 "CFG_REL_C",
  `s2n_imb_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms:(byte list)list) (s:armstate)
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_cfg_rel_c cfg conn s)`,
  S2N_IMB_HEAP_TAC [s2n_fpl_cfg_rel_c]];;

let imb_templates2 : (string * term * tactic) list = [
 "HASHES_C",
  `s2n_imb_pkg (conn:int64) (CP:(num#num)list) (K:(int64#num)list)
     (L:(int64#num)list) (SEL:num list) (pc:num) (ka:int64) (kl:num)
     (cfg:tls_cfg) (ms0:(byte list)list) (s:armstate) /\
   s2n_int_hashes pc mds mdr ka kl P conn ms fl s
   ==> s2n_ikh_zc conn CP K L (s2n_fpl_hashes_c pc conn s)`,
  STRIP_TAC THEN
  FIRST_ASSUM(fun pk ->
    if ikh_head_is "s2n_imb_pkg" (concl pk)
    then MAP_EVERY ASSUME_TAC (S2N_IMB_PKG_FACTS pk) else NO_TAC) THEN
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
  REWRITE_TAC[s2n_fpl_hashes_c; s2n_fpl_roots;
              S2N_IKH_ZC_APPEND; S2N_IKH_ZC_CONS; S2N_IKH_ZC_NIL;
              S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (S2N_IKH_LIVE_ATOM_TAC
           `(read (memory :> bytes64 (word_add conn (word 1912)))
               (s:armstate),496)` THEN NO_TAC);
         S2N_IMB_ATOM_TAC]];;

(* the transfer lemma of a part with extra antecedents in its agreement
   lemma (the equations of the decoders) *)
let imb_xf_build_rio (alem:thm) (zlem:thm) : thm =
  let a = xf_rename_apart "_x" alem and z = xf_rename_apart "_x" zlem in
  let (aants, acon) = xf_flat_imps (concl a) in
  let agr = find xf_is_agree aants in
  let extras = filter (fun t -> t <> agr) (if (match acon with
    Comb(Comb(Const("=",_),_),_) -> true | _ -> false) then aants else butlast
    aants) in
  let (r,s,s') = xf_dest_agree agr in
  let (q',q,use_eq) =
    (match acon with
       Comb(Comb(Const("=",_),l),rr) -> (l,rr,true)
     | _ -> (acon, last aants, false)) in
  let (zants, zcon) = xf_flat_imps (concl z) in
  let r0 = rand zcon in
  let inst = term_match [] r0 r in
  let z1 = INSTANTIATE_ALL inst z in
  let zants1 = map (instantiate inst) zants in
  let zcon1 = instantiate inst zcon in
  let zargs = snd(strip_comb(rator zcon1)) in
  let w = mk_var("W_x",`:(int64#num)list`) in
  let regions = mk_var("regions_x",`:(int64#num)list`) in
  let lv = mk_var("lv_x",`:(int64#num)list`) in
  let zf = list_mk_icomb "s2n_ikh_zf" (zargs @ [w]) in
  let zone = list_mk_icomb "s2n_ikh_zone" zargs in
  let zrio = vsubst [zone,`ZN:(int64#num)list`;
                     regions,`regions:(int64#num)list`;
                     lv,`lv:(int64#num)list`]
    `ALL (\z:int64#num.
            ALL (nonoverlapping z) regions \/ EX (contained z) lv) ZN` in
  let bag = vsubst [w,`W:(int64#num)list`;
                    regions,`regions:(int64#num)list`;
                    lv,`lv:(int64#num)list`; s,`s:armstate`; s',`s':armstate`]
    `!a:int64. ALL (nonoverlapping (a,1)) W /\
               (ALL (nonoverlapping (a,1)) regions \/
                EX (contained (a,1)) lv)
               ==> read (memory :> bytes8 a) s' =
                   read (memory :> bytes8 a) s` in
  let ant = list_mk_conj ([zf; bag; zrio] @ zants1 @ extras @ [q]) in
  let facts = CONJUNCTS (ASSUME ant) in
  let rec go th =
    if is_imp (concl th) then
      go (MP th (xf_prove_from facts (fst(dest_imp(concl th)))))
    else th in
  let zc_th = go z1 in
  let zf_th = el 0 facts and bag_th = el 1 facts and zrio_th = el 2 facts in
  let zca = ISPECL (zargs @ [w; r; s; s'; regions; lv]) S2N_IKH_ZC_AGREE_RIO in
  let ag_th = MP zca (CONJ zf_th (CONJ zc_th (CONJ zrio_th bag_th))) in
  let ex_ths = map (xf_prove_from facts) extras in
  let a_arg = end_itlist CONJ (ag_th :: ex_ths) in
  let eq_th = MP a a_arg in
  let res = if use_eq then EQ_MP (SYM eq_th) (last facts)
            else MP eq_th (last facts) in
  let th = DISCH ant res in
  GENL (frees (concl th)) th;;

let imb_orig_names =
  ["FIELDS";"IN_STATUS";"CB";"HEAP";"SCHEME";"POS";"ENV";"SID";"SECRETS"];;

let imb_all_templates =
  filter (fun (n,_,_) -> mem n imb_orig_names) ikh_templates_all @
  filter (fun (n,_,_) -> n = "IWF_MISC") ikh_templates_iwf @
  imb_zone_templates @ imb_templates @ imb_templates2;;

let (imb_ok, imb_bad) = ikh_prove_all imb_cp imb_kk imb_sel imb_all_templates;;

let () = if imb_bad <> [] then
  failwith ("imb_ok: no classification lemma for " ^
            String.concat "," imb_bad);;

let imb_parts_plain : (string * thm * string) list = [
  "s2n_srv_env", S2N_AGREE_ENV, "ENV";
  "s2n_srv_fields_in", S2N_AGREE_FIELDS_IN, "FIELDS";
  "s2n_srv_in_rel", S2N_AGREE_IN_REL, "PENDING_IN";
  "pending_in_eq", S2N_AGREE_PENDING_IN_EQ, "PENDING_IN";
  "s2n_srv_cb", S2N_AGREE_CB, "CB";
  "s2n_cfg_ok", S2N_AGREE_CFG_OK, "CFG_OK";
  "s2n_srv_pos_ok", S2N_AGREE_POS_OK, "POS";
  "s2n_srv_in_status", S2N_AGREE_IN_STATUS, "IN_STATUS";
  "s2n_int_sid", S2N_AGREE_SID, "SID";
  "s2n_int_ch", S2N_AGREE_CH, "CH";
  "s2n_drv_secrets", S2N_AGREE_DRV_SECRETS, "SECRETS";
  "s2n_int_choice", S2N_AGREE_CHOICE, "CHOICE";
  "s2n_int_fresh", S2N_AGREE_FRESH, "FRESH";
  "s2n_int_suite", S2N_AGREE_SUITE, "SUITE";
  "s2n_int_scheme", S2N_AGREE_SCHEME, "SCHEME";
  "s2n_int_map", S2N_AGREE_MAP, "MAP";
  "s2n_srv_fl_pos", S2N_AGREE_FL_POS, "POS"];;

let imb_parts_dec : (string * thm * string) list = [
  "s2n_cfg_rel", S2N_IMB_AGR_CFG_REL_DEC, "CFG_REL_C";
  "s2n_int_hashes", S2N_IMB_AGR_HASHES_DEC, "HASHES_C";
  "s2n_int_kex", S2N_IMB_AGR_KEX_DEC, "KEX_NK";
  "s2n_ims_bufs", S2N_IMB_AGREE_BUFS, "IMB_BUFS";
  "s2n_int_heap", S2N_IMB_AGREE_HEAP_INT, "HEAP_INT_NK";
  "s2n_ims_misc", S2N_IMB_AGREE_MISC, "IWF_MISC"];;

let imb_tbl =
  List.concat (map (fun (n,a,t) ->
    try [n, s2n_ikh_xf_build_rio a (assoc t imb_ok)]
    with Failure m -> failwith ("imb_tbl: " ^ n ^ ": " ^ m)) imb_parts_plain) @
  List.concat (map (fun (n,a,t) ->
    try [n, imb_xf_build_rio a (assoc t imb_ok)]
    with Failure m -> failwith ("imb_tbl: " ^ n ^ ": " ^ m)) imb_parts_dec);;
