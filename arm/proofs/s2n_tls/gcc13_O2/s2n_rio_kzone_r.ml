(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The lemmas of S2N_RIO_KBLIND_R (s2n_rrt_kbo_spec.ml): the relation of the *)
(* record layer (s2n_rel_rec: the implicit IVs and the sequence numbers of   *)
(* the secure crypto parameters, which the traces with one or two Finished   *)
(* messages tie to the records of the ghost state) at a state that agrees    *)
(* with the state before outside the regions of the read, for the new        *)
(* records ri' of the ghost state. The read writes the client's sequence     *)
(* number of the secure block (the bytes 936 to 944 of the block: a          *)
(* protected record counts one more), and keeps the pointer to the block,    *)
(* the implicit IVs (12 bytes each, at the offsets 904 and 920) and the      *)
(* server's sequence number (the bytes 944 to 952), which are pieces of the  *)
(* zone of s2n_rio_kzone_n.ml. The relation is split in its clauses on the   *)
(* client's sequence number (s2n_rkr_rel has it as a parameter, so that the  *)
(* other clauses are read at the state s only), and the clauses on it are    *)
(* the antecedent of the lemma.                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_kbo_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kzone_am.ml";;

(* ------------------------------------------------------------------------- *)
(* s2n_rel_rec with the bytes of the client's sequence number as a parameter *)
(* ------------------------------------------------------------------------- *)

let s2n_rkr_rel = new_definition
 `s2n_rkr_rel P (conn:int64) (tr:tls_ev list) (ri:tls_rec list)
              (ro:tls_rec list) (ss:byte list) (cs:byte list)
              (s:armstate) <=>
    let ms = tls_ev_msgs tr in
    let H = tls_p_H P and c = tls_ms_suite ms in
    let sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s in
    let siv = read (memory :> bytelist
                (word_add sec (word s2n_crypto_parameters__server_implicit_iv),
                 12)) s
    and civ = read (memory :> bytelist
                (word_add sec (word s2n_crypto_parameters__client_implicit_iv),
                 12)) s
    and sseq = read (memory :> bytelist
                (word_add sec
                  (word s2n_crypto_parameters__server_sequence_number),
                 8)) s in
    (tls_sent_sh ms ==> ~(sec = word 0)) /\
    (tls_sent_sh ms /\ tls_nfin ms = 0
     ==> siv = tls_s_hs_iv P c ss (tls_sh_prefix ms) /\
         sseq = tls_uint 8 (LENGTH (FILTER tls_rec_prot ro))) /\
    (tls_nfin ms = 1
     ==> siv = tls_traffic_iv H c (tls_s_ap_secret H c ss (tls_ms_to_sfin ms))
         /\ sseq = tls_uint 8 0 /\
         civ = tls_c_hs_iv P c ss (tls_sh_prefix ms) /\
         cs = tls_uint 8 (LENGTH (FILTER tls_rec_prot ri))) /\
    (tls_nfin ms = 2
     ==> siv = tls_traffic_iv H c (tls_s_ap_secret H c ss (tls_ms_to_sfin ms))
         /\ civ = tls_traffic_iv H c
                    (tls_c_ap_secret H c ss (tls_ms_to_sfin ms)) /\
         sseq = tls_uint 8 0 /\ cs = tls_uint 8 0)`;;

let S2N_RKR_REL_EQ = prove
 (`!P (conn:int64) tr ri ro ss (s:armstate).
     s2n_rel_rec P conn tr ri ro ss s <=>
     s2n_rkr_rel P conn tr ri ro ss
       (read (memory :> bytelist
          (word_add (read (memory :> bytes64
                       (word_add conn (word s2n_connection__secure))) s)
                    (word s2n_crypto_parameters__client_sequence_number),8))
          s) s`,
  REWRITE_TAC[s2n_rel_rec; s2n_rkr_rel; LET_DEF; LET_END_DEF]);;

(* the read set of the clauses that the read keeps *)
let s2n_rkr_fpl = new_definition
 `s2n_rkr_fpl (conn:int64) (s:armstate) : (int64#num)list =
    let sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s in
    [word_add conn (word s2n_connection__secure),8;
     word_add sec (word s2n_crypto_parameters__server_implicit_iv),12;
     word_add sec (word s2n_crypto_parameters__client_implicit_iv),12;
     word_add sec (word s2n_crypto_parameters__server_sequence_number),8]`;;

let S2N_RKR_AGREE_REL = prove
 (`!P (conn:int64) tr ri ro ss cs (s:armstate) (s':armstate).
     s2n_agree (s2n_rkr_fpl conn s) s s'
     ==> (s2n_rkr_rel P conn tr ri ro ss cs s' <=>
          s2n_rkr_rel P conn tr ri ro ss cs s)`,
  S2N_AGREE_LEAF_TAC [s2n_rkr_fpl] [s2n_rkr_rel] []);;

let S2N_RKR_SEC_EQ = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_rkr_fpl conn s) s s'
     ==> read (memory :> bytes64 (word_add conn (word 176))) s' =
         read (memory :> bytes64 (word_add conn (word 176))) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_rkr_fpl; LET_DEF; LET_END_DEF; S2N_AGREE_CONS;
              S2N_AGREE_NIL; S2N_RD64] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The agreement lemma: the clauses on the client's sequence number are the  *)
(* antecedent (the bytes at s', read through the pointer at s).              *)
(* ------------------------------------------------------------------------- *)

let s2n_rkr_cs_hyps (tr:string) (ri':string) : string =
  "(tls_nfin (tls_ev_msgs " ^ tr ^ ") = 1 ==> " ^ s2n_rrt_cseq "s'" ^
  " = tls_uint 8 (LENGTH (FILTER tls_rec_prot " ^ ri' ^ "))) /\\ \
   (tls_nfin (tls_ev_msgs " ^ tr ^ ") = 2 ==> " ^ s2n_rrt_cseq "s'" ^
  " = tls_uint 8 0)";;

let s2n_rkr_imp_stmt = parse_term
 ("!P (conn:int64) (tr:tls_ev list) (ri:tls_rec list) (ri':tls_rec list) \
    (ro:tls_rec list) (ss:byte list) (s:armstate) (s':armstate). \
     s2n_agree (s2n_rkr_fpl conn s) s s' /\\ " ^ s2n_rkr_cs_hyps "tr" "ri'" ^
  " ==> (s2n_rel_rec P conn tr ri ro ss s \
          ==> s2n_rel_rec P conn tr ri' ro ss s')");;

let S2N_RKR_AGREE_REL_IMP = prove(s2n_rkr_imp_stmt,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_agree" th
                        then ASSUME_TAC(MATCH_MP S2N_RKR_SEC_EQ th)
                        else NO_TAC) THEN
  REWRITE_TAC[S2N_RKR_REL_EQ] THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_agree" th
    then MP_TAC(SPECL [`P:tls_prims`; `conn:int64`; `tr:tls_ev list`;
         `ri':tls_rec list`; `ro:tls_rec list`; `ss:byte list`;
         `read (memory :> bytelist (word_add (read (memory :> bytes64
            (word_add (conn:int64) (word 176))) (s:armstate)) (word 936),8))
            (s':armstate)`;
         `s:armstate`; `s':armstate`] S2N_RKR_AGREE_REL) THEN
         ANTS_TAC THENL [ACCEPT_TAC th; DISCH_THEN SUBST1_TAC]
    else NO_TAC) THEN
  REWRITE_TAC[s2n_rkr_rel; LET_DEF; LET_END_DEF] THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) then MP_TAC th else NO_TAC)) THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The read set is in the zone of N: the IVs are in the piece of the secure  *)
(* block from the byte 472 to the byte 936, the sequence number in the piece *)
(* from 944 on.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_RKR_ZC_FPL = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_rkz_pkg pc ka kl io iol cfg ms conn L s /\
     s2n_rkn_pkgc conn L s /\
     (read (memory :> bytes64 (word_add conn (word 176))) s = word 0 \/
      MEM (word_add (read (memory :> bytes64 (word_add conn (word 176))) s)
             (word 472),464) L)
     ==> s2n_rkz_zc pc ka kl io iol conn L (s2n_rkr_fpl conn s)`,
  REPEAT GEN_TAC THEN
  S2N_RKN_HEAP_TAC [s2n_rkr_fpl]);;

let S2N_RKR_PIECE_MEM = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) hd hs (s:armstate).
     read (memory :> bytes64 (word_add conn (word 176))) s = word 0 \/
     MEM (word_add (read (memory :> bytes64 (word_add conn (word 176))) s)
            (word 472),464) (s2n_rkn_list conn live h hd hs s)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `read (memory :> bytes64 (word_add (conn:int64) (word 176)))
                   (s:armstate) = word 0` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_rkn_list; s2n_rkn_gaps; s2n_rkn_gaps_of; LET_DEF;
              LET_END_DEF; MEM_APPEND; MEM; s2n_fp_blk; s2n_fp_blko;
              PAIR_EQ] THEN
  ASM_REWRITE_TAC[]);;

(* the transfer lemma (the builder of s2n_rio_kzone_am.ml) *)
let S2N_RKR_XF = s2n_rkm_xf_build S2N_RKR_AGREE_REL_IMP S2N_RKR_ZC_FPL;;
