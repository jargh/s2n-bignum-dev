(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE READ SET OF THE STORED CLIENTHELLO IN THE ZONE: every region of       *)
(* s2n_fpl_ch is empty or inside the zone of the wrapper of s2n_negotiate    *)
(* (s2n_negw_zone): the struct of the hello and the bitmap of the            *)
(* extensions are fields of the connection (below the flag and the event);   *)
(* the raw message is a block that the connection owns, a live block that is *)
(* not the connection (or empty): s2n_int_heap says that the blob of the    *)
(* stored hello is one of the owned blocks, apart from the connection.       *)
(*                                                                           *)
(* The connection is not NULL: s2n_int_ch says that the raw message is a     *)
(* live block of the allocator, but not that its address is not zero, and a  *)
(* block (0,4280) would be the connection block of a NULL connection, which  *)
(* is not in the zone (the allocator model has no live block at 0).          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_foot2_ch.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_zone.ml";;

(* a live block of the allocator that is a block of the connection's        *)
(* (s2n_blk_ok: NULL, empty, or not the connection) is empty or in the zone *)

let S2N_AGR_ZC_BLOCK = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H)
    (d:int64) n.
     ~(conn = word 0) /\ MEM (d,n) (live h) /\ s2n_blk_ok conn live h d n
     ==> n = 0 \/
         EX (contained (d,n)) (s2n_negw_zone pc ka kl io iol conn live h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_ZONE_LIVE THEN EXISTS_TAC `(d:int64,n:num)` THEN
  ASM_REWRITE_TAC[CONTAINED_REFL] THEN
  ASM_CASES_TAC `d:int64 = word 0` THENL
   [REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[s2n_blk_ok]]);;

let S2N_ZC_FPL_CH = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms0 ms
    (s:armstate).
     s2n_int_heap pc cfg conn live h ms0 s /\ s2n_int_bufs conn live h s /\
     s2n_srv_heap conn live h s /\ s2n_int_ch conn live h ms s /\
     ~(conn = word 0)
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_ch conn ms s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_fpl_ch; S2N_ZC_APPEND; S2N_ZC_CONS; S2N_ZC_NIL; LET_DEF;
              LET_END_DEF] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_ZC_ATOM_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[S2N_ZC_NIL; S2N_ZC_CONS] THEN
  FIRST_ASSUM(fun fact -> if is_neg(concl fact) then
    FIRST_ASSUM(fun th -> if s2n_agr_is_head "s2n_int_ch" th then
       MAP_EVERY ASSUME_TAC
         (CONJUNCTS (REWRITE_RULE [s2n_int_ch; LET_DEF; LET_END_DEF; fact]
                       th))
       else NO_TAC) else NO_TAC) THEN
  ASSUME_TAC(CONJUNCT2(CONJUNCT2(MATCH_MP S2N_INT_HEAP_OWN
    (ASSUME `s2n_int_heap pc (cfg:tls_cfg) (conn:int64)
               (live:H->(int64#num)list) (h:H) (ms0:(byte list)list)
               (s:armstate)`)))) THEN
  FIRST_X_ASSUM(fun th -> if s2n_agr_is_head "s2n_blk_ok" th then
    ASSUME_TAC(REWRITE_RULE
      [ASSUME `val (read (memory :> bytes32
                 (word_add conn (word 2760))) (s:armstate)) =
               LENGTH (LAST (FILTER (\m. ~(m = []) /\
                 HD m = tls_msg_client_hello) (ms:(byte list)list))) - 4`]
      th) else NO_TAC) THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
    `conn:int64`; `live:H->(int64#num)list`; `h:H`;
    `read (memory :> bytes64 (word_add conn (word 2752))) (s:armstate)`;
    `LENGTH (LAST (FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
       (ms:(byte list)list))) - 4`] S2N_AGR_ZC_BLOCK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;
