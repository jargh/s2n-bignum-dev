(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE READ SET OF THE HANDSHAKE HASHES IN THE ZONE: every region of         *)
(* s2n_fpl_hashes is empty or inside the zone of the wrapper of              *)
(* s2n_negotiate (s2n_negw_zone): the fields of the connection, the block of *)
(* the handshake hashes (a live block, not the connection: it is at most 496 *)
(* bytes), the slice of the table of digests in the data of the image, the   *)
(* suite that the secure parameters point to (a foreign region of the heap   *)
(* part) and the memory of AWS-LC.                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_foot2_hashes.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_zone.ml";;

let S2N_AGR_LIVE_ATOM_TAC (blk:term) : tactic =
  DISJ2_TAC THEN MATCH_MP_TAC S2N_ZONE_LIVE THEN EXISTS_TAC blk THEN
  REWRITE_TAC[CONTAINED_REFL; PAIR_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];;

let S2N_ZC_FPL_HASHES = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms0
    mds mdr P ms fl (s:armstate).
     s2n_int_heap pc cfg conn live h ms0 s /\ s2n_srv_heap conn live h s /\
     s2n_int_hashes pc mds mdr ka kl P conn ms fl s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_hashes pc ka kl conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY ASSUME_TAC(CONJUNCTS(SPECL
    [`ka:int64`; `kl:num`; `io:int64`; `iol:num`]
    (MATCH_MP S2N_ZC_PARTS_OF_HEAP
      (CONJ (ASSUME `s2n_int_heap pc (cfg:tls_cfg) (conn:int64)
                       (live:H->(int64#num)list) (h:H)
                       (ms0:(byte list)list) (s:armstate)`)
            (ASSUME `s2n_srv_heap (conn:int64) (live:H->(int64#num)list)
                       (h:H) (s:armstate)`))))) THEN
  SUBGOAL_THEN `~(read (memory :> bytes64 (word_add conn (word 1912)))
                    (s:armstate) = word 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if s2n_agr_is_head "s2n_int_hashes" th then
       ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[s2n_int_hashes; LET_DEF;
                                         LET_END_DEF] th))
       else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (read (memory :> bytes64 (word_add conn (word 1912)))
                       (s:armstate),496) ((live:H->(int64#num)list) (h:H))`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_disj(concl th) &&
        can (find_term (fun t -> t = `1912`)) (concl th) then
        DISJ_CASES_THEN2
          (fun h0 -> FIRST_X_ASSUM(fun nz -> CONTR_TAC(MP (NOT_ELIM nz) h0)))
          ACCEPT_TAC th else NO_TAC);
    ALL_TAC] THEN
  REWRITE_TAC[s2n_fpl_hashes; s2n_fpl_hashes_c; s2n_fpl_roots; S2N_ZC_APPEND;
              S2N_ZC_CONS; S2N_ZC_NIL; S2N_WORD_ADD_NEST; LET_DEF;
              LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         S2N_AGR_LIVE_ATOM_TAC
           `(read (memory :> bytes64 (word_add conn (word 1912)))
               (s:armstate),496)` THEN NO_TAC;
         S2N_ZC_ATOM_TAC]);;
