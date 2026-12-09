(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PARTS OF THE HEAD INVARIANT THAT READ THE HEAP, AFTER A READ THAT     *)
(* RETURNS BEFORE THE HEADER OF THE RECORD IS COMPLETE: the lemmas of the    *)
(* proof of S2N_RRS_KX5 (s2n_rrs_kx5_proof.ml). The read writes only the     *)
(* regions of s2n_rio_wrd and, when buffer_in had no block, allocates one;   *)
(* the zone of s2n_rio_kzone.ml (the part of the memory that the read does   *)
(* not write) gives the agreement of the two states on the read sets of the  *)
(* parts, and each part is transferred to the new state:                     *)
(*  - the stored ClientHello (s2n_int_ch): its struct has the version bytes  *)
(*    that this outcome keeps, and the block of the raw message is a live    *)
(*    block of the zone (S2N_RRS_CH_XFER);                                   *)
(*  - the state of handshake.io (S2N_RRS_IO_XFER, S2N_RRS_HS_XFER): its      *)
(*    bytes are in the block of handshake.io;                                *)
(*  - the heap part s2n_mp_heap_k (S2N_RRS_HEAPK_A, S2N_RRS_HEAPK_B): the    *)
(*    part is split into the list of the owned blocks, the foreign regions   *)
(*    and the rest (s2n_rrs_hk34), which depends on the state only through   *)
(*    the zone; the list of the owned blocks differs at the block of         *)
(*    buffer_in (the new block, apart from every live block of the heap      *)
(*    before, or the same block).                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_bhead_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_helpers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kzone.ml";;

(* ------------------------------------------------------------------------- *)
(* The definitions of the part of heap_k that reads the state, and the       *)
(* list lemmas.                                                              *)
(* ------------------------------------------------------------------------- *)

let s2n_rrs_hk34 = new_definition
 `s2n_rrs_hk34 (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list) (h:H)
    (s:armstate) <=>
    (let config = read (memory :> bytes64
                    (word_add conn (word s2n_connection__config))) s in
     MEM (config,s2n_config_size) (live h) /\
     ALL (\p. MEM (SND p,s2n_cert_chain_and_key_size) (live h) /\
              MEM (read (memory :> bytes64
                    (word_add (SND p)
                      (word s2n_cert_chain_and_key__private_key))) s,48)
                  (live h))
         (s2n_default_certs config s)) /\
    (let config = read (memory :> bytes64
                    (word_add conn (word s2n_connection__config))) s in
     let map = read (memory :> bytes64
                (word_add config (word s2n_config__domain_name_to_cert_map)))
                s in
     let tbl = read (memory :> bytes64
                (word_add map (word s2n_map__table))) s
     and cap = val(read (memory :> bytes32
                (word_add map (word s2n_map__capacity))) s) in
     ALL (\r. SND r = 0 \/ nonoverlapping r (config,s2n_config_size))
         (APPEND (s2n_fp_certs (s2n_default_certs config s)
                               (tls_cfg_certs cfg) s)
                 (if map = word 0 then []
                  else APPEND [map,24; tbl,48 * cap]
                              (s2n_fp_map_only tbl cap s))))`;;

let S2N_RRS_HEAPK_SPLIT = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
     s2n_mp_heap_k pc cfg conn live h ms s <=>
     ALL (\b. SND b = 0 \/ MEM b (live h)) (s2n_owned conn s) /\
     PAIRWISE nonoverlapping (s2n_owned conn s) /\
     s2n_rrs_hk34 cfg conn live h s /\
     ALL (\r. EX (contained r)
                [word 0,4096; word pc,libs2n_size;
                 word(pc + libs2n_data),libs2n_data_size] \/
              (EX (contained r) (live h) /\
               ALL (nonoverlapping r) (s2n_owned conn s)))
         (s2n_fp_foreign cfg conn ms s) /\
     (let config = read (memory :> bytes64
                    (word_add conn (word s2n_connection__config))) s in
      ALL (\r. SND r = 0 \/ nonoverlapping r (config,s2n_config_size))
          (s2n_owned conn s))`,
  REWRITE_TAC[s2n_mp_heap_k; s2n_rrs_hk34] THEN CONV_TAC TAUT);;

let S2N_RRS_MONO_HK34 = prove
 (`!cfg (conn:int64) (live:H->(int64#num)list) (h:H) (h':H) (s:armstate).
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     s2n_rrs_hk34 cfg conn live h s
     ==> s2n_rrs_hk34 cfg conn live h' s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rrs_hk34; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `ALL (\p. MEM (SND p,s2n_cert_chain_and_key_size) (live (h:H)) /\
              MEM (read (memory :> bytes64
                    (word_add (SND p)
                      (word s2n_cert_chain_and_key__private_key)))
                        (s:armstate),48)
                  (live h))
         (s2n_default_certs (read (memory :> bytes64
                    (word_add (conn:int64) (word s2n_connection__config))) s)
                      s)` THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
  X_GEN_TAC `p:num#int64` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  BETA_TAC THEN ASM_MESON_TAC[]);;

let S2N_RRS_MONO_CH = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h':H) ms (s:armstate).
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     s2n_int_ch conn live h ms s
     ==> s2n_int_ch conn live h' ms s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_ch; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* the replacement of one element of a list of regions *)

let S2N_RRS_ALL_REPL = prove
 (`!(P:A->bool) pre x y post.
     ALL P (APPEND pre (CONS x post)) /\ P y
     ==> ALL P (APPEND pre (CONS y post))`,
  REWRITE_TAC[ALL_APPEND; ALL] THEN MESON_TAC[]);;

let S2N_RRS_ALL_DROP = prove
 (`!(P:A->bool) pre x post.
     ALL P (APPEND pre (CONS x post)) ==> ALL P (APPEND pre post)`,
  REWRITE_TAC[ALL_APPEND; ALL] THEN MESON_TAC[]);;

let S2N_RRS_NOV_SYM = S2N_NEGW_NONOV_SYM;;

let S2N_RRS_PW_REPL = prove
 (`!(pre:(int64#num)list) (x:int64#num) (y:int64#num) post.
     PAIRWISE nonoverlapping (APPEND pre (CONS x post)) /\
     ALL (nonoverlapping y) (APPEND pre post)
     ==> PAIRWISE nonoverlapping (APPEND pre (CONS y post))`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; PAIRWISE; ALL; ALL_APPEND] THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[S2N_RRS_NOV_SYM];
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:int64#num`; `y:int64#num`;
                                    `post:(int64#num)list`]) THEN
      ASM_REWRITE_TAC[ALL_APPEND]]]);;

(* ------------------------------------------------------------------------- *)
(* Agreement on a region of the zone, joined regions, the block at the       *)
(* first page.                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_RRS_AGREE_ZONE = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) (live:H->(int64#num)list)
    (h:H) regions (W:(int64#num)list) (s:armstate) (s':armstate)
    (a:int64) (n:num).
     s2n_rkz_zf pc ka kl io iol conn L W /\
     s2n_rkz_agr W regions live h s s' /\
     s2n_rkz_zok pc ka kl io iol conn L regions live h /\
     (n = 0 \/ EX (contained (a,n)) (s2n_rkz_zone pc ka kl io iol conn L))
     ==> read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `L:(int64#num)list`; `live:H->(int64#num)list`;
                `h:H`; `regions:(int64#num)list`; `W:(int64#num)list`;
                `[(a:int64),(n:num)]`; `s:armstate`;
                `s':armstate`] S2N_RKZ_ZC_AGREE) THEN
  SUBGOAL_THEN `s2n_rkz_zc pc ka kl io iol conn L [(a:int64),(n:num)]`
    ASSUME_TAC THENL
   [REWRITE_TAC[s2n_rkz_zc; ALL; SND] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[s2n_agree; ALL]);;

let S2N_RRS_AGREE_JOIN = prove
 (`!(a:int64) m n (s:armstate) (s':armstate).
     read (memory :> bytes(a,m)) s' = read (memory :> bytes(a,m)) s /\
     read (memory :> bytes(word_add a (word m),n)) s' =
     read (memory :> bytes(word_add a (word m),n)) s
     ==> read (memory :> bytes(a,m + n)) s' = read (memory :> bytes(a,m + n))
       s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  UNDISCH_TAC `read (memory :> bytes(a,m)) (s':armstate) = read (memory :>
    bytes(a,m)) (s:armstate)` THEN
  UNDISCH_TAC `read (memory :> bytes(word_add a (word m),n)) (s':armstate) =
     read (memory :> bytes(word_add a (word m),n)) (s:armstate)` THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[]);;

let S2N_RRS_NOV_PAGE0 = prove
 (`!n. n < 2 EXP 64 /\ nonoverlapping (word 0:int64,4096) (word 0:int64,n)
       ==> n = 0`,
  GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`(word 0:int64,1)`; `(word 0:int64,(n:num))`]
               S2N_CONTAINED_NONEMPTY_OVERLAP) THEN
  REWRITE_TAC[SND; ARITH_RULE `~(1 = 0)`] THEN
  SUBGOAL_THEN `contained (word 0:int64,1) (word 0:int64,n)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word 0:int64,4096)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_NEGW_CONTAINED_OFF0 THEN CONV_TAC NUM_REDUCE_CONV;
    ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN ASM_REWRITE_TAC[]]);;

let S2N_RRS_BLK_REGION = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (live:H->(int64#num)list) (h:H) (d:int64) (n:num).
     n < 2 EXP 32 /\ MEM (d,n) (live h) /\
     ALL (\b. ALL (\x. nonoverlapping x b) (s2n_rkz_known pc ka kl io iol))
         (live h) /\
     s2n_rkz_blk_ok conn L d n /\
     (!b. MEM b L ==> MEM b (live h))
     ==> n = 0 \/ EX (contained (d,n)) (s2n_rkz_zone pc ka kl io iol conn L)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `s2n_rkz_blk_ok conn L (d:int64) (n:num)` THEN
  REWRITE_TAC[s2n_rkz_blk_ok] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)) THENL
   [SUBGOAL_THEN `nonoverlapping (word 0:int64,4096) (d:int64,n:num)`
      ASSUME_TAC THENL
     [MP_TAC(SPEC `(d:int64,n:num)` (REWRITE_RULE[GSYM ALL_MEM]
        (ASSUME `ALL (\b. ALL (\x. nonoverlapping x b)
                              (s2n_rkz_known pc ka kl io iol))
                     ((live:H->(int64#num)list) (h:H))`))) THEN
      ASM_REWRITE_TAC[s2n_rkz_known; ALL] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(word 0:int64,4096)` o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> t = `4096`)) (concl th) &&
          can (find_term (fun t -> t = `MEM:int64#num->(int64#num)list->bool`))
              (concl th))) THEN
      REWRITE_TAC[MEM];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> concl th = `d:int64 = word 0`)) THEN
    MP_TAC(SPEC `n:num` S2N_RRS_NOV_PAGE0) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [ASM_ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
                    ALL_TAC] THEN
    ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    MATCH_MP_TAC S2N_RKZ_ZONE_LIVE THEN EXISTS_TAC `(d:int64,n:num)` THEN
    ASM_REWRITE_TAC[S2N_RKZ_CONTAINED_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The stored ClientHello.                                                   *)
(* ------------------------------------------------------------------------- *)

(* the agreement of the region (a,n) from the zone, in a goal of the form
   read (bytes (a,n)) s' = read (bytes (a,n)) s *)

let rrs_zagr (a:term) (n:term) : tactic =
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `L:(int64#num)list`; `live:H->(int64#num)list`;
                `h:H`; `regions:(int64#num)list`; `W:(int64#num)list`;
                `s:armstate`; `s':armstate`; a; n] S2N_RRS_AGREE_ZONE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN MATCH_MP_TAC S2N_RKZ_ZONE_CONN THEN
      CONV_TAC NUM_REDUCE_CONV];
    DISCH_THEN ACCEPT_TAC];;

let rrs_join_inst a m n =
  CONV_RULE (DEPTH_CONV NUM_ADD_CONV)
    (REWRITE_RULE [S2N_WORD_ADD_NEST]
      (SPECL [a; m; n; `s:armstate`; `s':armstate`] S2N_RRS_AGREE_JOIN));;

let S2N_RRS_CH_XFER = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (live:H->(int64#num)list) (h:H) (h':H) ms regions (W:(int64#num)list)
    (s:armstate) (s':armstate).
     s2n_rkz_zf pc ka kl io iol conn L W /\
     s2n_rkz_agr W regions live h s s' /\
     s2n_rkz_zok pc ka kl io iol conn L regions live h /\
     s2n_rkz_blk_ok conn L
       (read (memory :> bytes64 (word_add conn (word 2752))) s)
       (val(read (memory :> bytes32 (word_add conn (word 2760))) s)) /\
     ALL (\b. ALL (\x. nonoverlapping x b) (s2n_rkz_known pc ka kl io iol))
         (live h) /\
     read (memory :> bytes(word_add conn (word 3585),2)) s' =
     read (memory :> bytes(word_add conn (word 3585),2)) s /\
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     (!b. MEM b L ==> MEM b (live h)) /\
     s2n_int_ch conn live h ms s
     ==> s2n_int_ch conn live h' ms s'`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MATCH_MP_TAC S2N_RRS_MONO_CH THEN EXISTS_TAC `h:H` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `ms:(byte list)list`; `s:armstate`; `s':armstate`]
               S2N_AGREE_CH) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(fun th -> MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC)] THEN
  REWRITE_TAC[s2n_fpl_ch; LET_DEF; LET_END_DEF; S2N_AGREE_APPEND;
              S2N_AGREE_CONS; S2N_AGREE_NIL] THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `read (memory :> bytes(word_add (conn:int64) (word
       2752),833)) (s':armstate) = read (memory :> bytes(word_add conn (word
       2752),833)) (s:armstate)` ASSUME_TAC THENL
       [rrs_zagr `word_add (conn:int64) (word 2752)` `833`; ALL_TAC] THEN
      SUBGOAL_THEN `read (memory :> bytes(word_add (conn:int64) (word 3587),5))
        (s':armstate) = read (memory :> bytes(word_add conn (word 3587),5))
        (s:armstate)` ASSUME_TAC THENL
       [rrs_zagr `word_add (conn:int64) (word 3587)` `5`; ALL_TAC] THEN
      ACCEPT_TAC(MP (rrs_join_inst `word_add (conn:int64) (word 2752)` `833`
        `7`)
        (CONJ
          (ASSUME `read (memory :> bytes(word_add (conn:int64) (word
            2752),833)) (s':armstate) = read (memory :> bytes(word_add conn
            (word 2752),833)) (s:armstate)`)
          (MP (rrs_join_inst `word_add (conn:int64) (word 3585)` `2` `5`)
            (CONJ
              (ASSUME `read (memory :> bytes(word_add (conn:int64) (word
                3585),2)) (s':armstate) = read (memory :> bytes(word_add conn
                (word 3585),2)) (s:armstate)`)
              (ASSUME `read (memory :> bytes(word_add (conn:int64) (word
                3587),5)) (s':armstate) = read (memory :> bytes(word_add conn
                (word 3587),5)) (s:armstate)`)))));
      rrs_zagr `word_add (conn:int64) (word 83)` `3`];
    COND_CASES_TAC THENL [REWRITE_TAC[S2N_AGREE_NIL]; ALL_TAC] THEN
    REWRITE_TAC[S2N_AGREE_CONS; S2N_AGREE_NIL] THEN
    FIRST_ASSUM(fun fact -> if is_neg(concl fact) then
      FIRST_ASSUM(fun th ->
        if (try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_int_ch"
            with Failure _ -> false)
        then MAP_EVERY ASSUME_TAC
          (CONJUNCTS (REWRITE_RULE [s2n_int_ch; LET_DEF; LET_END_DEF; fact]
            th))
        else NO_TAC) else NO_TAC) THEN
    SUBGOAL_THEN `LENGTH (LAST (FILTER (\m. ~(m = []) /\ HD m =
      tls_msg_client_hello) (ms:(byte list)list))) - 4 < 2 EXP 32` ASSUME_TAC
      THENL
     [MP_TAC(SPECL [`word_add (conn:int64) (word 2760)`; `s:armstate`]
                   S2N_RD32_LT) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `s2n_rkz_blk_ok conn (L:(int64#num)list) (read (memory :>
      bytes64 (word_add (conn:int64) (word 2752))) (s:armstate)) (LENGTH (LAST
      (FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) (ms:(byte
      list)list))) - 4)` ASSUME_TAC THENL
     [UNDISCH_TAC `s2n_rkz_blk_ok conn (L:(int64#num)list) (read (memory :>
       bytes64 (word_add (conn:int64) (word 2752))) (s:armstate)) (val(read
       (memory :> bytes32 (word_add conn (word 2760))) s))` THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `conn:int64`; `L:(int64#num)list`; `live:H->(int64#num)list`;
                  `h:H`; `regions:(int64#num)list`; `W:(int64#num)list`;
                  `s:armstate`; `s':armstate`;
                  `read (memory :> bytes64 (word_add (conn:int64) (word 2752)))
                    (s:armstate)`;
                  `LENGTH (LAST (FILTER (\m. ~(m = []) /\ HD m =
                    tls_msg_client_hello) (ms:(byte list)list))) - 4`]
                 S2N_RRS_AGREE_ZONE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`;
                      `iol:num`; `conn:int64`; `L:(int64#num)list`;
                      `live:H->(int64#num)list`; `h:H`;
                      `read (memory :> bytes64 (word_add (conn:int64) (word
                        2752))) (s:armstate)`;
                      `LENGTH (LAST (FILTER (\m. ~(m = []) /\ HD m =
                        tls_msg_client_hello) (ms:(byte list)list))) - 4`]
                     S2N_RRS_BLK_REGION) THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The state of handshake.io.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RRS_HS_XFER = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (live:H->(int64#num)list) (h:H) regions (W:(int64#num)list)
    (hb:byte list) (s:armstate) (s':armstate).
     s2n_rkz_zf pc ka kl io iol conn L W /\
     s2n_rkz_agr W regions live h s s' /\
     s2n_rkz_zok pc ka kl io iol conn L regions live h /\
     val(read (memory :> bytes32 (word_add conn (word 1896))) s) <=
     val(read (memory :> bytes32 (word_add conn (word 1900))) s) /\
     val(read (memory :> bytes32 (word_add conn (word 1900))) s) <=
     val(read (memory :> bytes32 (word_add conn (word 1880))) s) /\
     (read (memory :> bytes64 (word_add conn (word 1872))) s = word 0
      ==> read (memory :> bytes32 (word_add conn (word 1880))) s = word 0) /\
     s2n_rkz_blk_ok conn L
       (read (memory :> bytes64 (word_add conn (word 1872))) s)
       (val(read (memory :> bytes32 (word_add conn (word 1880))) s)) /\
     s2n_srv_hs_in conn hb s
     ==> s2n_srv_hs_in conn hb s'`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`conn:int64`; `hb:byte list`; `s:armstate`; `s':armstate`]
               S2N_AGREE_HS_IN) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[s2n_fpl_hs_in; LET_DEF; LET_END_DEF; S2N_AGREE_CONS;
                S2N_AGREE_NIL] THEN
    REPEAT CONJ_TAC THENL
     [rrs_zagr `word_add (conn:int64) (word 1872)` `8`;
      rrs_zagr `word_add (conn:int64) (word 1896)` `4`;
      rrs_zagr `word_add (conn:int64) (word 1900)` `4`;
      rrs_zagr `word_add (conn:int64) (word 1904)` `4`;
      MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                    `conn:int64`; `L:(int64#num)list`;
                      `live:H->(int64#num)list`;
                    `h:H`; `regions:(int64#num)list`; `W:(int64#num)list`;
                    `s:armstate`; `s':armstate`;
                    `word_add (read (memory :> bytes64 (word_add (conn:int64)
                      (word 1872))) (s:armstate)) (word (val(read (memory :>
                      bytes32 (word_add conn (word 1896))) s)))`;
                    `val(read (memory :> bytes32 (word_add (conn:int64) (word
                      1900))) (s:armstate)) - val(read (memory :> bytes32
                      (word_add conn (word 1896))) s)`]
                   S2N_RRS_AGREE_ZONE) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`;
                        `iol:num`; `conn:int64`; `L:(int64#num)list`;
                        `read (memory :> bytes64 (word_add (conn:int64) (word
                          1872))) (s:armstate)`;
                        `val(read (memory :> bytes32 (word_add (conn:int64)
                          (word 1880))) (s:armstate))`;
                        `val(read (memory :> bytes32 (word_add (conn:int64)
                          (word 1896))) (s:armstate))`;
                        `val(read (memory :> bytes32 (word_add (conn:int64)
                          (word 1900))) (s:armstate))`]
                       S2N_RKZ_ZC_RANGE) THEN
          ASM_REWRITE_TAC[S2N_RD32_LT; VAL_EQ_0]];
        DISCH_THEN ACCEPT_TAC]];
    DISCH_THEN(fun th -> ACCEPT_TAC(EQ_MP (SYM th) (ASSUME `s2n_srv_hs_in
      (conn:int64) (hb:byte list) (s:armstate)`)))]);;

(* ------------------------------------------------------------------------- *)
(* The part of heap_k that reads the state: agreement and zone.              *)
(* ------------------------------------------------------------------------- *)

let s2n_rrs_fpl_hk34 = new_definition
 `s2n_rrs_fpl_hk34 (cfg:tls_cfg) (conn:int64) (s:armstate) :
    (int64#num)list =
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s in
    APPEND (s2n_fpl_map conn s)
     (APPEND (s2n_fp_default_certs config)
      (APPEND (s2n_fp_default_pkeys config s)
              (s2n_fp_certs (s2n_default_certs config s)
                            (tls_cfg_certs cfg) s)))`;;

let S2N_RRS_HK34_AGREE = prove
 (`!cfg (conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate)
    (s':armstate).
     s2n_agree (s2n_rrs_fpl_hk34 cfg conn s) s s'
     ==> (s2n_rrs_hk34 cfg conn live h s' <=> s2n_rrs_hk34 cfg conn live h s)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC
   `read (memory :> bytes64
      (word_add (read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) (s:armstate))
                (word s2n_config__domain_name_to_cert_map))) s = word 0` THEN
  DISCH_TAC THEN
  UNDISCH_TAC `s2n_agree (s2n_rrs_fpl_hk34 cfg (conn:int64) (s:armstate)) s s'`
    THEN
  S2N_AGREE_BODY_TAC
   [s2n_rrs_fpl_hk34; s2n_fpl_map; s2n_fpl_map_c; s2n_fpl_map_f]
   [s2n_rrs_hk34; ALL]
   [S2N_AGREE_DEFAULT_CERTS; S2N_FP_CERTS_AGREE; S2N_FP_MAP_ONLY_EQ;
    S2N_HEAP_PKEYS_AGREE_N]);;

let S2N_RRS_CERTS_REL_LEN = prove
 (`!pkv ka kl schemes (l:(num#int64)list) (cs:tls_cert list) (s:armstate).
     s2n_certs_rel pkv ka kl schemes l cs s ==> LENGTH l = LENGTH cs`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  LIST_INDUCT_TAC THEN
  X_GEN_TAC `cs:tls_cert list` THEN X_GEN_TAC `s:armstate` THEN
  STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THEN
  REWRITE_TAC[s2n_certs_rel; LENGTH] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT2 th)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_cert list`; `s:armstate`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_RRS_PKEYS_IN_CERTS = prove
 (`!(l:(num#int64)list) (cs:tls_cert list) (s:armstate).
     LENGTH l = LENGTH cs
     ==> ALL (\r. MEM r (s2n_fp_certs l cs s))
             (MAP (\p. (word_add (SND p)
                         (word s2n_cert_chain_and_key__private_key),8)) l)`,
  LIST_INDUCT_TAC THEN
  X_GEN_TAC `cs:tls_cert list` THEN X_GEN_TAC `s:armstate` THEN
  STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THEN
  REWRITE_TAC[LENGTH; MAP; ALL; s2n_fp_certs; NOT_SUC; SUC_INJ] THEN
  DISCH_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[MEM_APPEND; s2n_fp_cert; LET_DEF; LET_END_DEF; MEM; PAIR_EQ];
    FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_cert list`; `s:armstate`]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `r:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[MEM_APPEND]]);;

let rrs_has_head (n:string) (th:thm) : bool =
  try fst(dest_const(fst(strip_comb(concl th)))) = n with Failure _ -> false;;

let S2N_RRS_ZC_FPL_HK34 = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms pkv
    (s:armstate).
     s2n_rkz_pkg pc ka kl io iol cfg ms conn L s /\
     s2n_cfg_rel pkv ka kl conn cfg s
     ==> s2n_rkz_zc pc ka kl io iol conn L (s2n_rrs_fpl_hk34 cfg conn s)`,

  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC S2N_RKZ_ZC_SUBLIST THEN
  EXISTS_TAC `APPEND (s2n_fpl_map (conn:int64) (s:armstate)) (s2n_fp_cfg_rel
    cfg conn s)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[S2N_RKZ_ZC_APPEND] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                    `conn:int64`; `L:(int64#num)list`; `cfg:tls_cfg`;
                    `ms:(byte list)list`; `s:armstate`] S2N_RKZ_ZC_FPL_MAP)
                      THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th ->
        if rrs_has_head "s2n_rkz_pkg" th
        then ACCEPT_TAC(find (fun c -> concl c = `s2n_rkz_zc pc ka kl io iol
          conn (L:(int64#num)list) (s2n_fp_cfg_rel cfg (conn:int64)
          (s:armstate))`)
                             (S2N_RKZ_PKG_FACTS th))
        else NO_TAC)];
    ALL_TAC] THEN

  (* facts: default slots, certs and pkeys are in the read set of cfg_rel *)
  SUBGOAL_THEN `ALL (\r. MEM r (s2n_fp_cfg_rel cfg (conn:int64) (s:armstate)))
      (s2n_fp_default_certs (read (memory :> bytes64 (word_add conn (word
        s2n_connection__config))) s))` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_fp_cfg_rel; LET_DEF; LET_END_DEF; GSYM ALL_MEM; MEM_APPEND]
     THEN
    MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\r. MEM r (s2n_fp_cfg_rel cfg (conn:int64) (s:armstate)))
      (s2n_fp_certs (s2n_default_certs (read (memory :> bytes64 (word_add conn
        (word s2n_connection__config))) s) s) (tls_cfg_certs cfg) s)`
        ASSUME_TAC THENL
   [REWRITE_TAC[S2N_FP_CERTS_IN_CFG_REL]; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (s2n_default_certs (read (memory :> bytes64 (word_add
    (conn:int64) (word s2n_connection__config))) (s:armstate)) s) = LENGTH
    (tls_cfg_certs cfg)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if rrs_has_head "s2n_cfg_rel" th
      then MP_TAC(find (fun c -> rrs_has_head "s2n_certs_rel" c)
                   (CONJUNCTS (REWRITE_RULE[s2n_cfg_rel; LET_DEF; LET_END_DEF]
                     th)))
      else NO_TAC) THEN
    MATCH_ACCEPT_TAC S2N_RRS_CERTS_REL_LEN; ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\r. MEM r (s2n_fp_cfg_rel cfg (conn:int64) (s:armstate)))
      (s2n_fp_default_pkeys (read (memory :> bytes64 (word_add conn (word
        s2n_connection__config))) s) s)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_fp_default_pkeys] THEN
    MP_TAC(SPECL [`s2n_default_certs (read (memory :> bytes64 (word_add
      (conn:int64) (word s2n_connection__config))) (s:armstate)) s`;
                  `tls_cfg_certs cfg`; `s:armstate`] S2N_RRS_PKEYS_IN_CERTS)
                    THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o
      check (fun th -> rrs_has_head "ALL" th && can (find_term (fun t -> t =
        `s2n_fp_certs`)) (concl th))) THEN
    MESON_TAC[]; ALL_TAC] THEN

  REWRITE_TAC[s2n_rrs_fpl_hk34; LET_DEF; LET_END_DEF; ALL_APPEND] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM; MEM_APPEND] THEN MESON_TAC[];
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if rrs_has_head "ALL" th
    then (MP_TAC th THEN
          MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
          X_GEN_TAC `r:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
          BETA_TAC THEN REWRITE_TAC[MEM_APPEND] THEN ASM_REWRITE_TAC[] THEN
          NO_TAC)
    else NO_TAC));;

let S2N_RRS_ZC_FPL_ROOTS = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_rkz_pkg pc ka kl io iol cfg ms conn L s /\
     s2n_rkz_pkgc conn L s
     ==> s2n_rkz_zc pc ka kl io iol conn L (s2n_fpl_roots conn s)`,
  REPEAT GEN_TAC THEN S2N_RKZ_HEAP_TAC [s2n_fpl_roots]);;

let S2N_RRS_HK34_XFER = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (live:H->(int64#num)list) (h:H) (h':H) cfg ms pkv regions
    (W:(int64#num)list) (s:armstate) (s':armstate).
     s2n_rkz_zf pc ka kl io iol conn L W /\
     s2n_rkz_agr W regions live h s s' /\
     s2n_rkz_zok pc ka kl io iol conn L regions live h /\
     s2n_rkz_pkg pc ka kl io iol cfg ms conn L s /\
     s2n_cfg_rel pkv ka kl conn cfg s /\
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     s2n_rrs_hk34 cfg conn live h s
     ==> s2n_rrs_hk34 cfg conn live h' s'`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MATCH_MP_TAC S2N_RRS_MONO_HK34 THEN EXISTS_TAC `h:H` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`cfg:tls_cfg`; `conn:int64`; `live:H->(int64#num)list`;
                `h:H`; `s:armstate`; `s':armstate`] S2N_RRS_HK34_AGREE) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `conn:int64`; `L:(int64#num)list`;
                  `live:H->(int64#num)list`; `h:H`;
                  `regions:(int64#num)list`; `W:(int64#num)list`;
                  `s2n_rrs_fpl_hk34 cfg (conn:int64) (s:armstate)`;
                  `s:armstate`; `s':armstate`] S2N_RKZ_ZC_AGREE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                      `conn:int64`; `L:(int64#num)list`; `cfg:tls_cfg`;
                      `ms:(byte list)list`; `pkv:num->int64->num option`;
                      `s:armstate`] S2N_RRS_ZC_FPL_HK34) THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    DISCH_THEN(fun th -> ACCEPT_TAC(EQ_MP (SYM th)
      (ASSUME `s2n_rrs_hk34 cfg (conn:int64) (live:H->(int64#num)list) (h:H)
        (s:armstate)`)))]);;

(* ------------------------------------------------------------------------- *)
(* The owned blocks and the replacement of the block of buffer_in.           *)
(* ------------------------------------------------------------------------- *)

let S2N_RRS_EX_MONO = prove
 (`!(P:A->bool) (l:A list) (l':A list).
     EX P l /\ (!b. MEM b l ==> MEM b l') ==> EX P l'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN MESON_TAC[]);;

let S2N_RRS_NOV_EMPTY = prove
 (`!(a:int64#num) (y:int64#num). SND a = 0 ==> nonoverlapping y a`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SND] THEN DISCH_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN ASM_REWRITE_TAC[]);;

let S2N_RRS_HK_ASSEMBLE = prove
 (`!(live:H->(int64#num)list) (h:H) (h':H) (known:(int64#num)list)
    (pre:(int64#num)list) (x:int64#num) (y:int64#num) post
    (fgn:(int64#num)list) (config:int64).
     SND x = 0 /\
     (SND y = 0 \/ MEM y (live h')) /\
     ALL (nonoverlapping y) (live h) /\
     MEM (config,552) (live h) /\
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     ALL (\b. SND b = 0 \/ MEM b (live h)) (APPEND pre (CONS x post)) /\
     PAIRWISE nonoverlapping (APPEND pre (CONS x post)) /\
     ALL (\r. EX (contained r) known \/
              (EX (contained r) (live h) /\
               ALL (nonoverlapping r) (APPEND pre (CONS x post)))) fgn /\
     ALL (\r. SND r = 0 \/ nonoverlapping r (config,552))
         (APPEND pre (CONS x post))
     ==> ALL (\b. SND b = 0 \/ MEM b (live h')) (APPEND pre (CONS y post)) /\
         PAIRWISE nonoverlapping (APPEND pre (CONS y post)) /\
         ALL (\r. EX (contained r) known \/
                  (EX (contained r) (live h') /\
                   ALL (nonoverlapping r) (APPEND pre (CONS y post)))) fgn /\
         ALL (\r. SND r = 0 \/ nonoverlapping r (config,552))
             (APPEND pre (CONS y post))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  (* y is apart from the old live blocks and from the empty regions *)
  SUBGOAL_THEN `!b:int64#num. MEM b (live (h:H):(int64#num)list) ==>
    nonoverlapping y b` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL (nonoverlapping (y:int64#num)) ((live:H->(int64#num)list)
     (h:H))` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* the blocks are live *)
    MATCH_MP_TAC S2N_RRS_ALL_REPL THEN EXISTS_TAC `x:int64#num` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ALL (\b. SND b = 0 \/ MEM b ((live:H->(int64#num)list) (h:H)))
      (APPEND pre (CONS (x:int64#num) post))` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `b:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
    BETA_TAC THEN ASM_MESON_TAC[];
    (* pairwise apart *)
    MATCH_MP_TAC S2N_RRS_PW_REPL THEN EXISTS_TAC `x:int64#num` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\b:int64#num. SND b = 0 \/ MEM b ((live:H->(int64#num)list)
      (h:H))`;
                  `pre:(int64#num)list`; `x:int64#num`; `post:(int64#num)list`]
                 S2N_RRS_ALL_DROP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `b:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
    BETA_TAC THEN ASM_MESON_TAC[S2N_RRS_NOV_EMPTY];
    (* the foreign regions *)
    UNDISCH_TAC `ALL (\r. EX (contained r) known \/
              (EX (contained r) ((live:H->(int64#num)list) (h:H)) /\
               ALL (nonoverlapping r) (APPEND pre (CONS (x:int64#num) post))))
                 (fgn:(int64#num)list)` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `r:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
    BETA_TAC THEN FIRST_X_ASSUM(DISJ_CASES_THEN2 (fun th -> DISJ1_TAC THEN
      ACCEPT_TAC th) STRIP_ASSUME_TAC) THEN
    DISJ2_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_RRS_EX_MONO THEN EXISTS_TAC `(live:H->(int64#num)list)
       (h:H)` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC S2N_RRS_ALL_REPL THEN EXISTS_TAC `x:int64#num` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `EX (contained (r:int64#num)) ((live:H->(int64#num)list)
        (h:H))` THEN
      REWRITE_TAC[GSYM EX_MEM] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:int64#num` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `b:int64#num` THEN
      ASM_MESON_TAC[S2N_RRS_NOV_SYM]];
    (* the configuration block *)
    MATCH_MP_TAC S2N_RRS_ALL_REPL THEN EXISTS_TAC `x:int64#num` THEN
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN ASM_MESON_TAC[]]);;

let rrs_own_conv =
  REWRITE_CONV[s2n_owned; LET_DEF; LET_END_DEF; s2n_fp_blk] THENC
  DEPTH_CONV NUM_ADD_CONV;;
let rrs_own_s = rand(concl(rrs_own_conv `s2n_owned (conn:int64)
  (s:armstate)`));;
let rrs_own_elems = dest_list rrs_own_s;;
let (rrs_own_pre_l, rrs_own_rest_l) = chop_list 6 rrs_own_elems;;
let rrs_own_pre = mk_list(rrs_own_pre_l, `:int64#num`)
and rrs_own_post = mk_list(tl rrs_own_rest_l, `:int64#num`);;

(* the equation s' = s of a field of the connection that the read keeps: *)
(* in the zone, or inside the stuffer in (kept)                          *)

let rrs_kx_bits_lemma = function
    8 -> S2N_RRS_B8 | 16 -> S2N_RRS_B16 | 32 -> S2N_RRS_B32 | _ ->
      S2N_RRS_B64;;

let rrs_kx_zone_field (asl:(string*thm) list) (off:int) (bits:int) : thm =
  let a = mk_comb(mk_comb(`word_add:int64->int64->int64`,`conn:int64`),
                  mk_comb(`word:num->int64`,mk_small_numeral off)) in
  rrs_pq_prove asl
    (mk_eq(rrs_bh_typed_read bits off "s'",rrs_bh_typed_read bits off "s"))
    (REWRITE_TAC[rrs_kx_bits_lemma bits] THEN AP_TERM_TAC THEN
     rrs_zagr a (mk_small_numeral (bits / 8)));;

let rrs_kx_kept_field (asl:(string*thm) list) (off:int) (bits:int) : thm =
  let k = mk_small_numeral off and m = mk_small_numeral (bits / 8) in
  let kept = snd(find (fun (_,th) -> concl th =
    `read (memory :> bytes(word_add (conn:int64) (word 1712),40)) (s':armstate)
      =
     read (memory :> bytes(word_add conn (word 1712),40)) (s:armstate)`) asl)
       in
  let sub = SPECL [`conn:int64`; `1712`; `40`; k; m; `s:armstate`;
                   `s':armstate`] S2N_AGR_CONN_SUB in
  let arith =
    EQT_ELIM(NUM_REDUCE_CONV(fst(dest_conj(snd(dest_conj(fst(dest_imp(concl
    sub)))))))) in
  ignore arith;
  rrs_pq_prove asl
    (mk_eq(rrs_bh_typed_read bits off "s'",rrs_bh_typed_read bits off "s"))
    (REWRITE_TAC[rrs_kx_bits_lemma bits] THEN AP_TERM_TAC THEN
     MP_TAC sub THEN ANTS_TAC THENL
      [CONJ_TAC THENL [ACCEPT_TAC kept; CONV_TAC NUM_REDUCE_CONV];
       DISCH_THEN(fun th ->
         REWRITE_TAC[REWRITE_RULE[S2N_WORD_ADD_NEST] th])]);;

let rrs_own_new_stmt = `!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (live:H->(int64#num)list) (h:H) regions (W:(int64#num)list)
    (s:armstate) (s':armstate) (nd:int64).
     s2n_rkz_zf pc ka kl io iol conn L W /\
     s2n_rkz_agr W regions live h s s' /\
     s2n_rkz_zok pc ka kl io iol conn L regions live h /\
     read (memory :> bytes(word_add conn (word 1712),40)) s' =
     read (memory :> bytes(word_add conn (word 1712),40)) s /\
     read (memory :> bytes8 (word_add conn (word 1708))) s' =
     read (memory :> bytes8 (word_add conn (word 1708))) s /\
     bit 0 (read (memory :> bytes8 (word_add conn (word 1708))) s) /\
     read (memory :> bytes64 (word_add conn (word 1672))) s = word 0 /\
     read (memory :> bytes64 (word_add conn (word 1672))) s' = nd /\
     ~(nd = word 0) /\
     read (memory :> bytes32 (word_add conn (word 1680))) s' = word 16384
     ==> ?pre post. s2n_owned conn s = APPEND pre (CONS (word 0:int64,0) post)
       /\
                    s2n_owned conn s' = APPEND pre (CONS (nd,16384) post)`;;
let rrs_own_new_tac =
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  (fun (asl,w) ->
     let zone = [1608,64; 1912,64; 168,64; 176,64; 1632,64; 1640,32; 1668,8;
                 1752,64; 1760,32; 1788,8; 1816,64; 1824,32; 1852,8;
                 1872,64; 1880,32; 2752,64; 2760,32]
     and kept = [1712,64; 1720,32; 1748,8] in
     let fes = map (fun (off,b) -> rrs_kx_zone_field asl off b) zone @
               map (fun (off,b) -> rrs_kx_kept_field asl off b) kept in
     (EXISTS_TAC rrs_own_pre THEN EXISTS_TAC rrs_own_post THEN
      CONJ_TAC THENL
       [CONV_TAC(LAND_CONV rrs_own_conv) THEN
        ASM_REWRITE_TAC[APPEND; COND_ID];
        CONV_TAC(LAND_CONV rrs_own_conv) THEN
        ASM_REWRITE_TAC([APPEND; rrs_val16384] @ fes)]) (asl,w));;

let S2N_RRS_OWNED_NEW = prove(rrs_own_new_stmt, rrs_own_new_tac);;

let rrs_own_same_stmt = `!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (live:H->(int64#num)list) (h:H) regions (W:(int64#num)list)
    (s:armstate) (s':armstate).
     s2n_rkz_zf pc ka kl io iol conn L W /\
     s2n_rkz_agr W regions live h s s' /\
     s2n_rkz_zok pc ka kl io iol conn L regions live h /\
     read (memory :> bytes(word_add conn (word 1712),40)) s' =
     read (memory :> bytes(word_add conn (word 1712),40)) s /\
     read (memory :> bytes8 (word_add conn (word 1708))) s' =
     read (memory :> bytes8 (word_add conn (word 1708))) s /\
     read (memory :> bytes64 (word_add conn (word 1672))) s' =
     read (memory :> bytes64 (word_add conn (word 1672))) s /\
     read (memory :> bytes32 (word_add conn (word 1680))) s' =
     read (memory :> bytes32 (word_add conn (word 1680))) s
     ==> s2n_owned conn s' = s2n_owned conn s`;;
let rrs_own_same_tac =
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  (fun (asl,w) ->
     let zone = [1608,64; 1912,64; 168,64; 176,64; 1632,64; 1640,32; 1668,8;
                 1752,64; 1760,32; 1788,8; 1816,64; 1824,32; 1852,8;
                 1872,64; 1880,32; 2752,64; 2760,32]
     and kept = [1712,64; 1720,32; 1748,8] in
     let fes = map (fun (off,b) -> rrs_kx_zone_field asl off b) zone @
               map (fun (off,b) -> rrs_kx_kept_field asl off b) kept in
     (CONV_TAC(BINOP_CONV rrs_own_conv) THEN
      ASM_REWRITE_TAC fes) (asl,w));;
let S2N_RRS_OWNED_SAME = prove(rrs_own_same_stmt, rrs_own_same_tac);;

(* agreement of the list r from its classification (a tactic for it) *)
let rrs_zc_agree (r:term) (zc_tac:tactic) : tactic =
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `L:(int64#num)list`;
                `live:H->(int64#num)list`; `h:H`; `regions:(int64#num)list`;
                `W:(int64#num)list`; r; `s:armstate`; `s':armstate`]
               S2N_RKZ_ZC_AGREE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; zc_tac;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC];;

let rrs_hka_stmt = `!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (live:H->(int64#num)list) (h:H) (h':H) cfg ms pkv regions
    (W:(int64#num)list) (s:armstate) (s':armstate) (nd:int64) (hd:int64)
    (hs:num).
     L = FILTER (\b. ~(b = (hd,hs))) (live h) /\
     s2n_rkz_zf pc ka kl io iol conn L W /\
     s2n_rkz_agr W regions live h s s' /\
     s2n_rkz_zok pc ka kl io iol conn L regions live h /\
     s2n_rkz_pkg pc ka kl io iol cfg ms conn L s /\
     s2n_rkz_pkgc conn L s /\
     s2n_cfg_rel pkv ka kl conn cfg s /\
     s2n_int_heap pc cfg conn live h ms s /\
     read (memory :> bytes64 (word_add conn (word 1672))) s = hd /\
     val(read (memory :> bytes32 (word_add conn (word 1680))) s) = hs /\
     (hd = word 0 ==> hs = 0) /\
     hd = word 0 /\
     s2n_mp_heap_k pc cfg conn live h ms s /\
     read (memory :> bytes(word_add conn (word 1712),40)) s' =
     read (memory :> bytes(word_add conn (word 1712),40)) s /\
     read (memory :> bytes8 (word_add conn (word 1708))) s' =
     read (memory :> bytes8 (word_add conn (word 1708))) s /\
     bit 0 (read (memory :> bytes8 (word_add conn (word 1708))) s) /\
     read (memory :> bytes64 (word_add conn (word 1672))) s' = nd /\
     ~(nd = word 0) /\
     read (memory :> bytes32 (word_add conn (word 1680))) s' = word 16384 /\
     MEM (nd,16384) (live h') /\
     ALL (\q. ~(FST q = nd) /\ nonoverlapping (nd,16384) q) (live h) /\
     (!b. MEM b (live h) ==> MEM b (live h'))
     ==> s2n_mp_heap_k pc cfg conn live h' ms s'`;;
let rrs_hka_zcforeign =
  FIRST_X_ASSUM(fun eq ->
    if concl eq = `L:(int64#num)list = FILTER (\b. ~(b = (hd:int64,hs:num)))
      ((live:H->(int64#num)list) (h:H))` then
      REWRITE_TAC[eq] THEN
      MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                    `conn:int64`; `live:H->(int64#num)list`; `h:H`;
                    `cfg:tls_cfg`; `ms:(byte list)list`; `hd:int64`;
                    `hs:num`; `s:armstate`] S2N_RKZ_ZC_FOREIGN) THEN
      ASM_REWRITE_TAC[]
    else NO_TAC);;
let rrs_hka_tac1 =
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `s2n_agree (s2n_fpl_roots (conn:int64) (s:armstate)) s
    (s':armstate)` ASSUME_TAC THENL
   [rrs_zc_agree `s2n_fpl_roots (conn:int64) (s:armstate)`
      (MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                     `conn:int64`; `L:(int64#num)list`; `cfg:tls_cfg`;
                     `ms:(byte list)list`; `s:armstate`] S2N_RRS_ZC_FPL_ROOTS)
                       THEN
       ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_agree (s2n_fp_foreign cfg (conn:int64) ms (s:armstate)) s
    (s':armstate)` ASSUME_TAC THENL
   [rrs_zc_agree `s2n_fp_foreign cfg (conn:int64) ms (s:armstate)`
     rrs_hka_zcforeign;
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_fp_foreign cfg (conn:int64) ms (s':armstate) =
    s2n_fp_foreign cfg conn ms (s:armstate)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:armstate`; `s':armstate`; `cfg:tls_cfg`; `conn:int64`;
                  `ms:(byte list)list`] S2N_FP_FOREIGN_EQ) THEN
    ASM_REWRITE_TAC[]; ALL_TAC];;

let rrs_hka_tac2 =
  (* the invariant at s, split *)
  FIRST_X_ASSUM(fun th ->
    if concl th = `s2n_mp_heap_k pc cfg (conn:int64) (live:H->(int64#num)list)
      (h:H) ms (s:armstate)`
    then MP_TAC(REWRITE_RULE[S2N_RRS_HEAPK_SPLIT] th) THEN
         DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)
    else NO_TAC) THEN
  (* the configuration pointer and the part hk34 *)
  (fun (asl,w) ->
     let cfg_eq = rrs_kx_zone_field asl 8 64 in
     (MP_TAC cfg_eq THEN DISCH_TAC) (asl,w)) THEN
  SUBGOAL_THEN `s2n_rrs_hk34 cfg (conn:int64) (live:H->(int64#num)list) (h':H)
    (s':armstate)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `conn:int64`; `L:(int64#num)list`;
                  `live:H->(int64#num)list`; `h:H`; `h':H`; `cfg:tls_cfg`;
                  `ms:(byte list)list`; `pkv:num->int64->num option`;
                  `regions:(int64#num)list`; `W:(int64#num)list`;
                  `s:armstate`; `s':armstate`] S2N_RRS_HK34_XFER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

let rrs_hka_tac3 =
  (* the owned lists *)
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `L:(int64#num)list`;
                `live:H->(int64#num)list`; `h:H`; `regions:(int64#num)list`;
                `W:(int64#num)list`; `s:armstate`; `s':armstate`; `nd:int64`]
               S2N_RRS_OWNED_NEW) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           FIRST_X_ASSUM(fun th -> if concl th = `hd:int64 = word 0` then
             (SUBST_ALL_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC) else
               NO_TAC)];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pre:(int64#num)list`
    (X_CHOOSE_THEN `post:(int64#num)list` STRIP_ASSUME_TAC));;

let rrs_hka_tac4 =
  (* the old owned list in the facts at s *)
  FIRST_X_ASSUM(fun th ->
    if concl th = `s2n_owned (conn:int64) (s:armstate) = APPEND pre (CONS (word
      0:int64,0) post)`
    then RULE_ASSUM_TAC(REWRITE_RULE[th]) else NO_TAC) THEN
  REWRITE_TAC[S2N_RRS_HEAPK_SPLIT] THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `s2n_owned (conn:int64) (s':armstate) = APPEND pre (CONS
      (nd:int64,16384) post)`
    then REWRITE_TAC[th] else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`live:H->(int64#num)list`; `h:H`; `h':H`;
     `[word 0:int64,4096; word pc,846976; word (pc + 1016080),205832]`;
     `pre:(int64#num)list`; `(word 0:int64,0)`; `(nd:int64,16384)`;
     `post:(int64#num)list`;
     `s2n_fp_foreign cfg (conn:int64) ms (s:armstate)`;
     `read (memory :> bytes64 (word_add (conn:int64) (word 8))) (s:armstate)`]
     S2N_RRS_HK_ASSEMBLE) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF]) THEN
    REWRITE_TAC[SND] THEN
    REPEAT CONJ_TAC THENL
     [DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `ALL (\q. ~(FST q = nd) /\ nonoverlapping (nd:int64,16384) q)
        ((live:H->(int64#num)list) (h:H))` THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
      X_GEN_TAC `q:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th ->
        if concl th = `s2n_rrs_hk34 cfg (conn:int64) (live:H->(int64#num)list)
          (h:H) (s:armstate)`
        then ACCEPT_TAC(CONJUNCT1(CONJUNCT1(REWRITE_RULE[s2n_rrs_hk34; LET_DEF;
          LET_END_DEF] th)))
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(fun th -> REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ACCEPT_TAC
      th)];;

let S2N_RRS_HEAPK_A = prove(rrs_hka_stmt,
  rrs_hka_tac1 THEN rrs_hka_tac2 THEN rrs_hka_tac3 THEN rrs_hka_tac4);;

let S2N_RRS_HK_ASSEMBLE_B = prove
 (`!(live:H->(int64#num)list) (h:H) (h':H) (known:(int64#num)list)
    (own:(int64#num)list) (fgn:(int64#num)list) (config:int64).
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     ALL (\b. SND b = 0 \/ MEM b (live h)) own /\
     PAIRWISE nonoverlapping own /\
     ALL (\r. EX (contained r) known \/
              (EX (contained r) (live h) /\ ALL (nonoverlapping r) own)) fgn /\
     ALL (\r. SND r = 0 \/ nonoverlapping r (config,552)) own
     ==> ALL (\b. SND b = 0 \/ MEM b (live h')) own /\
         PAIRWISE nonoverlapping own /\
         ALL (\r. EX (contained r) known \/
                  (EX (contained r) (live h') /\ ALL (nonoverlapping r) own))
             fgn /\
         ALL (\r. SND r = 0 \/ nonoverlapping r (config,552)) own`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `ALL (\b. SND b = 0 \/ MEM b ((live:H->(int64#num)list) (h:H)))
     (own:(int64#num)list)` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `b:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
    BETA_TAC THEN ASM_MESON_TAC[];
    UNDISCH_TAC `ALL (\r. EX (contained r) known \/
              (EX (contained r) ((live:H->(int64#num)list) (h:H)) /\
               ALL (nonoverlapping r) (own:(int64#num)list)))
                 (fgn:(int64#num)list)` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `r:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
    BETA_TAC THEN FIRST_X_ASSUM(DISJ_CASES_THEN2 (fun th -> DISJ1_TAC THEN
      ACCEPT_TAC th) STRIP_ASSUME_TAC) THEN
    DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_RRS_EX_MONO THEN EXISTS_TAC `(live:H->(int64#num)list)
      (h:H)` THEN
    ASM_REWRITE_TAC[]]);;

let rrs_hkb_stmt = `!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (live:H->(int64#num)list) (h:H) (h':H) cfg ms pkv regions
    (W:(int64#num)list) (s:armstate) (s':armstate) (hd:int64) (hs:num).
     L = FILTER (\b. ~(b = (hd,hs))) (live h) /\
     s2n_rkz_zf pc ka kl io iol conn L W /\
     s2n_rkz_agr W regions live h s s' /\
     s2n_rkz_zok pc ka kl io iol conn L regions live h /\
     s2n_rkz_pkg pc ka kl io iol cfg ms conn L s /\
     s2n_rkz_pkgc conn L s /\
     s2n_cfg_rel pkv ka kl conn cfg s /\
     s2n_int_heap pc cfg conn live h ms s /\
     read (memory :> bytes64 (word_add conn (word 1672))) s = hd /\
     val(read (memory :> bytes32 (word_add conn (word 1680))) s) = hs /\
     (hd = word 0 ==> hs = 0) /\
     s2n_mp_heap_k pc cfg conn live h ms s /\
     read (memory :> bytes(word_add conn (word 1712),40)) s' =
     read (memory :> bytes(word_add conn (word 1712),40)) s /\
     read (memory :> bytes8 (word_add conn (word 1708))) s' =
     read (memory :> bytes8 (word_add conn (word 1708))) s /\
     read (memory :> bytes64 (word_add conn (word 1672))) s' =
     read (memory :> bytes64 (word_add conn (word 1672))) s /\
     read (memory :> bytes32 (word_add conn (word 1680))) s' =
     read (memory :> bytes32 (word_add conn (word 1680))) s /\
     (!b. MEM b (live h) ==> MEM b (live h'))
     ==> s2n_mp_heap_k pc cfg conn live h' ms s'`;;
let rrs_hkb_tac3 =
  SUBGOAL_THEN `s2n_owned (conn:int64) (s':armstate) = s2n_owned conn
    (s:armstate)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `conn:int64`; `L:(int64#num)list`;
                  `live:H->(int64#num)list`; `h:H`; `regions:(int64#num)list`;
                  `W:(int64#num)list`; `s:armstate`; `s':armstate`]
                 S2N_RRS_OWNED_SAME) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[S2N_RRS_HEAPK_SPLIT] THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `s2n_owned (conn:int64) (s':armstate) = s2n_owned conn
      (s:armstate)`
    then REWRITE_TAC[th] else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`live:H->(int64#num)list`; `h:H`; `h':H`;
     `[word 0:int64,4096; word pc,846976; word (pc + 1016080),205832]`;
     `s2n_owned (conn:int64) (s:armstate)`;
     `s2n_fp_foreign cfg (conn:int64) ms (s:armstate)`;
     `read (memory :> bytes64 (word_add (conn:int64) (word 8))) (s:armstate)`]
     S2N_RRS_HK_ASSEMBLE_B) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF]) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[]];;

let S2N_RRS_HEAPK_B = prove(rrs_hkb_stmt,
  rrs_hka_tac1 THEN rrs_hka_tac2 THEN rrs_hkb_tac3);;

let rrs_hio_blk_stmt = `!(conn:int64) (live:H->(int64#num)list) (h:H)
  (hd:int64)
    (hs:num) (s:armstate).
     ALL (\b. SND b = 0 \/ MEM b (live h)) (s2n_owned conn s) /\
     PAIRWISE nonoverlapping (s2n_owned conn s) /\
     bit 0 (read (memory :> bytes8 (word_add conn (word 1708))) s) /\
     read (memory :> bytes64 (word_add conn (word 1672))) s = hd /\
     val(read (memory :> bytes32 (word_add conn (word 1680))) s) = hs /\
     (hd = word 0 ==> hs = 0)
     ==> s2n_rkz_blk_ok conn (FILTER (\b. ~(b = (hd,hs))) (live h))
           (read (memory :> bytes64 (word_add conn (word 1872))) s)
           (val(read (memory :> bytes32 (word_add conn (word 1880))) s))`;;
let rrs_hio_blk_tac =
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(fun th ->
    if rrs_has_head "PAIRWISE" th
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (MATCH_MP S2N_RKZ_PW12
              (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] th)))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if rrs_has_head "ALL" th
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF; ALL] th))
    else NO_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `bit 0 (read (memory :> bytes8 (word_add
    (conn:int64) (word 1708))) (s:armstate))`]) THEN
  SUBGOAL_THEN `s2n_fp_blk (read (memory :> bytes64 (word_add (conn:int64)
    (word 1672))) (s:armstate)) (val (read (memory :> bytes32 (word_add conn
    (word 1680))) s)) = (hd:int64,hs:num)` ASSUME_TAC THENL
   [ASM_CASES_TAC `hd:int64 = word 0` THENL
     [SUBGOAL_THEN `hs:num = 0` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ASM_REWRITE_TAC[s2n_fp_blk]];
      ASM_REWRITE_TAC[s2n_fp_blk]];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `s2n_fp_blk (read (memory :> bytes64
    (word_add (conn:int64) (word 1672))) (s:armstate)) (val (read (memory :>
    bytes32 (word_add conn (word 1680))) s)) = (hd:int64,hs:num)`]) THEN
  MATCH_MP_TAC S2N_RKZ_BLK_OK_OF THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM(fun th -> if concl th = `nonoverlapping (s2n_fp_blk (read
           (memory :> bytes64 (word_add (conn:int64) (word 1872)))
           (s:armstate)) (val (read (memory :> bytes32 (word_add conn (word
           1880))) s))) (hd:int64,hs:num)` then ACCEPT_TAC th else NO_TAC)];;

let S2N_RRS_HIO_BLK = prove(rrs_hio_blk_stmt, rrs_hio_blk_tac);;

let S2N_RRS_IO_XFER = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (live:H->(int64#num)list) (h:H) regions (W:(int64#num)list)
    (g:tls_ghost) (hb:byte list) (s:armstate) (s':armstate).
     tls_g_fl g = [] /\
     s2n_rkz_zf pc ka kl io iol conn L W /\
     s2n_rkz_agr W regions live h s s' /\
     s2n_rkz_zok pc ka kl io iol conn L regions live h /\
     val(read (memory :> bytes32 (word_add conn (word 1896))) s) <=
     val(read (memory :> bytes32 (word_add conn (word 1900))) s) /\
     val(read (memory :> bytes32 (word_add conn (word 1900))) s) <=
     val(read (memory :> bytes32 (word_add conn (word 1880))) s) /\
     (read (memory :> bytes64 (word_add conn (word 1872))) s = word 0
      ==> read (memory :> bytes32 (word_add conn (word 1880))) s = word 0) /\
     s2n_rkz_blk_ok conn L
       (read (memory :> bytes64 (word_add conn (word 1872))) s)
       (val(read (memory :> bytes32 (word_add conn (word 1880))) s)) /\
     s2n_srv_io_state conn (tls_g_fl g) hb s
     ==> s2n_srv_io_state conn (tls_g_fl g) hb s'`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  UNDISCH_TAC `s2n_srv_io_state conn (tls_g_fl g) (hb:byte list) (s:armstate)`
    THEN
  ASM_REWRITE_TAC[s2n_srv_io_state; NOT_CONS_NIL] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `L:(int64#num)list`;
                `live:H->(int64#num)list`; `h:H`; `regions:(int64#num)list`;
                `W:(int64#num)list`; `hb:byte list`; `s:armstate`;
                `s':armstate`] S2N_RRS_HS_XFER) THEN
  ASM_REWRITE_TAC[]);;
