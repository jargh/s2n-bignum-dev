(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The zone of S2N_RIO_KBLIND_X (s2n_rio_kblind_x_spec.ml): the transfer of  *)
(* the parts Kx that read the heap (the stored ClientHello, the heap part    *)
(* of the head invariant, the bytes of handshake.io) to a state that agrees  *)
(* with the state before outside the regions of S2N_RIO_KBLIND_N, in the     *)
(* zone of s2n_rio_kzone_n.ml (the zone of the read without the pieces of    *)
(* the crypto parameters that it writes). The lemmas of the first sections   *)
(* are those of the proof of the same parts for the outcomes that return     *)
(* before the header is complete (s2n_rrs_kx5_lemmas.ml) that do not depend  *)
(* on the zone of F: they are stated for any list L of live blocks of the    *)
(* zone. The agreement of the stored ClientHello is re-proved on its first   *)
(* 833 bytes, the bytes that its view reads (the byte 833 is the version of  *)
(* the first record, which the read writes).                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_x_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_n_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The stored ClientHello: its read set without the bytes after the version  *)
(* of the hello, and the agreement lemma.                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_rkx_fpl_ch = new_definition
 `s2n_rkx_fpl_ch (conn:int64) (ms:(byte list)list) (s:armstate) :
    (int64#num)list =
    let chs = FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms in
    APPEND [word_add conn (word s2n_connection__client_hello),833;
            word_add conn (word s2n_connection__extension_requests_received),
            3]
           (if chs = [] then []
            else [read (memory :> bytes64
                    (word_add conn
                      (word s2n_connection__client_hello__raw_message__data)))
                    s,
                  LENGTH (LAST chs) - 4])`;;

(* ----------------------------------------------------------------------- *)
(* The blobs and the view of the stored struct at the two states.          *)
(* ----------------------------------------------------------------------- *)

(* a blob (the data pointer and the size, 12 bytes) whose data lies inside *)
(* (md,n) when it is not empty: the view of the blob and the containment   *)

let S2N_RKX_AGR_PCH_BLOB = prove
 (`!(b:int64) (md:int64) n (s:armstate) (s':armstate).
     read (memory :> bytes(b,12)) s' = read (memory :> bytes(b,12)) s /\
     read (memory :> bytes(md,n)) s' = read (memory :> bytes(md,n)) s /\
     s2n_pch_blob_in_gcc13_O2 b md n (read memory s)
     ==> s2n_pch_blob_gcc13_O2 b (read memory s') =
         s2n_pch_blob_gcc13_O2 b (read memory s) /\
         (s2n_pch_blob_in_gcc13_O2 b md n (read memory s') <=>
          s2n_pch_blob_in_gcc13_O2 b md n (read memory s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes64 b) (s':armstate) =
                read (memory :> bytes64 b) s` ASSUME_TAC THENL
   [REWRITE_TAC[S2N_RD64] THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`s:armstate`; `s':armstate`; `b:int64`; `0`; `12`; `8`]
                 S2N_AGREE_SUBREG) THEN
    ASM_REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes32 (word_add b (word 8)))
                  (s':armstate) =
                read (memory :> bytes32 (word_add b (word 8))) s`
   ASSUME_TAC THENL
   [REWRITE_TAC[S2N_RD32] THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`s:armstate`; `s':armstate`; `b:int64`; `8`; `12`; `4`]
                 S2N_AGREE_SUBREG) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  UNDISCH_TAC `s2n_pch_blob_in_gcc13_O2 b md n (read memory (s:armstate))` THEN
  REWRITE_TAC[s2n_pch_blob_in_gcc13_O2; s2n_pch_blob_gcc13_O2;
              GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN REWRITE_TAC[PAIR_EQ; S2N_RDLIST] THEN
  ASM_CASES_TAC `read (memory :> bytes32 (word_add b (word 8)))
                   (s:armstate) = word 0` THENL
   [ASM_REWRITE_TAC[VAL_WORD_0; bytelist_of_num];
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC S2N_AGR_CONTAINED THEN
    MAP_EVERY EXISTS_TAC [`md:int64`; `n:num`] THEN ASM_REWRITE_TAC[]]);;

(* the same for a blob at the offset k inside the struct of the hello *)

let S2N_RKX_AGR_PCH_BLOB_IN = prove
 (`!(ch:int64) (md:int64) n k (s:armstate) (s':armstate).
     read (memory :> bytes(ch,833)) s' = read (memory :> bytes(ch,833)) s /\
     read (memory :> bytes(md,n)) s' = read (memory :> bytes(md,n)) s /\
     k + 12 <= 833 /\
     s2n_pch_blob_in_gcc13_O2 (word_add ch (word k)) md n (read memory s)
     ==> s2n_pch_blob_gcc13_O2 (word_add ch (word k)) (read memory s') =
         s2n_pch_blob_gcc13_O2 (word_add ch (word k)) (read memory s) /\
         (s2n_pch_blob_in_gcc13_O2 (word_add ch (word k)) md n
            (read memory s') <=>
          s2n_pch_blob_in_gcc13_O2 (word_add ch (word k)) md n
            (read memory s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`word_add ch (word k):int64`; `md:int64`; `n:num`;
                `s:armstate`; `s':armstate`] S2N_RKX_AGR_PCH_BLOB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`s:armstate`; `s':armstate`; `ch:int64`; `k:num`;
                  `833`; `12`] S2N_AGREE_SUBREG) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

(* a region inside the struct of the hello *)

let S2N_RKX_AGR_STRUCT_SUB = prove
 (`!(ch:int64) k m (s:armstate) (s':armstate).
     read (memory :> bytes(ch,833)) s' = read (memory :> bytes(ch,833)) s /\
     k + m <= 833
     ==> read (memory :> bytes(word_add ch (word k),m)) s' =
         read (memory :> bytes(word_add ch (word k),m)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:armstate`; `s':armstate`; `ch:int64`; `k:num`;
                `833`; `m:num`] S2N_AGREE_SUBREG) THEN
  ASM_REWRITE_TAC[]);;

(* the view of the struct (the version, the random, the blobs and the      *)
(* table of the parsed extensions) and the containment of the blobs in the *)
(* raw message are the same at the two states                              *)

let S2N_RKX_AGR_PCH = prove
 (`!(ch:int64) (md:int64) n (s:armstate) (s':armstate).
     read (memory :> bytes(ch,833)) s' = read (memory :> bytes(ch,833)) s /\
     read (memory :> bytes(md,n)) s' = read (memory :> bytes(md,n)) s /\
     s2n_pch_in_gcc13_O2 ch md n (read memory s)
     ==> s2n_pch_view_gcc13_O2 ch (read memory s') =
         s2n_pch_view_gcc13_O2 ch (read memory s) /\
         s2n_pch_in_gcc13_O2 ch md n (read memory s')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `s2n_pch_in_gcc13_O2 ch md n (read memory (s:armstate))` THEN
  REWRITE_TAC[s2n_pch_in_gcc13_O2] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `s2n_pch_blob_gcc13_O2 (word_add ch (word 784)) (read memory (s':armstate))
      = s2n_pch_blob_gcc13_O2 (word_add ch (word 784)) (read memory s) /\
    (s2n_pch_blob_in_gcc13_O2 (word_add ch (word 784)) md n
       (read memory s') <=>
     s2n_pch_blob_in_gcc13_O2 (word_add ch (word 784)) md n (read memory s))`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`ch:int64`; `md:int64`; `n:num`; `784`; `s:armstate`;
                  `s':armstate`] S2N_RKX_AGR_PCH_BLOB_IN) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_pch_blob_gcc13_O2 (word_add ch (word 760)) (read memory (s':armstate))
      = s2n_pch_blob_gcc13_O2 (word_add ch (word 760)) (read memory s) /\
    (s2n_pch_blob_in_gcc13_O2 (word_add ch (word 760)) md n
       (read memory s') <=>
     s2n_pch_blob_in_gcc13_O2 (word_add ch (word 760)) md n (read memory s))`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`ch:int64`; `md:int64`; `n:num`; `760`; `s:armstate`;
                  `s':armstate`] S2N_RKX_AGR_PCH_BLOB_IN) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_pch_blob_gcc13_O2 (word_add ch (word 808)) (read memory (s':armstate))
      = s2n_pch_blob_gcc13_O2 (word_add ch (word 808)) (read memory s) /\
    (s2n_pch_blob_in_gcc13_O2 (word_add ch (word 808)) md n
       (read memory s') <=>
     s2n_pch_blob_in_gcc13_O2 (word_add ch (word 808)) md n (read memory s))`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`ch:int64`; `md:int64`; `n:num`; `808`; `s:armstate`;
                  `s':armstate`] S2N_RKX_AGR_PCH_BLOB_IN) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k < 21
        ==> s2n_pch_blob_gcc13_O2 (word_add ch (word (56 + 32 * k)))
              (read memory (s':armstate)) =
            s2n_pch_blob_gcc13_O2 (word_add ch (word (56 + 32 * k)))
              (read memory s) /\
            (s2n_pch_blob_in_gcc13_O2 (word_add ch (word (56 + 32 * k))) md n
               (read memory s') <=>
             s2n_pch_blob_in_gcc13_O2 (word_add ch (word (56 + 32 * k))) md n
               (read memory s))`
   ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`ch:int64`; `md:int64`; `n:num`; `56 + 32 * k`;
                  `s:armstate`; `s':armstate`] S2N_RKX_AGR_PCH_BLOB_IN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_ARITH_TAC;
        FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (fun th ->
          try (let (_,b) = dest_forall (concl th) in
               is_imp b && lhand b = `k < 21`) with Failure _ -> false)) THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `read (memory :> bytes8 (word_add ch (word 832)))
                    (s':armstate) =
                  read (memory :> bytes8 (word_add ch (word 832))) s`
      ASSUME_TAC THENL
     [REWRITE_TAC[S2N_RD8] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC S2N_RKX_AGR_STRUCT_SUB THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `read (memory :> bytelist (word_add ch (word 24),32))
                    (s':armstate) =
                  read (memory :> bytelist (word_add ch (word 24),32)) s`
      ASSUME_TAC THENL
     [REWRITE_TAC[S2N_RDLIST] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC S2N_RKX_AGR_STRUCT_SUB THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `!k. k < 21
                      ==> read (memory :> bytes16
                            (word_add ch (word (56 + 24 + 32 * k))))
                            (s':armstate) =
                          read (memory :> bytes16
                            (word_add ch (word (56 + 24 + 32 * k)))) s`
      ASSUME_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      REWRITE_TAC[S2N_RD16] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC S2N_RKX_AGR_STRUCT_SUB THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[s2n_pch_view_gcc13_O2; PAIR_EQ;
                GSYM READ_COMPONENT_COMPOSE] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:num` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> ACCEPT_TAC(CONJUNCT1(MP (SPEC `k:num` th)
                                                  (ASSUME `k < 21`))));
      FIRST_ASSUM(fun th -> ACCEPT_TAC(MP (SPEC `k:num` th)
                                         (ASSUME `k < 21`)))];
    REPEAT CONJ_TAC THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_MESON_TAC[]]);;

(* ----------------------------------------------------------------------- *)
(* THE AGREEMENT LEMMA.                                                    *)
(* ----------------------------------------------------------------------- *)

let S2N_RKX_AGREE_CH = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate)
    (s':armstate).
     s2n_agree (s2n_rkx_fpl_ch conn ms s) s s'
     ==> (s2n_int_ch conn live h ms s ==> s2n_int_ch conn live h ms s')`,
  let defs = [s2n_int_ch; s2n_blob_within] @ S2N_RD_NORM @
             s2n_agr_norm () @ [LET_DEF; LET_END_DEF] in
  let chs_nil = `FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                   (ms:(byte list)list) = []` in
  (* the part at s as assumptions, and the goal at s' expanded *)
  let expand_tac fact =
    FIRST_X_ASSUM(fun th ->
      if s2n_agr_is_head "s2n_int_ch" th then
        MAP_EVERY ASSUME_TAC
          (CONJUNCTS (REWRITE_RULE (fact :: defs) th))
      else NO_TAC) THEN
    REWRITE_TAC (fact :: defs) in
  (* the view and the containment of the stored hello at s' *)
  let pch_tac : tactic =
    fun (asl,w) ->
      let th = snd(find (fun (_,th) ->
                 s2n_agr_is_head "s2n_pch_in_gcc13_O2" th) asl) in
      let args = snd(strip_comb(concl th)) in
      let ch = el 0 args and md = el 1 args and n = el 2 args in
      (MP_TAC(SPECL [ch; md; n; `s:armstate`; `s':armstate`]
                    S2N_RKX_AGR_PCH) THEN
       ANTS_TAC THENL
        [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
         STRIP_TAC]) (asl,w) in
  let setup_tac =
    DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_TAC THEN
    S2N_AGR_EXPAND_TAC [s2n_rkx_fpl_ch] THEN
    RULE_ASSUM_TAC (REWRITE_RULE (S2N_RD_NORM @ s2n_agr_norm () @
                                  [LET_DEF; LET_END_DEF])) in
  REPEAT GEN_TAC THEN ASM_CASES_TAC chs_nil THENL
   [setup_tac THEN expand_tac (ASSUME chs_nil) THEN
    S2N_AGR_CSUB_TAC THEN ASM_REWRITE_TAC[];
    setup_tac THEN expand_tac (ASSUME(mk_neg chs_nil)) THEN
    pch_tac THEN S2N_AGR_CSUB_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The definitions of the part of heap_k that reads the state, and the       *)
(* list lemmas.                                                              *)
(* ------------------------------------------------------------------------- *)

let s2n_rkx_hk34 = new_definition
 `s2n_rkx_hk34 (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list) (h:H)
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

let S2N_RKX_HEAPK_SPLIT = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate).
     s2n_mp_heap_k pc cfg conn live h ms s <=>
     ALL (\b. SND b = 0 \/ MEM b (live h)) (s2n_owned conn s) /\
     PAIRWISE nonoverlapping (s2n_owned conn s) /\
     s2n_rkx_hk34 cfg conn live h s /\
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
  REWRITE_TAC[s2n_mp_heap_k; s2n_rkx_hk34] THEN CONV_TAC TAUT);;

let S2N_RKX_MONO_HK34 = prove
 (`!cfg (conn:int64) (live:H->(int64#num)list) (h:H) (h':H) (s:armstate).
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     s2n_rkx_hk34 cfg conn live h s
     ==> s2n_rkx_hk34 cfg conn live h' s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rkx_hk34; LET_DEF; LET_END_DEF] THEN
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

let S2N_RKX_MONO_CH = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h':H) ms (s:armstate).
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     s2n_int_ch conn live h ms s
     ==> s2n_int_ch conn live h' ms s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_ch; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* the replacement of one element of a list of regions *)

let S2N_RKX_ALL_REPL = prove
 (`!(P:A->bool) pre x y post.
     ALL P (APPEND pre (CONS x post)) /\ P y
     ==> ALL P (APPEND pre (CONS y post))`,
  REWRITE_TAC[ALL_APPEND; ALL] THEN MESON_TAC[]);;

let S2N_RKX_ALL_DROP = prove
 (`!(P:A->bool) pre x post.
     ALL P (APPEND pre (CONS x post)) ==> ALL P (APPEND pre post)`,
  REWRITE_TAC[ALL_APPEND; ALL] THEN MESON_TAC[]);;

let S2N_RKX_NOV_SYM = S2N_NEGW_NONOV_SYM;;

let S2N_RKX_PW_REPL = prove
 (`!(pre:(int64#num)list) (x:int64#num) (y:int64#num) post.
     PAIRWISE nonoverlapping (APPEND pre (CONS x post)) /\
     ALL (nonoverlapping y) (APPEND pre post)
     ==> PAIRWISE nonoverlapping (APPEND pre (CONS y post))`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; PAIRWISE; ALL; ALL_APPEND] THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[S2N_RKX_NOV_SYM];
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:int64#num`; `y:int64#num`;
                                    `post:(int64#num)list`]) THEN
      ASM_REWRITE_TAC[ALL_APPEND]]]);;

(* ------------------------------------------------------------------------- *)
(* Agreement on a region of the zone, joined regions, the block at the       *)
(* first page.                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_RKX_AGREE_ZONE = prove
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

let S2N_RKX_NOV_PAGE0 = prove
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

let S2N_RKX_BLK_REGION = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (live:H->(int64#num)list) (h:H) (d:int64) (n:num).
     n < 2 EXP 32 /\ MEM (d,n) (live h) /\
     ALL (\b. ALL (\x. nonoverlapping x b) (s2n_rkz_known pc ka kl io iol))
         (live h) /\
     s2n_rkz_blk_ok conn L d n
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
    MP_TAC(SPEC `n:num` S2N_RKX_NOV_PAGE0) THEN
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

let rkx_zagr (a:term) (n:term) : tactic =
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `L:(int64#num)list`; `live:H->(int64#num)list`;
                `h:H`; `regions:(int64#num)list`; `W:(int64#num)list`;
                `s:armstate`; `s':armstate`; a; n] S2N_RKX_AGREE_ZONE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN MATCH_MP_TAC S2N_RKZ_ZONE_CONN THEN
      CONV_TAC NUM_REDUCE_CONV];
    DISCH_THEN ACCEPT_TAC];;

(* ------------------------------------------------------------------------- *)
(* The state of handshake.io.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RKX_HS_XFER = prove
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
     [rkx_zagr `word_add (conn:int64) (word 1872)` `8`;
      rkx_zagr `word_add (conn:int64) (word 1896)` `4`;
      rkx_zagr `word_add (conn:int64) (word 1900)` `4`;
      rkx_zagr `word_add (conn:int64) (word 1904)` `4`;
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
                   S2N_RKX_AGREE_ZONE) THEN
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

let s2n_rkx_fpl_hk34 = new_definition
 `s2n_rkx_fpl_hk34 (cfg:tls_cfg) (conn:int64) (s:armstate) :
    (int64#num)list =
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s in
    APPEND (s2n_fpl_map conn s)
     (APPEND (s2n_fp_default_certs config)
      (APPEND (s2n_fp_default_pkeys config s)
              (s2n_fp_certs (s2n_default_certs config s)
                            (tls_cfg_certs cfg) s)))`;;

let S2N_RKX_HK34_AGREE = prove
 (`!cfg (conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate)
    (s':armstate).
     s2n_agree (s2n_rkx_fpl_hk34 cfg conn s) s s'
     ==> (s2n_rkx_hk34 cfg conn live h s' <=> s2n_rkx_hk34 cfg conn live h s)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC
   `read (memory :> bytes64
      (word_add (read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) (s:armstate))
                (word s2n_config__domain_name_to_cert_map))) s = word 0` THEN
  DISCH_TAC THEN
  UNDISCH_TAC `s2n_agree (s2n_rkx_fpl_hk34 cfg (conn:int64) (s:armstate)) s s'`
    THEN
  S2N_AGREE_BODY_TAC
   [s2n_rkx_fpl_hk34; s2n_fpl_map; s2n_fpl_map_c; s2n_fpl_map_f]
   [s2n_rkx_hk34; ALL]
   [S2N_AGREE_DEFAULT_CERTS; S2N_FP_CERTS_AGREE; S2N_FP_MAP_ONLY_EQ;
    S2N_HEAP_PKEYS_AGREE_N]);;

let S2N_RKX_CERTS_REL_LEN = prove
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

let S2N_RKX_PKEYS_IN_CERTS = prove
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

let rkx_has_head (n:string) (th:thm) : bool =
  try fst(dest_const(fst(strip_comb(concl th)))) = n with Failure _ -> false;;

let S2N_RKX_ZC_FPL_HK34 = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms pkv ka2 kl2
    (s:armstate).
     s2n_rkz_pkg pc ka kl io iol cfg ms conn L s /\
     s2n_cfg_rel pkv ka2 kl2 conn cfg s
     ==> s2n_rkz_zc pc ka kl io iol conn L (s2n_rkx_fpl_hk34 cfg conn s)`,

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
        if rkx_has_head "s2n_rkz_pkg" th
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
      if rkx_has_head "s2n_cfg_rel" th
      then MP_TAC(find (fun c -> rkx_has_head "s2n_certs_rel" c)
                   (CONJUNCTS (REWRITE_RULE[s2n_cfg_rel; LET_DEF; LET_END_DEF]
                     th)))
      else NO_TAC) THEN
    MATCH_ACCEPT_TAC S2N_RKX_CERTS_REL_LEN; ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\r. MEM r (s2n_fp_cfg_rel cfg (conn:int64) (s:armstate)))
      (s2n_fp_default_pkeys (read (memory :> bytes64 (word_add conn (word
        s2n_connection__config))) s) s)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_fp_default_pkeys] THEN
    MP_TAC(SPECL [`s2n_default_certs (read (memory :> bytes64 (word_add
      (conn:int64) (word s2n_connection__config))) (s:armstate)) s`;
                  `tls_cfg_certs cfg`; `s:armstate`] S2N_RKX_PKEYS_IN_CERTS)
                    THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o
      check (fun th -> rkx_has_head "ALL" th && can (find_term (fun t -> t =
        `s2n_fp_certs`)) (concl th))) THEN
    MESON_TAC[]; ALL_TAC] THEN

  REWRITE_TAC[s2n_rkx_fpl_hk34; LET_DEF; LET_END_DEF; ALL_APPEND] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM; MEM_APPEND] THEN MESON_TAC[];
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if rkx_has_head "ALL" th
    then (MP_TAC th THEN
          MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
          X_GEN_TAC `r:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
          BETA_TAC THEN REWRITE_TAC[MEM_APPEND] THEN ASM_REWRITE_TAC[] THEN
          NO_TAC)
    else NO_TAC));;

let S2N_RKX_HK34_XFER = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (live:H->(int64#num)list) (h:H) (h':H) cfg ms pkv ka2 kl2 regions
    (W:(int64#num)list) (s:armstate) (s':armstate).
     s2n_rkz_zf pc ka kl io iol conn L W /\
     s2n_rkz_agr W regions live h s s' /\
     s2n_rkz_zok pc ka kl io iol conn L regions live h /\
     s2n_rkz_pkg pc ka kl io iol cfg ms conn L s /\
     s2n_cfg_rel pkv ka2 kl2 conn cfg s /\
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     s2n_rkx_hk34 cfg conn live h s
     ==> s2n_rkx_hk34 cfg conn live h' s'`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MATCH_MP_TAC S2N_RKX_MONO_HK34 THEN EXISTS_TAC `h:H` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`cfg:tls_cfg`; `conn:int64`; `live:H->(int64#num)list`;
                `h:H`; `s:armstate`; `s':armstate`] S2N_RKX_HK34_AGREE) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `conn:int64`; `L:(int64#num)list`;
                  `live:H->(int64#num)list`; `h:H`;
                  `regions:(int64#num)list`; `W:(int64#num)list`;
                  `s2n_rkx_fpl_hk34 cfg (conn:int64) (s:armstate)`;
                  `s:armstate`; `s':armstate`] S2N_RKZ_ZC_AGREE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                      `conn:int64`; `L:(int64#num)list`; `cfg:tls_cfg`;
                      `ms:(byte list)list`; `pkv:num->int64->num option`;
                      `ka2:int64`; `kl2:num`;
                      `s:armstate`] S2N_RKX_ZC_FPL_HK34) THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    DISCH_THEN(fun th -> ACCEPT_TAC(EQ_MP (SYM th)
      (ASSUME `s2n_rkx_hk34 cfg (conn:int64) (live:H->(int64#num)list) (h:H)
        (s:armstate)`)))]);;

(* ------------------------------------------------------------------------- *)
(* The owned blocks and the replacement of the block of buffer_in.           *)
(* ------------------------------------------------------------------------- *)

let S2N_RKX_EX_MONO = prove
 (`!(P:A->bool) (l:A list) (l':A list).
     EX P l /\ (!b. MEM b l ==> MEM b l') ==> EX P l'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN MESON_TAC[]);;

let S2N_RKX_NOV_EMPTY = prove
 (`!(a:int64#num) (y:int64#num). SND a = 0 ==> nonoverlapping y a`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SND] THEN DISCH_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN ASM_REWRITE_TAC[]);;

let S2N_RKX_HK_ASSEMBLE = prove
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
    MATCH_MP_TAC S2N_RKX_ALL_REPL THEN EXISTS_TAC `x:int64#num` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ALL (\b. SND b = 0 \/ MEM b ((live:H->(int64#num)list) (h:H)))
      (APPEND pre (CONS (x:int64#num) post))` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `b:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
    BETA_TAC THEN ASM_MESON_TAC[];
    (* pairwise apart *)
    MATCH_MP_TAC S2N_RKX_PW_REPL THEN EXISTS_TAC `x:int64#num` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\b:int64#num. SND b = 0 \/ MEM b ((live:H->(int64#num)list)
      (h:H))`;
                  `pre:(int64#num)list`; `x:int64#num`; `post:(int64#num)list`]
                 S2N_RKX_ALL_DROP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `b:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
    BETA_TAC THEN ASM_MESON_TAC[S2N_RKX_NOV_EMPTY];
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
     [MATCH_MP_TAC S2N_RKX_EX_MONO THEN EXISTS_TAC `(live:H->(int64#num)list)
       (h:H)` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC S2N_RKX_ALL_REPL THEN EXISTS_TAC `x:int64#num` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `EX (contained (r:int64#num)) ((live:H->(int64#num)list)
        (h:H))` THEN
      REWRITE_TAC[GSYM EX_MEM] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:int64#num` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `b:int64#num` THEN
      ASM_MESON_TAC[S2N_RKX_NOV_SYM]];
    (* the configuration block *)
    MATCH_MP_TAC S2N_RKX_ALL_REPL THEN EXISTS_TAC `x:int64#num` THEN
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN ASM_MESON_TAC[]]);;

let S2N_RKX_HK_ASSEMBLE_B = prove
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
    MATCH_MP_TAC S2N_RKX_EX_MONO THEN EXISTS_TAC `(live:H->(int64#num)list)
      (h:H)` THEN
    ASM_REWRITE_TAC[]]);;

let rkx_hio_blk_stmt = `!(conn:int64) (live:H->(int64#num)list) (h:H)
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

let rkx_hio_blk_tac =
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(fun th ->
    if rkx_has_head "PAIRWISE" th
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (MATCH_MP S2N_RKZ_PW12
              (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] th)))
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if rkx_has_head "ALL" th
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

let S2N_RKX_HIO_BLK = prove(rkx_hio_blk_stmt, rkx_hio_blk_tac);;


(* ------------------------------------------------------------------------- *)
(* The roots and the block of handshake.io in the zone of N.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_RKX_ZC_FPL_ROOTS = prove
 (`!pc ka kl io iol (conn:int64) (L:(int64#num)list) cfg ms (s:armstate).
     s2n_rkz_pkg pc ka kl io iol cfg ms conn L s /\
     s2n_rkn_pkgc conn L s
     ==> s2n_rkz_zc pc ka kl io iol conn L (s2n_fpl_roots conn s)`,
  REPEAT GEN_TAC THEN S2N_RKN_HEAP_TAC [s2n_fpl_roots]);;

let S2N_RKX_HIO_BLK_N = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (hd:int64) (hs:num)
    (s:armstate).
     ALL (\b. SND b = 0 \/ MEM b (live h)) (s2n_owned conn s) /\
     PAIRWISE nonoverlapping (s2n_owned conn s) /\
     bit 0 (read (memory :> bytes8 (word_add conn (word 1708))) s) /\
     read (memory :> bytes64 (word_add conn (word 1672))) s = hd /\
     val(read (memory :> bytes32 (word_add conn (word 1680))) s) = hs /\
     (hd = word 0 ==> hs = 0)
     ==> s2n_rkz_blk_ok conn (s2n_rkn_list conn live h hd hs s)
           (read (memory :> bytes64 (word_add conn (word 1872))) s)
           (val(read (memory :> bytes32 (word_add conn (word 1880))) s))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(fun th ->
    if rkz_head_is "PAIRWISE" (concl th)
    then MAP_EVERY ASSUME_TAC (map (CONV_RULE(DEPTH_CONV NUM_ADD_CONV))
           (CONJUNCTS (MATCH_MP S2N_RKN_PW12
             (REWRITE_RULE[s2n_owned; LET_DEF; LET_END_DEF] th))))
    else NO_TAC) THEN
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`; `hd:int64`;
                `hs:num`; `s:armstate`] S2N_RKX_HIO_BLK) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_rkn_list; LET_DEF; LET_END_DEF] THEN
  DISCH_TAC THEN MATCH_MP_TAC S2N_RKN_BLK_OK_SHRINK THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[S2N_NEGW_NONOV_SYM]; ASM_MESON_TAC[S2N_NEGW_NONOV_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* The replacement of a block of the list of the owned blocks by an empty    *)
(* one (the stuffer `in` that becomes a view).                               *)
(* ------------------------------------------------------------------------- *)

let S2N_RKX_HK_ASSEMBLE_E = prove
 (`!(live:H->(int64#num)list) (h:H) (known:(int64#num)list)
    (pre:(int64#num)list) (x:int64#num) (y:int64#num) post
    (fgn:(int64#num)list) (config:int64).
     SND y = 0 /\
     ALL (\b. SND b = 0 \/ MEM b (live h)) (APPEND pre (CONS x post)) /\
     PAIRWISE nonoverlapping (APPEND pre (CONS x post)) /\
     ALL (\r. EX (contained r) known \/
              (EX (contained r) (live h) /\
               ALL (nonoverlapping r) (APPEND pre (CONS x post)))) fgn /\
     ALL (\r. SND r = 0 \/ nonoverlapping r (config,552))
         (APPEND pre (CONS x post))
     ==> ALL (\b. SND b = 0 \/ MEM b (live h)) (APPEND pre (CONS y post)) /\
         PAIRWISE nonoverlapping (APPEND pre (CONS y post)) /\
         ALL (\r. EX (contained r) known \/
                  (EX (contained r) (live h) /\
                   ALL (nonoverlapping r) (APPEND pre (CONS y post)))) fgn /\
         ALL (\r. SND r = 0 \/ nonoverlapping r (config,552))
             (APPEND pre (CONS y post))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `!b:int64#num. nonoverlapping y b /\ nonoverlapping b y`
    ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[S2N_RKX_NOV_SYM] THEN
      MATCH_MP_TAC S2N_RKX_NOV_EMPTY THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC S2N_RKX_NOV_EMPTY THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_RKX_ALL_REPL THEN EXISTS_TAC `x:int64#num` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_RKX_PW_REPL THEN EXISTS_TAC `x:int64#num` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
    UNDISCH_TAC `ALL (\r. EX (contained r) known \/
              (EX (contained r) ((live:H->(int64#num)list) (h:H)) /\
               ALL (nonoverlapping r) (APPEND pre (CONS (x:int64#num) post))))
                 (fgn:(int64#num)list)` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN
    X_GEN_TAC `r:int64#num` THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
    BETA_TAC THEN FIRST_X_ASSUM(DISJ_CASES_THEN2 (fun th -> DISJ1_TAC THEN
      ACCEPT_TAC th) STRIP_ASSUME_TAC) THEN
    DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_RKX_ALL_REPL THEN EXISTS_TAC `x:int64#num` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_RKX_ALL_REPL THEN EXISTS_TAC `x:int64#num` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The owned blocks at the two states: the list is the same but for the      *)
(* blocks of buffer_in and of `in` (the seventh and the eighth).             *)
(* ------------------------------------------------------------------------- *)

let s2n_rkx_own_conv =
  REWRITE_CONV[s2n_owned; LET_DEF; LET_END_DEF; s2n_fp_blk] THENC
  DEPTH_CONV NUM_ADD_CONV;;

let s2n_rkx_own_terms (st:string) =
  let tm = parse_term ("s2n_owned (conn:int64) (" ^ st ^ ":armstate)") in
  dest_list (rand(concl(s2n_rkx_own_conv tm)));;

let s2n_rkx_pre_l = fst(chop_list 6 (s2n_rkx_own_terms "s"))
and s2n_rkx_rest_s = snd(chop_list 6 (s2n_rkx_own_terms "s"))
and s2n_rkx_rest_s' = snd(chop_list 6 (s2n_rkx_own_terms "s'"));;

let s2n_rkx_pre = mk_list(s2n_rkx_pre_l,`:int64#num`)
and s2n_rkx_post = mk_list(tl(tl s2n_rkx_rest_s),`:int64#num`)
and s2n_rkx_b = hd s2n_rkx_rest_s and s2n_rkx_i = hd(tl s2n_rkx_rest_s)
and s2n_rkx_b' = hd s2n_rkx_rest_s' and s2n_rkx_i' = hd(tl s2n_rkx_rest_s');;

(* a field of the connection in the zone: the same value at the two states *)
let s2n_rkx_zfield (off:int) (bits:int) : tactic =
  let ty = (match bits with 8 -> "bytes8" | 16 -> "bytes16"
                          | 32 -> "bytes32" | _ -> "bytes64") in
  let mk st = parse_term ("read (memory :> " ^ ty ^ " (word_add (conn:int64) \
                           (word " ^ string_of_int off ^ "))) (" ^ st ^
                          ":armstate)") in
  let rd = (match bits with 8 -> S2N_RD8 | 16 -> S2N_RD16
                          | 32 -> S2N_RD32 | _ -> S2N_RD64) in
  SUBGOAL_THEN (mk_eq(mk "s'",mk "s")) ASSUME_TAC THENL
   [REWRITE_TAC[rd] THEN AP_TERM_TAC THEN
    rkx_zagr (parse_term ("word_add (conn:int64) (word " ^
                              string_of_int off ^ ")"))
                 (mk_small_numeral (bits / 8));
    ALL_TAC];;

let s2n_rkx_zone_fields =
  [1608,64; 1912,64; 168,64; 176,64; 1632,64; 1640,32; 1668,8; 1752,64;
   1760,32; 1788,8; 1816,64; 1824,32; 1852,8; 1872,64; 1880,32; 2752,64;
   2760,32];;

let s2n_rkx_ap (a:term) (l:term) : term =
  mk_comb(mk_comb(`APPEND:(int64#num)list->(int64#num)list->
                          (int64#num)list`,a),l)
and s2n_rkx_cn (a:term) (l:term) : term =
  mk_comb(mk_comb(`CONS:int64#num->(int64#num)list->(int64#num)list`,a),l);;

let s2n_rkx_own_eq (st:string) (b:term) (i:term) : term =
  mk_eq(parse_term ("s2n_owned (conn:int64) (" ^ st ^ ":armstate)"),
        s2n_rkx_ap `pre:(int64#num)list`
          (s2n_rkx_cn b (s2n_rkx_cn i `post:(int64#num)list`)));;

let s2n_rkx_own_stmt = list_mk_forall
 ([`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`; `conn:int64`;
   `L:(int64#num)list`; `live:H->(int64#num)list`; `h:H`;
   `regions:(int64#num)list`; `W:(int64#num)list`; `s:armstate`;
   `s':armstate`],
  mk_imp(
   `s2n_rkz_zf pc ka kl io iol (conn:int64) (L:(int64#num)list) W /\
    s2n_rkz_agr W regions (live:H->(int64#num)list) (h:H) s s' /\
    s2n_rkz_zok pc ka kl io iol conn L regions live h`,
   mk_exists(`pre:(int64#num)list`,mk_exists(`post:(int64#num)list`,
    mk_conj(s2n_rkx_own_eq "s" s2n_rkx_b s2n_rkx_i,
            s2n_rkx_own_eq "s'" s2n_rkx_b' s2n_rkx_i')))));;

let S2N_RKX_OWNED = prove(s2n_rkx_own_stmt,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MAP_EVERY (fun (off,bits) -> s2n_rkx_zfield off bits)
    s2n_rkx_zone_fields THEN
  EXISTS_TAC s2n_rkx_pre THEN EXISTS_TAC s2n_rkx_post THEN
  CONJ_TAC THENL
   [CONV_TAC(LAND_CONV s2n_rkx_own_conv) THEN REWRITE_TAC[APPEND];
    CONV_TAC(LAND_CONV s2n_rkx_own_conv) THEN
    ASM_REWRITE_TAC[APPEND]]);;

(* ------------------------------------------------------------------------- *)
(* The stored ClientHello.                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_RKX_CH_XFER = prove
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
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     s2n_int_ch conn live h ms s
     ==> s2n_int_ch conn live h' ms s'`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MATCH_MP_TAC S2N_RKX_MONO_CH THEN EXISTS_TAC `h:H` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `ms:(byte list)list`; `s:armstate`; `s':armstate`]
               S2N_RKX_AGREE_CH) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(fun th -> MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC)] THEN
  REWRITE_TAC[s2n_rkx_fpl_ch; LET_DEF; LET_END_DEF; S2N_AGREE_APPEND;
              S2N_AGREE_CONS; S2N_AGREE_NIL] THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [rkx_zagr `word_add (conn:int64) (word 2752)` `833`;
      rkx_zagr `word_add (conn:int64) (word 83)` `3`];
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
                 S2N_RKX_AGREE_ZONE) THEN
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
                     S2N_RKX_BLK_REGION) THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The variables that stand for the blocks of buffer_in and `in` in the      *)
(* owned blocks at the two states.                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_rkx_vb = `bb:int64#num` and s2n_rkx_vi = `ii:int64#num`
and s2n_rkx_vb' = `bb':int64#num` and s2n_rkx_vi' = `ii':int64#num`;;

(* ------------------------------------------------------------------------- *)
(* The heap part.                                                            *)
(* ------------------------------------------------------------------------- *)

let s2n_rkx_hkx_stmt = parse_term
 ("!pc ka kl io iol (conn:int64) (L:(int64#num)list)
    (live:H->(int64#num)list) (h:H) (h':H) (cfg:tls_cfg)
    (ms:(byte list)list) (pkv:num->int64->num option) (ka2:int64) (kl2:num)
    (regions:(int64#num)list) (W:(int64#num)list)
    (s:armstate) (s':armstate).
     s2n_rkz_zf pc ka kl io iol conn L W /\\
     s2n_rkz_agr W regions live h s s' /\\
     s2n_rkz_zok pc ka kl io iol conn L regions live h /\\
     s2n_rkz_pkg pc ka kl io iol cfg ms conn L s /\\
     s2n_rkn_pkgc conn L s /\\
     s2n_cfg_rel pkv ka2 kl2 conn cfg s /\\
     bit 0 (read (memory :> bytes8 (word_add conn (word 1708))) s) /\\
     s2n_mp_heap_k pc cfg conn live h ms s /\\
     " ^ s2n_rkx_fact_bit ^ " /\\ " ^ s2n_rkx_fact_blob ^ " /\\ " ^
     s2n_rkx_fact_in ^ " /\\
     (!b. MEM b (live h) ==> MEM b (live h'))
     ==> s2n_mp_heap_k pc cfg conn live h' ms s'");;


let s2n_rkx_hk_facts : tactic =
  FIRST_ASSUM(MAP_EVERY ASSUME_TAC o S2N_RKN_PKG_FACTS o
    check (fun th -> rkz_head_is "s2n_rkz_pkg" (concl th))) THEN
  FIRST_ASSUM(MAP_EVERY ASSUME_TAC o S2N_RKN_PKG_FACTS o
    check (fun th -> rkz_head_is "s2n_rkn_pkgc" (concl th))) THEN
  SUBGOAL_THEN `s2n_rkz_zc pc ka kl io iol (conn:int64) (L:(int64#num)list)
                  (s2n_fpl_roots conn (s:armstate))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `conn:int64`; `L:(int64#num)list`; `cfg:tls_cfg`;
                  `ms:(byte list)list`; `s:armstate`]
                 S2N_RKX_ZC_FPL_ROOTS) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_rkz_zc pc ka kl io iol (conn:int64) (L:(int64#num)list)
                  (s2n_fp_foreign cfg conn ms (s:armstate))` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_fp_foreign; S2N_RKZ_ZC_APPEND] THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let s2n_rkx_zcag (r:term) : tactic =
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `L:(int64#num)list`;
                `live:H->(int64#num)list`; `h:H`; `regions:(int64#num)list`;
                `W:(int64#num)list`; r; `s:armstate`; `s':armstate`]
               S2N_RKZ_ZC_AGREE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];;

let s2n_rkx_hk_equal : tactic =
  SUBGOAL_THEN `s2n_agree (s2n_fpl_roots (conn:int64) (s:armstate)) s
                  (s':armstate)` ASSUME_TAC THENL
   [s2n_rkx_zcag `s2n_fpl_roots (conn:int64) (s:armstate)`; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_agree (s2n_fp_foreign cfg (conn:int64) ms (s:armstate)) s
                  (s':armstate)` ASSUME_TAC THENL
   [s2n_rkx_zcag `s2n_fp_foreign cfg (conn:int64) ms (s:armstate)`;
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_fp_foreign cfg (conn:int64) ms (s':armstate) =
                s2n_fp_foreign cfg conn ms (s:armstate)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:armstate`; `s':armstate`; `cfg:tls_cfg`; `conn:int64`;
                  `ms:(byte list)list`] S2N_FP_FOREIGN_EQ) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add (conn:int64) (word 8)))
                  (s':armstate) =
                read (memory :> bytes64 (word_add conn (word 8))) (s:armstate)`
    ASSUME_TAC THENL
   [REWRITE_TAC[S2N_RD64] THEN AP_TERM_TAC THEN
    rkx_zagr `word_add (conn:int64) (word 8)` `8`; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if rkz_head_is "s2n_mp_heap_k" (concl th)
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (REWRITE_RULE[S2N_RKX_HEAPK_SPLIT] th))
    else NO_TAC) THEN
  SUBGOAL_THEN `s2n_rkx_hk34 cfg (conn:int64) (live:H->(int64#num)list)
                  (h':H) (s':armstate)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `conn:int64`; `L:(int64#num)list`;
                  `live:H->(int64#num)list`; `h:H`; `h':H`; `cfg:tls_cfg`;
                  `ms:(byte list)list`; `pkv:num->int64->num option`;
                  `ka2:int64`; `kl2:num`; `regions:(int64#num)list`;
                  `W:(int64#num)list`; `s:armstate`; `s':armstate`]
                 S2N_RKX_HK34_XFER) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                `conn:int64`; `L:(int64#num)list`; `live:H->(int64#num)list`;
                `h:H`; `regions:(int64#num)list`; `W:(int64#num)list`;
                `s:armstate`; `s':armstate`] S2N_RKX_OWNED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pre:(int64#num)list`
    (X_CHOOSE_THEN `post:(int64#num)list` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(fun eq ->
     if is_eq(concl eq) && rkz_head_is "s2n_owned" (lhs(concl eq)) &&
        rand(lhs(concl eq)) = `s:armstate`
     then RULE_ASSUM_TAC(REWRITE_RULE[eq; LET_DEF; LET_END_DEF]) THEN
          ASSUME_TAC eq
     else NO_TAC) THEN
  ABBREV_TAC (mk_eq(s2n_rkx_vb, s2n_rkx_b)) THEN
  ABBREV_TAC (mk_eq(s2n_rkx_vi, s2n_rkx_i)) THEN
  ABBREV_TAC (mk_eq(s2n_rkx_vb', s2n_rkx_b')) THEN
  ABBREV_TAC (mk_eq(s2n_rkx_vi', s2n_rkx_i'));;


(* ------------------------------------------------------------------------- *)
(* The proof of the heap lemma: the replacement of the block of buffer_in    *)
(* and of the block of the stuffer `in` in the list of the owned blocks.     *)
(* ------------------------------------------------------------------------- *)

let rkx_isabbr (v:term) (th:thm) : bool =
  try is_cond (lhs (concl th)) && rand(concl th) = v
  with Failure _ -> false;;

let rkx_subst_def (v:term) : tactic =
  FIRST_ASSUM(fun th -> if rkx_isabbr v th then SUBST1_TAC (SYM th)
                        else NO_TAC);;

let rkx_drop_def (v:term) : tactic =
  FIRST_X_ASSUM(fun th -> if rkx_isabbr v th then ALL_TAC else NO_TAC);;

let rkx_unfold (vs:term list) : tactic =
  MAP_EVERY rkx_subst_def vs THEN MAP_EVERY rkx_drop_def vs;;

let rkx_has_num (n:term) (th:thm) : bool =
  can (find_term (fun t -> t = n)) (concl th);;

let rkx_hk34_mem : tactic =
  SUBGOAL_THEN `MEM (read (memory :> bytes64 (word_add (conn:int64)
                      (word 8))) (s:armstate), 552)
                  ((live:H->(int64#num)list) (h:H))` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if (try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_rkx_hk34" &&
              rand(concl th) = `s:armstate`
          with Failure _ -> false)
      then MP_TAC (REWRITE_RULE[s2n_rkx_hk34; LET_DEF; LET_END_DEF] th)
      else NO_TAC) THEN
    STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC];;

let rkx_c1 =
  `ALL (\b. SND b = 0 \/ MEM b ((live:H->(int64#num)list) (h':H)))
       (APPEND (pre:(int64#num)list) (CONS (bb':int64#num)
          (CONS (ii:int64#num) (post:(int64#num)list)))) /\
   PAIRWISE nonoverlapping (APPEND pre (CONS bb' (CONS ii post))) /\
   ALL (\r. EX (contained r) [word 0,4096; word (pc:num),libs2n_size;
                              word(pc + libs2n_data),libs2n_data_size] \/
            (EX (contained r) (live h') /\
             ALL (nonoverlapping r) (APPEND pre (CONS bb' (CONS ii post)))))
       (s2n_fp_foreign (cfg:tls_cfg) (conn:int64) (ms:(byte list)list)
                       (s:armstate)) /\
   ALL (\r. SND r = 0 \/ nonoverlapping r
         (read (memory :> bytes64 (word_add conn (word 8))) s,552))
       (APPEND pre (CONS bb' (CONS ii post)))`;;

let rkx_known =
  `[word 0,4096; word (pc:num),libs2n_size;
    word(pc + libs2n_data),libs2n_data_size]:(int64#num)list`;;

(* the blob of buffer_in as the callee leaves it: kept *)
let rkx_blob_kept : tactic =
  SUBGOAL_THEN `bb':int64#num = bb` ASSUME_TAC THENL
   [rkx_unfold [`bb':int64#num`; `bb:int64#num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if rand(concl th) = `bb:int64#num` &&
                           lhs(concl th) = `bb':int64#num`
                        then REWRITE_TAC[th] else NO_TAC) THEN
  MP_TAC(ISPECL [`live:H->(int64#num)list`; `h:H`; `h':H`; rkx_known;
                 `APPEND (pre:(int64#num)list) (CONS (bb:int64#num)
                    (CONS (ii:int64#num) (post:(int64#num)list)))`;
                 `s2n_fp_foreign (cfg:tls_cfg) (conn:int64)
                    (ms:(byte list)list) (s:armstate)`;
                 `read (memory :> bytes64 (word_add (conn:int64) (word 8)))
                    (s:armstate)`] S2N_RKX_HK_ASSEMBLE_B) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN ACCEPT_TAC];;

(* the blob of buffer_in as the callee leaves it: a new block *)
let rkx_blob_fresh : tactic =
  SUBGOAL_THEN `bb:int64#num = (word 0:int64,0)` ASSUME_TAC THENL
   [rkx_unfold [`bb:int64#num`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `bb':int64#num =
     (read (memory :> bytes64 (word_add (conn:int64) (word 1672)))
        (s':armstate),
      val(read (memory :> bytes32 (word_add conn (word 1680))) s'))`
    ASSUME_TAC THENL
   [rkx_unfold [`bb':int64#num`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`live:H->(int64#num)list`; `h:H`; `h':H`; rkx_known;
                 `pre:(int64#num)list`; `bb:int64#num`; `bb':int64#num`;
                 `CONS (ii:int64#num) (post:(int64#num)list)`;
                 `s2n_fp_foreign (cfg:tls_cfg) (conn:int64)
                    (ms:(byte list)list) (s:armstate)`;
                 `read (memory :> bytes64 (word_add (conn:int64) (word 8)))
                    (s:armstate)`] S2N_RKX_HK_ASSEMBLE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           ASM_REWRITE_TAC[SND] THEN NO_TAC;
           DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
           ASM_REWRITE_TAC[ETA_AX] THEN NO_TAC];
    DISCH_THEN ACCEPT_TAC];;

let rkx_blob_case : tactic =
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && rkx_has_num `1672` th && rkx_has_num `1680` th
    then DISJ_CASES_THEN2 (MAP_EVERY ASSUME_TAC o CONJUNCTS)
           (fun th2 -> MAP_EVERY ASSUME_TAC
                         (CONJUNCTS (REWRITE_RULE[ETA_AX] th2))) th
    else NO_TAC);;

(* the stuffer `in`: the cases of its flags bit at the new state *)
let rkx_in_kept : tactic =
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && rkx_has_num `1748` th && rkx_has_num `1720` th
    then DISJ_CASES_THEN2
           (fun d1 -> CONTR_TAC(MP (NOT_ELIM d1)
              (ASSUME `bit 0 (read (memory :> bytes8 (word_add (conn:int64)
                         (word 1748))) (s':armstate))`)))
           (MAP_EVERY ASSUME_TAC o CONJUNCTS) th
    else NO_TAC) THEN
  SUBGOAL_THEN `ii':int64#num = ii` ASSUME_TAC THENL
   [rkx_unfold [`ii':int64#num`; `ii:int64#num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun c1 ->
    if aconv (concl c1) rkx_c1 then MAP_EVERY ASSUME_TAC (CONJUNCTS c1)
    else NO_TAC) THEN
  REWRITE_TAC[S2N_RKX_HEAPK_SPLIT; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[];;

let rkx_in_clear : tactic =
  SUBGOAL_THEN `ii':int64#num = (word 0:int64,0)` ASSUME_TAC THENL
   [rkx_unfold [`ii':int64#num`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `SND (ii':int64#num) = 0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SND]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if (try lhs(concl th) = `ii':int64#num` with
                                  Failure _ -> false) then ALL_TAC
                          else NO_TAC) THEN
  MP_TAC(REWRITE_RULE[GSYM APPEND_ASSOC; APPEND]
    (ISPECL [`live:H->(int64#num)list`; `h':H`; rkx_known;
             `APPEND (pre:(int64#num)list) [bb':int64#num]`;
             `ii:int64#num`; `ii':int64#num`; `post:(int64#num)list`;
             `s2n_fp_foreign (cfg:tls_cfg) (conn:int64)
                (ms:(byte list)list) (s:armstate)`;
             `read (memory :> bytes64 (word_add (conn:int64) (word 8)))
                (s:armstate)`] S2N_RKX_HK_ASSEMBLE_E)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)] THEN
  REWRITE_TAC[S2N_RKX_HEAPK_SPLIT; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[];;

let S2N_RKX_HEAPK_X = prove(s2n_rkx_hkx_stmt,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  s2n_rkx_hk_facts THEN
  s2n_rkx_hk_equal THEN
  rkx_hk34_mem THEN
  SUBGOAL_THEN rkx_c1 ASSUME_TAC THENL
   [rkx_blob_case THENL [rkx_blob_kept; rkx_blob_fresh]; ALL_TAC] THEN
  ASM_CASES_TAC `bit 0 (read (memory :> bytes8 (word_add (conn:int64)
                    (word 1748))) (s':armstate))` THENL
   [rkx_in_kept; rkx_in_clear]);;
