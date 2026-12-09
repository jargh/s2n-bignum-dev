(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE READ SET OF THE STORED CLIENTHELLO (s2n_int_ch) and the lemma that a  *)
(* state which agrees with another on it has the part of the invariant.      *)
(*                                                                           *)
(* s2n_int_ch reads, in the connection: the struct of the stored hello (840  *)
(* bytes at s2n_connection__client_hello: the raw message blob, the random,  *)
(* the blobs of the extension block, the cipher suites, the session id and   *)
(* the compression methods, the table of the parsed extensions, the version) *)
(* and the three bytes of the bitmap of the extensions received; and, when a *)
(* ClientHello is among the messages, the bytes of the raw message (the data *)
(* of the blob, LENGTH of the last hello less its 4-byte header), which are  *)
(* the bytes that the blobs of the struct point into (s2n_pch_in_gcc13_O2    *)
(* is a conjunct of the part: it says that every blob that is not empty lies *)
(* inside the raw message). The view of the struct that the comparison of a  *)
(* second hello uses (s2n_pch_view_gcc13_O2) reads memory through those      *)
(* blobs, so the lemma is an implication: the part holds at s' if it holds   *)
(* at s and the states agree on the read set (S2N_AGREE_CH_IFF is the        *)
(* equivalence: the read set is the same at both states).                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_foot2_agr.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__client_hello"; "s2n_client_hello_size";
   "s2n_connection__extension_requests_received";
   "s2n_connection__client_hello__raw_message__data"];;

(* ----------------------------------------------------------------------- *)
(* THE READ SET.                                                           *)
(* ----------------------------------------------------------------------- *)

let s2n_fpl_ch = new_definition
 `s2n_fpl_ch (conn:int64) (ms:(byte list)list) (s:armstate) :
    (int64#num)list =
    let chs = FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms in
    APPEND [word_add conn (word s2n_connection__client_hello),
            s2n_client_hello_size;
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

let S2N_AGR_PCH_BLOB = prove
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

let S2N_AGR_PCH_BLOB_IN = prove
 (`!(ch:int64) (md:int64) n k (s:armstate) (s':armstate).
     read (memory :> bytes(ch,840)) s' = read (memory :> bytes(ch,840)) s /\
     read (memory :> bytes(md,n)) s' = read (memory :> bytes(md,n)) s /\
     k + 12 <= 840 /\
     s2n_pch_blob_in_gcc13_O2 (word_add ch (word k)) md n (read memory s)
     ==> s2n_pch_blob_gcc13_O2 (word_add ch (word k)) (read memory s') =
         s2n_pch_blob_gcc13_O2 (word_add ch (word k)) (read memory s) /\
         (s2n_pch_blob_in_gcc13_O2 (word_add ch (word k)) md n
            (read memory s') <=>
          s2n_pch_blob_in_gcc13_O2 (word_add ch (word k)) md n
            (read memory s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`word_add ch (word k):int64`; `md:int64`; `n:num`;
                `s:armstate`; `s':armstate`] S2N_AGR_PCH_BLOB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`s:armstate`; `s':armstate`; `ch:int64`; `k:num`;
                  `840`; `12`] S2N_AGREE_SUBREG) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

(* a region inside the struct of the hello *)

let S2N_AGR_STRUCT_SUB = prove
 (`!(ch:int64) k m (s:armstate) (s':armstate).
     read (memory :> bytes(ch,840)) s' = read (memory :> bytes(ch,840)) s /\
     k + m <= 840
     ==> read (memory :> bytes(word_add ch (word k),m)) s' =
         read (memory :> bytes(word_add ch (word k),m)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:armstate`; `s':armstate`; `ch:int64`; `k:num`;
                `840`; `m:num`] S2N_AGREE_SUBREG) THEN
  ASM_REWRITE_TAC[]);;

(* the view of the struct (the version, the random, the blobs and the      *)
(* table of the parsed extensions) and the containment of the blobs in the *)
(* raw message are the same at the two states                              *)

let S2N_AGR_PCH = prove
 (`!(ch:int64) (md:int64) n (s:armstate) (s':armstate).
     read (memory :> bytes(ch,840)) s' = read (memory :> bytes(ch,840)) s /\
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
                  `s':armstate`] S2N_AGR_PCH_BLOB_IN) THEN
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
                  `s':armstate`] S2N_AGR_PCH_BLOB_IN) THEN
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
                  `s':armstate`] S2N_AGR_PCH_BLOB_IN) THEN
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
                  `s:armstate`; `s':armstate`] S2N_AGR_PCH_BLOB_IN) THEN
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
      MATCH_MP_TAC S2N_AGR_STRUCT_SUB THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `read (memory :> bytelist (word_add ch (word 24),32))
                    (s':armstate) =
                  read (memory :> bytelist (word_add ch (word 24),32)) s`
      ASSUME_TAC THENL
     [REWRITE_TAC[S2N_RDLIST] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC S2N_AGR_STRUCT_SUB THEN ASM_REWRITE_TAC[] THEN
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
      MATCH_MP_TAC S2N_AGR_STRUCT_SUB THEN ASM_REWRITE_TAC[] THEN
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

let S2N_AGREE_CH = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate)
    (s':armstate).
     s2n_agree (s2n_fpl_ch conn ms s) s s'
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
      (MP_TAC(SPECL [ch; md; n; `s:armstate`; `s':armstate`] S2N_AGR_PCH) THEN
       ANTS_TAC THENL
        [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
         STRIP_TAC]) (asl,w) in
  let setup_tac =
    DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_TAC THEN
    S2N_AGR_EXPAND_TAC [s2n_fpl_ch] THEN
    RULE_ASSUM_TAC (REWRITE_RULE (S2N_RD_NORM @ s2n_agr_norm () @
                                  [LET_DEF; LET_END_DEF])) in
  REPEAT GEN_TAC THEN ASM_CASES_TAC chs_nil THENL
   [setup_tac THEN expand_tac (ASSUME chs_nil) THEN
    S2N_AGR_CSUB_TAC THEN ASM_REWRITE_TAC[];
    setup_tac THEN expand_tac (ASSUME(mk_neg chs_nil)) THEN
    pch_tac THEN S2N_AGR_CSUB_TAC THEN ASM_REWRITE_TAC[]]);;

(* the read set is a function of the fields that agree *)

let S2N_AGR_CH_FPL_EQ = prove
 (`!(conn:int64) ms (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_ch conn ms s) s s'
     ==> s2n_fpl_ch conn ms s' = s2n_fpl_ch conn ms s`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                   (ms:(byte list)list) = []` THENL
   [REWRITE_TAC[s2n_fpl_ch; LET_DEF; LET_END_DEF] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN `read (memory :> bytes64 (word_add conn (word 2752)))
                    (s':armstate) =
                  read (memory :> bytes64 (word_add conn (word 2752))) s`
      ASSUME_TAC THENL
     [REWRITE_TAC[S2N_RD64] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC S2N_AGR_CONN_SUB THEN EXISTS_TAC `2752` THEN
      EXISTS_TAC `840` THEN
      POP_ASSUM MP_TAC THEN
      REWRITE_TAC[s2n_fpl_ch; LET_DEF; LET_END_DEF; S2N_AGREE_APPEND;
                  S2N_AGREE_CONS; S2N_AGREE_NIL] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[s2n_fpl_ch; LET_DEF; LET_END_DEF] THEN
      ASM_REWRITE_TAC[]]]);;

let S2N_AGREE_CH_IFF = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate)
    (s':armstate).
     s2n_agree (s2n_fpl_ch conn ms s) s s'
     ==> (s2n_int_ch conn live h ms s' <=> s2n_int_ch conn live h ms s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                  `ms:(byte list)list`; `s':armstate`; `s:armstate`]
                 S2N_AGREE_CH) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP S2N_AGR_CH_FPL_EQ) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP S2N_AGREE_SYM);
      DISCH_THEN ACCEPT_TAC];
    MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                  `ms:(byte list)list`; `s:armstate`; `s':armstate`]
                 S2N_AGREE_CH) THEN
    ASM_REWRITE_TAC[]]);;
