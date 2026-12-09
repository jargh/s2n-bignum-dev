(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE BLINDNESS LEMMA S2N_IWF_BLIND OF s2n_imw_flush_lift_spec.ml (THE FOOT *)
(* OF THE LIFT OF THE FLUSH).                                                *)
(*                                                                           *)
(* The flush of the write iteration of s2n_negotiate_impl sends the bytes    *)
(* pending in the stuffer out and rewinds its cursors; it writes the stack   *)
(* window, the thread-local block, the status blocked, errno, the region of  *)
(* the callbacks, the flags word of the connection (a failed send may set a  *)
(* flag), the 8 bytes of the cursors of out and the 8 bytes of the counter   *)
(* wire_bytes_out. S2N_IWF_BLIND says that the part s2n_iwf_rest of the      *)
(* invariant of the drivers holds at every state that agrees with the entry  *)
(* state outside these regions, if the flags word has the value of the entry *)
(* state.                                                                    *)
(*                                                                           *)
(* The proof is the one of the lemmas of the stuffer handshake.io            *)
(* (s2n_ikh_hio_proof.ml) for another zone: the pieces of the connection are *)
(* the complement of the two fields, the known regions are the first page,   *)
(* the image, its data and (ka,kl) (the region of the callbacks is a region  *)
(* of the window, not of the zone), no block is a hole. The flags word is    *)
(* inside the first piece: it is dropped from the window by the premise      *)
(* (S2N_IKH_AGREE_DROP). The generator (ikh_build_table_x of s2n_ikh_iwf.ml) *)
(* gives the transfer lemmas of the parts; the parts that read the cursors   *)
(* of out or wire_bytes_out are the four that it reports as uncovered        *)
(* (s2n_srv_out, the stuffers with out, s2n_int_misc and s2n_int_out), which *)
(* are not in s2n_iwf_rest: the lemma has no defect.                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ikh_iwf.ml";;

(* ========================================================================= *)
(* The zone and the transfer lemmas of its parts                             *)
(* ========================================================================= *)

let ikh_iwf_cp = `[(0,1776); (1784,320); (2112,2168)]:(num#num)list`;;
let ikh_iwf_k =
  `[word 0:int64,4096; word pc,846976; word(pc + 1016080),205832;
    ka:int64,kl:num]`;;
let ikh_iwf_sel = `[1632;1672;1712;1752;1816]:num list`;;

let (ikh_iwf_tbl, ikh_iwf_extra, ikh_iwf_unc) =
  ikh_build_table_x ikh_iwf_cp ikh_iwf_k ikh_iwf_sel;;
let () =
  if sort (<) ikh_iwf_unc <>
     sort (<) ["s2n_srv_out (OUT)"; "s2n_hsl_int_bufs_nohio (BUFS5)";
               "s2n_int_misc (MISC)"; "s2n_int_out (INT_OUT)"]
  then failwith "the zone of the flush window: the uncovered parts";;

let ikh_iwf_z = vsubst [ikh_iwf_cp,`CP:(num#num)list`;
                        ikh_iwf_k,`K:(int64#num)list`];;

(* the windows: the stack, the thread-local block, the status blocked and  *)
(* errno; the callbacks' region; the two fields of the connection          *)
let ikh_iwf_w4 =
  `[word_sub (stackpointer:int64) (word(sk + n)),sk + n;
    tlsb:int64,(libs2n_tls_size:num); blocked:int64,4; eloc:int64,4]`;;
let ikh_iwf_w8x =
  `[word_sub (stackpointer:int64) (word(sk + n)),sk + n;
    tlsb:int64,(libs2n_tls_size:num); blocked:int64,4; eloc:int64,4;
    io:int64,iol:num]`;;
let ikh_iwf_w8y =
  `[word_add (conn:int64) (word 1776),8; word_add conn (word 2104),8]`;;
let ikh_iwf_cpb =
  ikh_iwf_z `ALL (\p. FST p + SND p <= s2n_connection_size) CP`;;

(* ========================================================================= *)
(* The stages of the proof                                                   *)
(* ========================================================================= *)

(* the parts of the invariant at s *)
let ikh_iwf_unfold_tac : tactic =
  negw_fl_unfold "s2n_drv_inv" [S2N_IWF_INV_SPLIT] THEN
  negw_fl_unfold "s2n_iwf_rest" [s2n_iwf_rest] THEN
  negw_fl_unfold "s2n_drv_mem" [s2n_drv_mem] THEN
  negw_fl_unfold "s2n_iwf_keep" [s2n_iwf_keep];;

(* the geometry of the environment *)
let ikh_iwf_env_tac : tactic =
  blind_mem_tac THEN
  MP_TAC(SPEC_ALL S2N_NEGW_ZONE_APART2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  MP_TAC(SPEC_ALL S2N_IKH_ENV_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC];;

(* the state s' and the premise *)
let ikh_iwf_intro_tac : tactic =
  REWRITE_TAC[s2n_hsl_blind] THEN X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  BETA_TAC THEN DISCH_TAC;;

(* the callbacks' region against the known regions *)
let ikh_iwf_known_tac : tactic =
  (* (io,iol) against the known regions of the zone *)
  SUBGOAL_THEN `ALL (\x. nonoverlapping x (io:int64,iol:num))
     [word 0:int64,4096; word pc,846976; word(pc + 1016080),205832;
      ka:int64,kl:num]` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL S2N_IKH_ENV_FACTS2) THEN ANTS_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\x. nonoverlapping x (conn:int64,s2n_connection_size))
     [word 0:int64,4096; word pc,846976; word(pc + 1016080),205832;
      ka:int64,kl:num]` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if aconv (concl th) `ALL (\x. nonoverlapping x
          (conn:int64,s2n_connection_size)) (s2n_negw_known pc ka kl io iol)`
      then MP_TAC th THEN REWRITE_TAC[s2n_negw_known; ALL] THEN STRIP_TAC THEN
           ASM_REWRITE_TAC[ALL]
      else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (io:int64,iol:num)
                  (conn:int64,s2n_connection_size)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if aconv (concl th) `ALL (\x. nonoverlapping x
          (conn:int64,s2n_connection_size)) (s2n_negw_known pc ka kl io iol)`
      then MP_TAC th THEN REWRITE_TAC[s2n_negw_known; ALL] THEN STRIP_TAC THEN
           FIRST_ASSUM ACCEPT_TAC
      else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (nonoverlapping (io:int64,iol:num))
                  ((live:H->(int64#num)list) (h:H))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`(io:int64,iol:num)`; `s2n_negw_known pc ka kl io iol`;
                  `(live:H->(int64#num)list) (h:H)`]
                 S2N_IKH_MEM_ALL_APART) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[s2n_negw_known; MEM];
        FIRST_ASSUM(fun th ->
          if aconv (concl th) `ALL (\b. ALL (\x. nonoverlapping x b)
              (s2n_negw_known pc ka kl io iol)) ((live:H->(int64#num)list)
                  (h:H))`
          then ACCEPT_TAC th else NO_TAC)];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* the bound of the pieces; the stack window is apart from the zone *)
let ikh_iwf_zf_stack_tac : tactic =
  SUBGOAL_THEN ikh_iwf_cpb ASSUME_TAC THENL
   [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  (* the stack window and the regions of the environment *)
  SUBGOAL_THEN (ikh_iwf_z `s2n_ikh_zf (conn:int64) CP K (FILTER (\b. ~(MEM b
      ([]:(int64#num)list))) ((live:H->(int64#num)list) (h:H))) [word_sub
          (stackpointer:int64) (word(sk + n)),sk + n;
              tlsb:int64,(libs2n_tls_size:num); blocked:int64,4;
                  eloc:int64,4]`) ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `io:int64`; `iol:num`;
                  `conn:int64`; ikh_iwf_cp; ikh_iwf_k;
                      `live:H->(int64#num)list`;
                  `h:H`; `[]:(int64#num)list`; ikh_iwf_w4] S2N_IKH_ZF_OLD) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th ->
          if negw_has_head "s2n_zf" th then ACCEPT_TAC th else NO_TAC);
        FIRST_ASSUM(fun th ->
          if aconv (concl th)
              (mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                  `\w:int64#num. nonoverlapping w
                      (conn:int64,s2n_connection_size)`), ikh_iwf_w4)) then
                          ACCEPT_TAC th else NO_TAC);
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[ALL; MEM; s2n_negw_known] THEN CONV_TAC NUM_REDUCE_CONV];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* the callbacks' region and the two fields are apart from the zone *)
let ikh_iwf_zf_fields_tac : tactic =
  (* (io,iol) is apart from the zone *)
  SUBGOAL_THEN (ikh_iwf_z `ALL (nonoverlapping (io:int64,iol:num))
      (s2n_ikh_zone (conn:int64) CP K (FILTER (\b. ~(MEM b
          ([]:(int64#num)list))) ((live:H->(int64#num)list) (h:H))))`)
              ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; ikh_iwf_cp; ikh_iwf_k;
       `live:H->(int64#num)list`;
                  `h:H`; `[]:(int64#num)list`; `(io:int64,iol:num)`;
                  `(io:int64,iol:num)`] S2N_IKH_ZF_KNOWN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th ->
          if aconv (concl th) `ALL (\x. nonoverlapping x (io:int64,iol:num))
              [word 0:int64,4096; word pc,846976; word(pc + 1016080),205832;
                  ka:int64,kl:num]` then ACCEPT_TAC th else NO_TAC);
        FIRST_ASSUM(fun th ->
          if aconv (concl th) `nonoverlapping (io:int64,iol:num)
              (conn:int64,s2n_connection_size)` then ACCEPT_TAC th else
                  NO_TAC);
        FIRST_ASSUM(fun th ->
          if aconv (concl th) `ALL (nonoverlapping (io:int64,iol:num))
              ((live:H->(int64#num)list) (h:H))` then ACCEPT_TAC th else
                  NO_TAC);
        REWRITE_TAC[CONTAINED_REFL];
        FIRST_ASSUM(fun th ->
          if aconv (concl th) ikh_iwf_cpb then ACCEPT_TAC th else NO_TAC)];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  (* the two fields of the connection that the flush writes *)
  MAP_EVERY (fun k ->
    SUBGOAL_THEN (ikh_iwf_z (subst [mk_small_numeral k,`1776`] `ALL
        (nonoverlapping (word_add (conn:int64) (word 1776),8)) (s2n_ikh_zone
            conn CP K (FILTER (\b. ~(MEM b ([]:(int64#num)list)))
                ((live:H->(int64#num)list) (h:H))))`)) ASSUME_TAC THENL
     [MP_TAC(SPECL [`conn:int64`; ikh_iwf_cp; ikh_iwf_k;
         `live:H->(int64#num)list`;
                    `h:H`; `[]:(int64#num)list`; mk_small_numeral k; `8`]
                   S2N_IKH_ZF_FIELD) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [REWRITE_TAC[ALL; FST; SND] THEN CONV_TAC NUM_REDUCE_CONV;
          CONV_TAC NUM_REDUCE_CONV;
          FIRST_ASSUM(fun th ->
            if negw_has_head "PAIRWISE" th then ACCEPT_TAC th else NO_TAC);
          FIRST_ASSUM(fun th ->
            if aconv (concl th) `MEM (conn:int64,s2n_connection_size)
                ((live:H->(int64#num)list) (h:H))` then ACCEPT_TAC th else
                    NO_TAC);
          FIRST_ASSUM(fun th ->
            if aconv (concl th) `ALL (\x. nonoverlapping x
                (conn:int64,s2n_connection_size)) [word 0:int64,4096; word
                    pc,846976; word(pc + 1016080),205832; ka:int64,kl:num]`
                        then ACCEPT_TAC th else NO_TAC)];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC]) [1776; 2104];;

(* the whole window apart from the zone; the agreement outside it *)
let ikh_iwf_win_tac : tactic =
  (* the whole window apart from the zone *)
  SUBGOAL_THEN (ikh_iwf_z `s2n_ikh_zf (conn:int64) CP K (FILTER (\b. ~(MEM b
      ([]:(int64#num)list))) ((live:H->(int64#num)list) (h:H))) [word_sub
          (stackpointer:int64) (word(sk + n)),sk + n;
              tlsb:int64,(libs2n_tls_size:num); blocked:int64,4; eloc:int64,4;
                  io:int64,iol:num; word_add (conn:int64) (word 1776),8;
                      word_add conn (word 2104),8]`) ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if negw_has_head "s2n_ikh_zf" th
      then MP_TAC(REWRITE_RULE[s2n_ikh_zf; ALL] th) else NO_TAC) THEN
    REWRITE_TAC[s2n_ikh_zf; ALL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the states agree outside the window without the flags word *)
  SUBGOAL_THEN `s2n_negw_agree [word_sub (stackpointer:int64) (word(sk + n)),sk
      + n; tlsb:int64,(libs2n_tls_size:num); blocked:int64,4; eloc:int64,4;
          io:int64,iol:num; conn:int64,4; word_add (conn:int64) (word 1776),8;
              word_add conn (word 2104),8] (s:armstate) (s':armstate)`
                  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_negw_agree] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_negw_agree [word_sub (stackpointer:int64) (word(sk + n)),sk
      + n; tlsb:int64,(libs2n_tls_size:num); blocked:int64,4; eloc:int64,4;
          io:int64,iol:num; word_add (conn:int64) (word 1776),8; word_add conn
              (word 2104),8] (s:armstate) (s':armstate)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; ikh_iwf_w8x; ikh_iwf_w8y; `s:armstate`;
                  `s':armstate`] S2N_IKH_AGREE_DROP) THEN
    REWRITE_TAC[APPEND] THEN ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

(* the package of the facts about the blocks; handshake.io *)
let ikh_iwf_pkg_tac : tactic =
  (* the package of facts about the blocks of the connection *)
  SUBGOAL_THEN (ikh_iwf_z `s2n_ikh_pkg (conn:int64) CP K (FILTER (\b. ~(MEM b
      ([]:(int64#num)list))) ((live:H->(int64#num)list) (h:H)))
          [1632;1672;1712;1752;1816] (pc:num) (ka:int64) (kl:num) (cfg:tls_cfg)
              (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (s:armstate)`)
                  ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `cfg:tls_cfg`;
        `tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))`; `conn:int64`;
        ikh_iwf_cp; ikh_iwf_k; `live:H->(int64#num)list`; `h:H`;
        `[]:(int64#num)list`; ikh_iwf_sel; `s:armstate`] S2N_IKH_PKG_OF) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun hp -> if negw_has_head "s2n_int_heap" hp
                    then ACCEPT_TAC hp else NO_TAC);
        REWRITE_TAC[MEM]; REWRITE_TAC[MEM]; REWRITE_TAC[MEM];
        REWRITE_TAC[ALL];
        REWRITE_TAC[s2n_ikh_apart; ALL]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  (* the blob of handshake.io *)
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_int_hio" th
    then MP_TAC(MATCH_MP S2N_IKH_HIO_FACTS th) THEN STRIP_TAC
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_iwf_bufs" th
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS (CONV_RULE (DEPTH_CONV NUM_ADD_CONV)
              (REWRITE_RULE [s2n_iwf_bufs; ALL; LET_DEF; LET_END_DEF] th)))
    else NO_TAC) THEN
  SUBGOAL_THEN `s2n_int_bufs (conn:int64) (live:H->(int64#num)list) (h:H)
                  (s:armstate)` ASSUME_TAC THENL
   [REWRITE_TAC[S2N_IWF_BUFS_SPLIT] THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\hb:int64#num. ~(FST hb = word 0)) ([]:(int64#num)list)`
    ASSUME_TAC THENL [REWRITE_TAC[ALL]; ALL_TAC];;

(* ========================================================================= *)
(* The lemma                                                                 *)
(* ========================================================================= *)

let S2N_IWF_BLIND_PROVED = prove(S2N_IWF_BLIND_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ikh_iwf_unfold_tac THEN ikh_iwf_env_tac THEN ikh_iwf_intro_tac THEN
  ikh_iwf_known_tac THEN ikh_iwf_zf_stack_tac THEN ikh_iwf_zf_fields_tac THEN
  ikh_iwf_win_tac THEN ikh_iwf_pkg_tac THEN
  REWRITE_TAC[s2n_iwf_rest; s2n_drv_mem] THEN REPEAT CONJ_TAC THEN
  S2N_IKH_FLUSH_FINAL_TAC ikh_iwf_tbl ikh_iwf_extra);;

let S2N_IWF_BLIND = S2N_IWF_BLIND_PROVED;;
