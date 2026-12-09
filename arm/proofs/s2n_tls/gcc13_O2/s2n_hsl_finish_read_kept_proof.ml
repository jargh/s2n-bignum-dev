(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* S2N_HFR_KBLIND: THE PARTS OF THE INVARIANT THAT THE CALL OF               *)
(* s2n_finish_read KEEPS HOLD AT EVERY STATE THAT AGREES WITH THE ENTRY      *)
(* STATE OUTSIDE THE REGIONS THAT THE CALL WRITES (s2n_hsl_finish_read_kept_ *)
(* spec.ml).                                                                 *)
(*                                                                           *)
(* The argument is the one of the blindness lemmas of the write pass         *)
(* (s2n_ikh_hio_proof.ml): the thirteen written regions (s2n_hfr_W) are      *)
(* apart from the zone (s2n_hfrk_zone.ml, S2N_HFRK_ZF), each part of         *)
(* s2n_hfr_kept reads inside the zone (the classification lemmas of          *)
(* s2n_hfrk_gen.ml, built for the zone below), so the two states agree on    *)
(* the read set of the part, and the agreement lemma of the part gives its   *)
(* transfer. The eighteen conjuncts are the fourteen parts of the table of   *)
(* hfrk_build_table, the two ties of the region of the callbacks, and the    *)
(* two parts of the record layer of the driver (s2n_drv_in_rec,              *)
(* s2n_drv_buf_in), which read only fields of the connection that the call   *)
(* does not write and have the agreement lemmas below. No part reads the     *)
(* written fields (the message number, the pointers client and server, the   *)
(* resumption secret, the cursors and the flags of handshake.io), the hashes *)
(* or AWS-LC's region: the parts that do are not in s2n_hfr_kept.            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hfrk_gen.ml";;

(* ------------------------------------------------------------------------- *)
(* The record layer of the driver: s2n_drv_in_rec for the empty rest reads   *)
(* the cursors of the stuffers (the length of the bytes left is 0), and      *)
(* s2n_drv_buf_in two cursors of buffer_in.                                  *)
(* ------------------------------------------------------------------------- *)

(* the parts s2n_drv_in_rec and s2n_drv_buf_in: the fields of the connection *)
let s2n_hfrk_fpl_in_rec = new_definition
 `s2n_hfrk_fpl_in_rec (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__header_in__write_cursor),4;
     word_add conn (word s2n_connection__in__read_cursor),4;
     word_add conn (word s2n_connection__in__write_cursor),4;
     word_add conn (word s2n_connection__in__alloced),1]`;;

let s2n_hfrk_fpl_buf_in = new_definition
 `s2n_hfrk_fpl_buf_in (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__buffer_in__read_cursor),4;
     word_add conn (word s2n_connection__buffer_in__write_cursor),4]`;;

let S2N_HFRK_BYTELIST_NIL = prove
 (`!(a:int64) n (s:armstate). read (memory :> bytelist(a,n)) s = [] <=> n = 0`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(AP_TERM `LENGTH:byte list->num`
      (ASSUME `read (memory :> bytelist(a:int64,n)) (s:armstate) = []`)) THEN
    REWRITE_TAC[S2N_RDLIST; LENGTH_BYTELIST_OF_NUM; LENGTH];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[S2N_RDLIST; bytelist_of_num]]);;

let s2n_hfrk_in_rec_alt = new_definition
 `s2n_hfrk_in_rec_alt (conn:int64) (ri:tls_rec list) (s:armstate) <=>
    ~(ri = []) /\
    val(read (memory :> bytes32
          (word_add conn (word s2n_connection__header_in__write_cursor))) s)
    = 5 /\
    (let irc = val(read (memory :> bytes32
                   (word_add conn (word s2n_connection__in__read_cursor))) s)
     and iwc = val(read (memory :> bytes32
                   (word_add conn (word s2n_connection__in__write_cursor))) s)
     in irc <= iwc /\ iwc = s2n_rec_len (LAST ri) /\ iwc - irc = 0) /\
    ~bit 0 (read (memory :> bytes8
          (word_add conn (word s2n_connection__in__alloced))) s)`;;

let S2N_HFRK_IN_REC_ALT = prove
 (`!(conn:int64) ri (s:armstate).
     s2n_drv_in_rec conn ri [] s <=> s2n_hfrk_in_rec_alt conn ri s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_in_rec; s2n_hfrk_in_rec_alt; LET_DEF; LET_END_DEF;
              S2N_HFRK_BYTELIST_NIL] THEN
  CONV_TAC TAUT);;

let S2N_HFRK_AGREE_IN_REC = prove
 (`!(conn:int64) ri (s:armstate) (s':armstate).
     s2n_agree (s2n_hfrk_fpl_in_rec conn) s s'
     ==> (s2n_hfrk_in_rec_alt conn ri s' <=> s2n_hfrk_in_rec_alt conn ri s)`,
  S2N_AGREE_LEAF_TAC [s2n_hfrk_fpl_in_rec] [s2n_hfrk_in_rec_alt] []);;

let S2N_HFRK_AGREE_BUF_IN = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_hfrk_fpl_buf_in conn) s s'
     ==> (s2n_drv_buf_in conn s' <=> s2n_drv_buf_in conn s)`,
  S2N_AGREE_LEAF_TAC [s2n_hfrk_fpl_buf_in] [s2n_drv_buf_in] []);;

(* ------------------------------------------------------------------------- *)
(* The transfer lemmas of the zone of the call.                              *)
(* ------------------------------------------------------------------------- *)

let (hfrk_tbl,hfrk_tie,hfrk_unc) = hfrk_build_table hfrk_cp hfrk_k hfrk_sel;;

let () = if hfrk_unc <> [] || hfrk_tie = None
         then failwith "the zone of s2n_finish_read: uncovered parts";;

let hfrk_tbl_drv : (string * thm) list =
  let zc_in = ikh_prove_one hfrk_cp hfrk_k hfrk_sel
    ("IN_REC", `s2n_ikh_zc conn CP K L (s2n_hfrk_fpl_in_rec conn)`,
     S2N_IKH_FIELDS_TAC [s2n_hfrk_fpl_in_rec]) in
  let zc_buf = ikh_prove_one hfrk_cp hfrk_k hfrk_sel
    ("BUF_IN", `s2n_ikh_zc conn CP K L (s2n_hfrk_fpl_buf_in conn)`,
     S2N_IKH_FIELDS_TAC [s2n_hfrk_fpl_buf_in]) in
  ["s2n_hfrk_in_rec_alt", s2n_ikh_xf_build S2N_HFRK_AGREE_IN_REC zc_in;
   "s2n_drv_buf_in", s2n_ikh_xf_build S2N_HFRK_AGREE_BUF_IN zc_buf];;

let hfrk_tbl_all = hfrk_tbl @ hfrk_tbl_drv;;
let hfrk_tie_thm = match hfrk_tie with
    Some t -> t | None -> failwith "hfrk_tie";;

(* ------------------------------------------------------------------------- *)
(* The proof: the facts about the entry state, then the transfer of every    *)
(* conjunct.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* the connection, the hashes and the secure crypto parameters *)
let hfrk_blocks_tac : tactic =
  SUBGOAL_THEN `MEM (conn:int64,s2n_connection_size)
                       ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> if negw_has_head "s2n_srv_heap" th then
         ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[s2n_srv_heap] th)) else NO_TAC);
      ALL_TAC] THEN
  SUBGOAL_THEN `~(read (memory :> bytes64 (word_add conn (word 1912)))
                      (s:armstate) = word 0)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> if negw_has_head "s2n_int_hashes" th then
         ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[s2n_int_hashes; LET_DEF;
                                           LET_END_DEF] th)) else NO_TAC);
      ALL_TAC] THEN
  SUBGOAL_THEN `~(read (memory :> bytes64 (word_add conn (word 176)))
                      (s:armstate) = word 0)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> if negw_has_head "s2n_int_aead" th then
         ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[s2n_int_aead; LET_DEF; LET_END_DEF]
                                th)) else NO_TAC);
      ALL_TAC] THEN
  SUBGOAL_THEN `MEM (read (memory :> bytes64 (word_add conn (word 1912)))
                         (s:armstate),496) ((live:H->(int64#num)list) h) /\
                    MEM (read (memory :> bytes64 (word_add conn (word 176)))
                         (s:armstate),952) ((live:H->(int64#num)list) h)`
       ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> if negw_has_head "s2n_srv_heap" th then
         MP_TAC(REWRITE_RULE[s2n_srv_heap; LET_DEF; LET_END_DEF] th)
         else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC];;

(* the blob of handshake.io: the cursors and the size, the blob or NULL *)
let hfrk_iofacts_tac : tactic =
  SUBGOAL_THEN `val(read (memory :> bytes32 (word_add conn (word 1904)))
                        (s:armstate)) <=
                    val(read (memory :> bytes32 (word_add conn (word 1880)))
                        s)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> if negw_has_head "s2n_int_stuffer" th then
         MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
           (REWRITE_RULE[s2n_int_stuffer; LET_DEF; LET_END_DEF;
                         S2N_WORD_ADD_NEST] th))
         else NO_TAC) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN `val(read (memory :> bytes32 (word_add conn (word 1880)))
                        (s:armstate)) < 2 EXP 64` ASSUME_TAC THENL
     [MP_TAC(SPECL [`word_add (conn:int64) (word 1880)`; `s:armstate`]
                   S2N_RD32_LT) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(read (memory :> bytes64 (word_add conn (word 1872)))
                      (s:armstate) = word 0
                    ==> val(read (memory :> bytes32
                              (word_add conn (word 1904))) s) = 0) /\
                   (~(read (memory :> bytes64 (word_add conn (word 1872)))
                        (s:armstate) = word 0)
                    ==> MEM (read (memory :> bytes64
                               (word_add conn (word 1872))) s,
                             val(read (memory :> bytes32
                                  (word_add conn (word 1880))) s))
                            ((live:H->(int64#num)list) h) /\
                        ~(read (memory :> bytes64 (word_add conn (word 1872)))
                            s = conn) /\
                        17413 <= val(read (memory :> bytes32
                                  (word_add conn (word 1880))) s))`
       ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> if negw_has_head "s2n_int_hio" th then
         MP_TAC(REWRITE_RULE[s2n_int_hio; LET_DEF; LET_END_DEF] th)
         else NO_TAC) THEN
      STRIP_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
      ALL_TAC];;

let hfrk_msgs = `tls_ev_msgs (APPEND (tls_g_tr (g:tls_ghost)) (tls_g_fl g))`;;

(* the apartness of the owned blocks from the holes, and the package *)
let hfrk_pkg_tac : tactic =
  MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
        `live:H->(int64#num)list`; `h:H`; hfrk_msgs; `s:armstate`]
        S2N_HFRK_APART_OF) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `cfg:tls_cfg`; hfrk_msgs;
        `conn:int64`; hfrk_cp; hfrk_k; `live:H->(int64#num)list`; `h:H`;
        `s2n_hfrk_hb (conn:int64) (s:armstate)`; hfrk_sel; `s:armstate`]
        S2N_HFRK_PKG_OF) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[MEM]; REWRITE_TAC[MEM];
         REWRITE_TAC[MEM]; ACCEPT_TAC(SPECL [`conn:int64`; `s:armstate`]
                                        S2N_HFRK_HB_OWNED);
         FIRST_ASSUM ACCEPT_TAC];
       DISCH_TAC];;

(* the facts that the three pointers are in the list of the holes *)
let hfrk_hbmem_tac : tactic =
  FIRST_X_ASSUM(fun th -> if is_conj(concl th) &&
        can (find_term (fun t -> t = `17413`)) (concl th)
      then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else NO_TAC) THEN
     FIRST_X_ASSUM(fun th -> if is_conj(concl th) &&
        can (find_term (fun t -> t = `496`)) (concl th) &&
        not (can (find_term (fun t -> t = `17413`)) (concl th))
      then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else NO_TAC) THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_HFRK_HB_MEM) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC;;

let hfrk_hs_t = `read (memory :> bytes64 (word_add conn (word 1912)))
                   (s:armstate)`
and hfrk_sec_t = `read (memory :> bytes64 (word_add conn (word 176)))
                    (s:armstate)`
and hfrk_iod_t = `read (memory :> bytes64 (word_add conn (word 1872)))
                    (s:armstate)`
and hfrk_ios_t = `val(read (memory :> bytes32 (word_add conn (word 1880)))
                      (s:armstate))`
and hfrk_hwm_t = `val(read (memory :> bytes32 (word_add conn (word 1904)))
                      (s:armstate))`;;

(* a hypothesis of the shape  p ==> q  with p the given term: the instance q *)
let hfrk_discharge_tac (ante:term) : tactic =
  fun (asl,w) ->
    let ths = mapfilter (fun (_,th) ->
      if is_imp (concl th) && aconv (lhand (concl th)) ante
      then MP th (ASSUME ante) else failwith "") asl in
    MAP_EVERY ASSUME_TAC ths (asl,w);;

(* the window of the call is apart from the zone *)
let hfrk_zf_inst_tac : tactic =
  MP_TAC(SPECL [`pc:num`; `sk:num`; `n:num`; `stackpointer:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`; `kl:num`;
        `blocked:int64`; `io:int64`; `iol:num`; `eloc:int64`;
        `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
        `conn:int64`; hfrk_hs_t; hfrk_sec_t; hfrk_iod_t; hfrk_ios_t;
        hfrk_hwm_t;
        `s2n_hfrk_hb (conn:int64) (s:armstate)`] S2N_HFRK_ZF) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN
       FIRST [FIRST_ASSUM ACCEPT_TAC;
              DISCH_TAC THEN
              hfrk_discharge_tac `~(read (memory :> bytes64
                 (word_add conn (word 1872))) (s:armstate) = word 0)` THEN
              ASM_REWRITE_TAC[]];
       DISCH_TAC];;

(* the agreement, the six stuffers, the record header and the pointers *)
let hfrk_misc_tac : tactic =
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "s2n_hfr_W"
                                 with Failure _ -> false)) (concl th)
      then ASSUME_TAC(REWRITE_RULE[GSYM s2n_negw_agree] th) else NO_TAC) THEN
  FIRST_ASSUM(fun nohio ->
      if negw_has_head "s2n_hsl_int_bufs_nohio" nohio then
        FIRST_ASSUM(fun st ->
          if negw_has_head "s2n_int_stuffer" st then
            ASSUME_TAC(EQ_MP (SYM (SPECL [`conn:int64`;
              `live:H->(int64#num)list`; `h:H`; `s:armstate`]
              S2N_HSL_INT_BUFS_SPLIT)) (CONJ nohio st))
          else NO_TAC)
      else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_drv_in_rec" th then
        ASSUME_TAC(REWRITE_RULE[S2N_HFRK_IN_REC_ALT] th) else NO_TAC) THEN
  SUBGOAL_THEN `~(conn:int64 = word 0)` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`pc:num`; `sk:num`; `n:num`; `stackpointer:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`; `kl:num`;
        `blocked:int64`; `io:int64`; `iol:num`; `eloc:int64`;
        `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
        `conn:int64`] S2N_HFRK_NONNULL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  ASSUME_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_HFRK_HB_NONNULL);;

(* the invariant is split into its parts (the abstract part is not needed) *)
let hfrk_unfold_tac : tactic =
  negw_fl_unfold "s2n_srv_inv_send_in" [S2N_HSL_INV_SPLIT] THEN
  negw_fl_unfold "s2n_hsl_rest" [s2n_hsl_rest] THEN
  negw_fl_unfold "s2n_srv_mem_in" [s2n_srv_mem_in] THEN
  negw_fl_unfold "s2n_hsl_int_core_nohio" [s2n_hsl_int_core_nohio];;

(* the facts that the transfer lemmas need: the zone, the package, ... *)
let hfrk_prep_tac : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  hfrk_unfold_tac THEN hfrk_blocks_tac THEN hfrk_iofacts_tac THEN
  hfrk_pkg_tac THEN hfrk_hbmem_tac THEN hfrk_zf_inst_tac THEN
  hfrk_misc_tac;;

(* every conjunct of s2n_hfr_kept: the transfer lemma of its head *)
let hfrk_transfer_tac : tactic =
  REWRITE_TAC[s2n_hfr_kept] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_IKH_XFER_TAC hfrk_tbl_all;
         S2N_XFER_TAC hfrk_tie_thm;
         ONCE_REWRITE_TAC[S2N_HFRK_IN_REC_ALT] THEN
         S2N_IKH_XFER_TAC hfrk_tbl_all];;

let S2N_HFR_KBLIND_PROVED = prove(S2N_HFR_KBLIND_STMT,
  hfrk_prep_tac THEN hfrk_transfer_tac);;
