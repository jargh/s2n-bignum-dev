(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* S2N_MP_KBLIND: THE PART K OF THE INVARIANT HOLDS AT EVERY STATE THAT      *)
(* AGREES WITH THE ENTRY STATE OUTSIDE THE REGIONS THAT THE CALLEES OF       *)
(* s2n_handshake_message_process WRITE (s2n_mp_wbuf), THE STACK WINDOW AND   *)
(* THE TLS BLOCK, AND KEEPS THE BITS OF THE FLAGS BYTES (s2n_mp_bits)        *)
(* (s2n_mp_kblind_spec.ml; the statement has the facts of the stuffers, with *)
(* which the lemma is true, and is the one of S2N_MP_KBLIND2).               *)
(*                                                                           *)
(* The argument is that of the blindness lemmas of the write pass            *)
(* (s2n_ikh_hio_proof.ml, S2N_HFR_KBLIND of s2n_hsl_finish_read_kept_proof.  *)
(* ml, S2N_L972K_BLIND0): the eleven regions are apart from the zone         *)
(* (S2N_MPKB_ZF of s2n_mp_kblind_zone.ml), each part of K reads inside the   *)
(* zone (the classification lemmas of s2n_mp_kblind_gen.ml, built for the    *)
(* zone below), so the two states agree on the read set of the part, and the *)
(* agreement lemma of the part gives its transfer. The facts about the entry *)
(* state are the heap part assembled from the shape, the blobs and the rest  *)
(* (S2N_MP_INT_HEAP_SPLIT), the facts about the blobs of `in` and of         *)
(* handshake.io, the package of facts about the blocks (s2n_ikh_pkg) and the *)
(* agreement of the two states in the form s2n_negw_agree. The 25 conjuncts  *)
(* of s2n_mp_K are the 22 parts of the table (mpkb_build_table), the heap    *)
(* part and the two ties of the region of the callbacks.                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_kblind_zone.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_kblind_gen.ml";;

(* ------------------------------------------------------------------------- *)
(* The transfer lemmas of the zone of the callees.                           *)
(* ------------------------------------------------------------------------- *)

let (mpkb_tbl,mpkb_tie,mpkb_unc) = mpkb_build_table mpkb_cp mpkb_k mpkb_sel;;

let () = if mpkb_unc <> [] || mpkb_tie = None
         then failwith "the zone of the callees of message_process";;

let mpkb_tie_thm = match mpkb_tie with
    Some t -> t | None -> failwith "mpkb_tie";;

(* ------------------------------------------------------------------------- *)
(* The facts about the entry state.                                          *)
(* ------------------------------------------------------------------------- *)

let mpkb_ms = `tls_ev_msgs (APPEND (tls_g_tr (g:tls_ghost)) (tls_g_fl g))`;;

(* the facts of the environment                                            *)

let mpkb_env_tac : tactic =
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_srv_env_hyp" th then
    MAP_EVERY ASSUME_TAC (CONJUNCTS (MATCH_MP S2N_MPKB_ENV_OF th))
    else NO_TAC);;

(* the heap part of the invariant assembled from its three parts           *)

let mpkb_heap_tac : tactic =
  FIRST_ASSUM(fun hk -> if negw_has_head "s2n_mp_heap_k" hk then
    FIRST_ASSUM(fun sh -> if negw_has_head "s2n_int_shape" sh then
      FIRST_ASSUM(fun bl -> if negw_has_head "s2n_int_blobs" bl then
        ASSUME_TAC(PURE_REWRITE_RULE[GSYM S2N_MP_INT_HEAP_SPLIT]
                     (CONJ sh (CONJ bl hk)))
      else NO_TAC) else NO_TAC) else NO_TAC);;

(* the connection is a live block, not NULL                                *)

let mpkb_conn_tac : tactic =
  SUBGOAL_THEN `MEM (conn:int64,s2n_connection_size)
                       ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> if negw_has_head "s2n_srv_heap" th then
         ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[s2n_srv_heap] th)) else NO_TAC);
      ALL_TAC] THEN
  SUBGOAL_THEN `~(conn:int64 = word 0)` ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`pc:num`; `sk:num`; `w:num`; `stackpointer:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`; `kl:num`;
        `blocked:int64`; `io:int64`; `iol:num`; `eloc:int64`;
        `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
        `conn:int64`] S2N_HFRK_NONNULL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC];;

(* the bit alloced of buffer_in, from the shape of the heap part           *)

let mpkb_bit0_tac : tactic =
  SUBGOAL_THEN `bit 0 (read (memory :> bytes8
                  (word_add conn (word 1708))) (s:armstate))` ASSUME_TAC THENL
   [FIRST_ASSUM(fun hp -> if negw_has_head "s2n_int_heap" hp then
       MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
         (REWRITE_RULE[s2n_int_heap; s2n_int_shape; LET_DEF; LET_END_DEF]
            hp)) else NO_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* the facts about the blobs of `in` and of handshake.io                   *)

let mpkb_blobs_tac : tactic =
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `s:armstate`] S2N_MPKB_IN_ALL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `tls_ev_msgs (tls_g_tr (g:tls_ghost))`; `s:armstate`]
               S2N_MPKB_IO_ALL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC];;

(* the apartness of the owned blocks from the holes, and the package       *)

let mpkb_pkg_tac : tactic =
  MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
        `live:H->(int64#num)list`; `h:H`; mpkb_ms; `s:armstate`]
        S2N_MPKB_APART_OF) THEN
     ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `ka:int64`; `kl:num`; `cfg:tls_cfg`; mpkb_ms;
        `conn:int64`; mpkb_cp; mpkb_k; `live:H->(int64#num)list`; `h:H`;
        `s2n_mpkb_hb (conn:int64) (s:armstate)`; mpkb_sel; `s:armstate`]
        S2N_IKH_PKG_OF) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[MEM]; REWRITE_TAC[MEM];
         REWRITE_TAC[MEM];
         MATCH_MP_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_MPKB_HB_OWNED)
         THEN FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM ACCEPT_TAC];
       DISCH_TAC];;

(* the window of the callees is apart from the zone                        *)

let mpkb_zf_inst_tac : tactic =
  MP_TAC(SPECL [`pc:num`; `sk:num`; `w:num`; `stackpointer:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ka:int64`; `kl:num`;
        `blocked:int64`; `io:int64`; `iol:num`; `eloc:int64`;
        `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`; `s:armstate`;
        `conn:int64`; `s2n_mpkb_hb (conn:int64) (s:armstate)`]
        S2N_MPKB_ZF) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC];;

(* the agreement of the two states in the form s2n_negw_agree              *)

let mpkb_agree_tac : tactic =
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "s2n_mp_wbuf"
                                 with Failure _ -> false)) (concl th)
      then ASSUME_TAC(REWRITE_RULE[GSYM s2n_negw_agree] th) else NO_TAC);;


(* the invariant is split into its parts and the facts are collected *)
let mpkb_prep_tac : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_hsl_blind] THEN
  X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN DISCH_TAC THEN
  negw_fl_unfold "s2n_mp_K" [s2n_mp_K] THEN
  mpkb_env_tac THEN mpkb_heap_tac THEN mpkb_conn_tac THEN mpkb_bit0_tac THEN
  mpkb_blobs_tac THEN mpkb_pkg_tac THEN mpkb_zf_inst_tac THEN
  mpkb_agree_tac THEN
  ASSUME_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_MPKB_HB_NONNULL);;

(* ------------------------------------------------------------------------- *)
(* The proof: every conjunct of s2n_mp_K by its transfer lemma.              *)
(* ------------------------------------------------------------------------- *)

let mpkb_transfer_tac : tactic =
  REWRITE_TAC[s2n_mp_K] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_IKH_XFER_TAC mpkb_tbl;
         S2N_XFER_TAC mpkb_tie_thm];;

let S2N_MP_KBLIND_PROVED = prove(S2N_MP_KBLIND_STMT,
  mpkb_prep_tac THEN mpkb_transfer_tac);;
